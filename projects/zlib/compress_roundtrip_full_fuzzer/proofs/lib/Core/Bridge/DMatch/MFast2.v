(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFast2 — group M: pair D14, the hash insert and match search
    of a [deflate_fast] trip.

    [s5_fast_l1 s] is S5's state after [deflate_fast_body]'s
    [insert_string] / [longest_match] / [set_match_length] (the body after
    the top-of-trip fill); group R's [df_l1 p0] is RT's window state at the
    same point.  [m_fast_l1] relates them.  The insert's [hash_head] is a
    head entry, which group R's [ms_chain_ok] puts at NIL or below
    [strstart]; that makes S5's [wrap32 (strstart - hash_head)] exact and
    gives [longest_match] its candidate range.  [rt_ins_facts] is the RT
    side of [insert_string]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MLm2.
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
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** RT's [insert_string], field by field. *)
(** RT's [insert_string], field by field. *)
Lemma rt_ins_facts_g : forall w m g str l, 0 <= m ->
  Chunk.dg_hash_mask g = 2 ^ (m + 7) - 1 -> Chunk.dg_w_mask g = (2 ^ w - 1) ->
  let r := RtDeflate14.insert_string g str l in
  let h := RtDeflate14.update_hash g (RtDeflate14.ls_insh l) (RtDeflate14.ls_window l (str + Chunk.MIN_MATCH - 1)) in
  fst r = RtDeflate14.ls_head l h /\ 0 <= h < 2 ^ (m + 7)
  /\ RtDeflate14.ls_prev (snd r) = Base.zset (RtDeflate14.ls_prev l) (Z.land str (2 ^ w - 1)) (RtDeflate14.ls_head l h)
  /\ RtDeflate14.ls_head (snd r) = Base.zset (RtDeflate14.ls_head l) h (Base.u16 str)
  /\ RtDeflate14.ls_window (snd r) = RtDeflate14.ls_window l /\ RtDeflate14.ls_strstart (snd r) =
    RtDeflate14.ls_strstart l
  /\ RtDeflate14.ls_lookahead (snd r) = RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_matchlen (snd r) =
    RtDeflate14.ls_matchlen l
  /\ RtDeflate14.ls_prevlen (snd r) = RtDeflate14.ls_prevlen l /\ RtDeflate14.ls_matchstart (snd r) =
    RtDeflate14.ls_matchstart l
  /\ RtDeflate14.ls_prevmatch (snd r) = RtDeflate14.ls_prevmatch l /\ RtDeflate14.ls_matchavail (snd r) =
    RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_blockstart (snd r) = RtDeflate14.ls_blockstart l /\ RtDeflate14.ls_insert (snd r) =
    RtDeflate14.ls_insert l
  /\ RtDeflate14.ls_highwater (snd r) = RtDeflate14.ls_highwater l /\ RtDeflate14.ls_windowsize (snd r) =
    RtDeflate14.ls_windowsize l.
Proof.
  intros w m g str l Hm0 Hhm Hwm r h. subst r h. unfold RtDeflate14.insert_string. cbv zeta. cbn [fst snd]. rt_ls.
  rewrite Hwm. split; [reflexivity|]. split; [apply (m_update_hash_range_g (m + 7)); [lia | exact Hhm]|].
  repeat split; reflexivity.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rt_ins_facts : forall g str l,
  Chunk.dg_hash_mask g = 32767 -> Chunk.dg_w_mask g = 32767 ->
  let r := RtDeflate14.insert_string g str l in
  let h := RtDeflate14.update_hash g (RtDeflate14.ls_insh l) (RtDeflate14.ls_window l (str + Chunk.MIN_MATCH - 1)) in
  fst r = RtDeflate14.ls_head l h /\ 0 <= h < 32768
  /\ RtDeflate14.ls_prev (snd r) = Base.zset (RtDeflate14.ls_prev l) (Z.land str 32767) (RtDeflate14.ls_head l h)
  /\ RtDeflate14.ls_head (snd r) = Base.zset (RtDeflate14.ls_head l) h (Base.u16 str)
  /\ RtDeflate14.ls_window (snd r) = RtDeflate14.ls_window l /\ RtDeflate14.ls_strstart (snd r) =
    RtDeflate14.ls_strstart l
  /\ RtDeflate14.ls_lookahead (snd r) = RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_matchlen (snd r) =
    RtDeflate14.ls_matchlen l
  /\ RtDeflate14.ls_prevlen (snd r) = RtDeflate14.ls_prevlen l /\ RtDeflate14.ls_matchstart (snd r) =
    RtDeflate14.ls_matchstart l
  /\ RtDeflate14.ls_prevmatch (snd r) = RtDeflate14.ls_prevmatch l /\ RtDeflate14.ls_matchavail (snd r) =
    RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_blockstart (snd r) = RtDeflate14.ls_blockstart l /\ RtDeflate14.ls_insert (snd r) =
    RtDeflate14.ls_insert l
  /\ RtDeflate14.ls_highwater (snd r) = RtDeflate14.ls_highwater l /\ RtDeflate14.ls_windowsize (snd r) =
    RtDeflate14.ls_windowsize l.
Proof.
  intros. first [ eapply (rt_ins_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_ins_facts_g 15 8); via_g_close ].
Qed.

(** The chain facts after an insert at [strstart]: the hash head is NIL or below [strstart], and (J2-G2 batch)
    unless NIL it starts a walk on the new state's reachable slots ([MChainW.rt_ins_at]). *)
(** The chain facts after an insert at [strstart]: the hash head is NIL or below [strstart], and (J2-G2 batch)
    unless NIL it starts a walk on the new state's reachable slots ([MChainW.rt_ins_at]). *)
Lemma rt_ins_prev_ok_g : forall w m g l,
  cfg_facts_g w m g -> RiskIface.ms_chain_ok g l ->
  let r := RtDeflate14.insert_string g (RtDeflate14.ls_strstart l) l in
  0 <= fst r /\ (fst r = 0 \/ fst r < RtDeflate14.ls_strstart l)
  /\ (fst r = 0 \/ exists WS, pv_clg w (snd r) (RtDeflate14.ls_strstart l) WS /\ WS (Z.land (fst r) (2 ^ w - 1))).
Proof.
  intros w m g l Hc Hch r.
  pose proof ((rt_ins_at_g w m) g l Hc Hch) as Hat.
  destruct Hch as [Hhd _].
  destruct ((rt_ins_facts_g w m) g (RtDeflate14.ls_strstart l) l ltac:(destruct (cfg_geom _ _ _ Hc); lia)
              ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc))
    as (E1 & Hh & _).
  rewrite ((cfg_hash_size _ _) _ Hc) in Hhd.
  destruct (Hhd _ Hh) as [H0 H1]. unfold RtDeflate14.NIL in H1.
  split; [subst r; rewrite E1; exact H0|]. split; [subst r; rewrite E1; exact H1 | exact Hat].
Qed.
Lemma rt_ins_prev_ok : forall g l,
  cfg_facts g -> RiskIface.ms_chain_ok g l ->
  let r := RtDeflate14.insert_string g (RtDeflate14.ls_strstart l) l in
  0 <= fst r /\ (fst r = 0 \/ fst r < RtDeflate14.ls_strstart l)
  /\ (fst r = 0 \/ exists WS, pv_cl (snd r) (RtDeflate14.ls_strstart l) WS /\ WS (Z.land (fst r) 32767)).
Proof.
  intros. first [ eapply (rt_ins_prev_ok_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_ins_prev_ok_g 15 8); via_g_close ].
Qed.

Lemma mt_ws_g : forall w m t, mt_inv_g w m t -> RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = (2 * 2 ^ w).
Proof.
  intros w m t H. rewrite (RiskIface.mi_winsize _ ((mtg_ms _ _) t H)), ((cfg_w_size _ _) _ ((m_cfg_facts_g w m) t H)).
    reflexivity.
Qed.
Lemma mt_ws : forall t, mt_inv t -> RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536.
Proof.
  intros. first [ eapply (mt_ws_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (mt_ws_g 15 8); via_g_close ].
Qed.

Definition s5_fast_l1 (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  let '(s, hash_head) :=
    if Z.leb ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_lookahead s) then
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s
      (ubsan_halts.Z.DeflateState.ds_strstart s) else (s, ubsan_halts.Z.DeflateState.NIL) in
  if negb (Z.eqb hash_head ubsan_halts.Z.DeflateState.NIL)
     && Z.leb (wrap32 (ubsan_halts.Z.DeflateState.ds_strstart s - hash_head)) (ubsan_halts.Z.DeflateState.ds_w_size s -
       ubsan_halts.Z.DeflateState.MIN_LOOKAHEAD)
  then let '(s, ml) := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.longest_match s
    hash_head in ubsan_halts.Z.DeflateState.set_match_length s ml
  else s.

Theorem m_fast_l1_g : forall w m s p0 po pi,
  dst_rel s p0 po pi -> mt_inv_g w m p0 ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= (2 * 2 ^ w) -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg p0) ->
  lz_rel (s5_fast_l1 s) (RtDeflate14.setD_ls (RiskIface.df_l1 p0) p0)
  /\ nonlz_view (s5_fast_l1 s) = nonlz_view s.
Proof.
  intros w m s p0 po pi Hd Hm Hroom Hlev1.
  pose proof Hd as Hd'. apply m_dst_split in Hd' as [Hl Hn].
  pose proof ((m_cfg_facts_g w m) p0 Hm) as Hc.
  pose proof (cfg_geom _ _ _ Hc) as [Hw9 Hm9]. pose proof (pow_pos_w w Hw9) as Pw.
  pose proof ((m_s5_geom_g w m) s p0 (proj1 Hd) Hm) as Hg.
  pose proof ((mtg_ms _ _) p0 Hm) as Hms.
  pose proof (RiskIface.mi_chain _ Hms) as Hch. pose proof (RiskIface.mi_str _ Hms) as Hss0.
  pose proof ((mtg_level _ _) p0 Hm) as Hlev.
  pose proof ((mtg_ml _ _) p0 Hm) as Hml.
  pose proof (lzr_la _ _ Hl) as Ela. pose proof (lzr_ss _ _ Hl) as Ess.
  unfold s5_fast_l1, RiskIface.df_l1. rewrite Ela, Ess. change ubsan_halts.Z.DeflateState.MIN_MATCH with
    Chunk.MIN_MATCH. cbv zeta.
  destruct (Z.leb_spec Chunk.MIN_MATCH (RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0))) as [Ins|NoIns].
  - (* insert at strstart *)
    pose proof ((mt_ws_g w m) p0 Hm) as Hws.
    destruct ((m_insert_string_g w m) s p0 (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0)) Hl Hg Hc Hws
                ltac:(apply (RiskIface.mi_str _ Hms)) ltac:(lia)) as (I1 & I2 & I3).
    destruct ((rt_ins_prev_ok_g w m) (RtDeflate14.d_cfg p0) (RtDeflate14.d_ls p0) Hc Hch) as (H0 & H1 & Hpv0).
    destruct ((rt_ins_facts_g w m) (RtDeflate14.d_cfg p0) (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0))
      (RtDeflate14.d_ls p0) ltac:(lia)
                ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc))
      as (_ & _ & _ & _ & Jw & Jss & Jla & Jml & Jpl & Jms & Jpm & Jma & Jbs & Jins & Jhw & Jws).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s
      (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0))) as [s1 hh] eqn:EI.
    destruct (RtDeflate14.insert_string (RtDeflate14.d_cfg p0) (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0))
      (RtDeflate14.d_ls p0)) as [hh' l0] eqn:ER.
    try (rewrite ER in *).
    cbn [fst snd] in I1, I2, I3, H0, H1, Hpv0, Jw, Jss, Jla, Jml, Jpl, Jws. subst hh'.
    pose proof (lzr_ss _ _ I2) as Ess1. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Ess1. rewrite Jss in Ess1.
    assert (Hg1 : s5_geom_g w m s1) by (exact ((m_geom_nonlz_g w m) s s1 I3 Hg)).
    cbn [fst snd]. rewrite Ess1, ((sgg_w_size _ _) _ Hg1), Jss. change ubsan_halts.Z.DeflateState.NIL with
      RtDeflate14.NIL.
    rewrite ((cfg_max_dist _ _) _ Hc). change ((2 ^ w) - ubsan_halts.Z.DeflateState.MIN_LOOKAHEAD) with (2 ^ w - 262).
    rewrite (wrap32_id (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) - hh)) by (unfold RtDeflate14.NIL in *; mpow;
      lia).
    destruct (negb (hh =? RtDeflate14.NIL) && (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) - hh <=? (2 ^ w - 262)))
      eqn:EC.
    + (* search the chain *)
      apply andb_prop in EC as [EC1 EC2]. apply negb_true_iff, Z.eqb_neq in EC1. unfold RtDeflate14.NIL in EC1.
      set (t1 := RtDeflate14.setD_ls l0 p0).
      assert (Hgr1 : geom_rel s1 t1).
      { pose proof (m_nl_frame s s1 p0 l0 po pi I3 Hn) as N. destruct N; assumption. }
      assert (P1 : 1 <= Chunk.dg_level (RtDeflate14.d_cfg t1) <= 9) by (subst t1; cbn; lia).
      assert (P2 : RtDeflate14.ls_windowsize (RtDeflate14.d_ls t1) = (2 * 2 ^ w)) by (subst t1; cbn; rewrite Jws; exact
        Hws).
      assert (P3 : 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t1)) by (subst t1; cbn; rewrite Jss; lia).
      assert (P4 : RtDeflate14.ls_strstart (RtDeflate14.d_ls t1) + 262 <= (2 * 2 ^ w)) by (subst t1; cbn; rewrite Jss;
        lia).
      assert (P5 : 1 <= hh < RtDeflate14.ls_strstart (RtDeflate14.d_ls t1)) by (subst t1; cbn; rewrite Jss; lia).
      assert (P6 : 0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls t1) <= 258) by (subst t1; cbn; rewrite Jpl; lia).
      (* J2-G2 batch: the walk starts on a reachable slot *)
      destruct Hpv0 as [Hh0|(WS & Hpv7 & Hw7)]; [exfalso; exact (EC1 Hh0)|].
      assert (P7 : pv_clg w (RtDeflate14.d_ls t1) (RtDeflate14.ls_strstart (RtDeflate14.d_ls t1)) WS)
        by (subst t1; cbn [RtDeflate14.d_ls RtDeflate14.setD_ls]; rewrite Jss; exact Hpv7).
      destruct ((m_longest_match_g w m) s1 t1 hh I2 Hgr1 Hg1 Hc P1 P2 P3 P4 P5 P6 WS P7 Hw7) as (L1 & L2 & L3).
      subst t1. cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls] in L1, L2, L3. rewrite rt_setD_ls_ls in L2.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.longest_match s1 hh) as
        [s2 ml] eqn:EL. cbn [fst snd] in L1, L2, L3.
      split.
      * exact (lz_set_match_length s2 p0 _ ml (fst (RtDeflate14.longest_match (RtDeflate14.d_cfg p0) l0 hh)) L2 L1).
      * rewrite <- I3, <- L3. reflexivity.
    + split; [exact I2 | exact I3].
  - (* no insert: hash_head is NIL *)
    cbn [fst snd]. unfold ubsan_halts.Z.DeflateState.NIL, RtDeflate14.NIL. cbn [Z.eqb negb andb].
    split; [rewrite rt_setD_ls_eta; exact Hl | reflexivity].
Qed.
Theorem m_fast_l1 : forall s p0 po pi,
  dst_rel s p0 po pi -> mt_inv p0 ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= 65536 -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg p0) ->
  lz_rel (s5_fast_l1 s) (RtDeflate14.setD_ls (RiskIface.df_l1 p0) p0)
  /\ nonlz_view (s5_fast_l1 s) = nonlz_view s.
Proof.
  intros. first [ eapply (m_fast_l1_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (m_fast_l1_g 15 8); via_g_close ].
Qed.
