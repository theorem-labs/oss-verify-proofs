(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFast5 — group M: pair D14, S5's emit against RT's
    ([m_fast_emit]).

    The tallies are group D's pairs ([pair_tr_tally_dist],
    [pair_tr_tally_lit]); the match distance S5 passes is
    [wrap32 (strstart - match_start)], which is RT's raw distance because the
    match is live (group R's [ms_fast_emit] and [ms_wrap_dist]).  The LZ
    updates after the tally use the single-setter kit of [MLz]; S5's insert
    loop is [MFast3.m_dfi]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma rt_ts_ls : forall a b t, RtDeflate14.setD_ts a (RtDeflate14.setD_ls b t) = RtDeflate14.setD_ls b
  (RtDeflate14.setD_ts a t).
Proof. intros a b t. destruct t. reflexivity. Qed.

Lemma m_max_lazy : forall s t, geom_rel s t -> ubsan_halts.Z.DeflateState.ds_max_lazy_match s = Chunk.dg_max_lazy_match
  (RtDeflate14.d_cfg t).
Proof. intros s t H. unfold geom_rel in H. cbv zeta in H. tauto. Qed.

Theorem m_fast_emit_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s1 p0 po pi,
  dst_rel s1 (RtDeflate14.setD_ls (RiskIface.df_l1 p0) p0) po pi -> em_inv_w s1 -> mt_inv_g w m p0 ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg p0) <= 3 ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= (2 * 2 ^ w) -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls
    p0) ->
  snd (s5_fast_emit s1) = fst (rt_fast_emit p0)
  /\ dst_rel (fst (s5_fast_emit s1)) (snd (rt_fast_emit p0)) po pi
  /\ em_core_w (fst (s5_fast_emit s1))
  /\ (snd (s5_fast_emit s1) = false -> em_inv_w (fst (s5_fast_emit s1))).
Proof.
  intros w m EP s1 p0 po pi Hd1 He1 Hm Hlev Hroom Hla1.
  pose proof ((m_cfg_facts_g w m) p0 Hm) as Hc.
  pose proof (cfg_geom _ _ _ Hc) as [Hw9 Hm9]. pose proof (pow_pos_w w Hw9) as Pw.
  pose proof ((mtg_ms _ _) p0 Hm) as Hms.
  pose proof ((mtg_fast _ _) p0 Hm ltac:(lia)) as Hfa.
  pose proof ((mtg_ml _ _) p0 Hm) as Hml.
  pose proof (RiskIface.mi_str _ Hms) as Hss0.
  destruct Hfa as [Hf1 Hf2]. change Chunk.MIN_MATCH with 3 in Hf1, Hf2.
  destruct ((rt_df_l1_facts_g w m) p0 Hm Hroom) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fpl & Fws & Fpm & Fml & Fms).
  pose proof ((mt_ws_g w m) p0 Hm) as Hws.
  set (l1 := RiskIface.df_l1 p0) in *.
  pose proof Hd1 as Hd1'. apply m_dst_split in Hd1' as [Hl1 Hn1].
  assert (Hgr1 : geom_rel s1 (RtDeflate14.setD_ls l1 p0)) by (destruct Hn1; assumption).
  pose proof ((m_s5_geom_cf_g w m) s1 _ Hgr1 Hc) as Hg1.
  assert (Hlb1 : 2 ^ (m + 6) <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s1) by (rewrite ((sgg_lit_bufsize _ _) _ Hg1);
    lia).
  pose proof (lzr_ml _ _ Hl1) as Eml. pose proof (lzr_ss _ _ Hl1) as Ess.
  pose proof (lzr_la _ _ Hl1) as Ela. pose proof (lzr_ms _ _ Hl1) as Ems.
  pose proof (lzr_win _ _ Hl1) as Hrw.
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Eml, Ess, Ela, Ems, Hrw. rewrite Fws, Hws in Hrw.
  unfold s5_fast_emit, rt_fast_emit. cbv zeta. fold l1.
  rewrite Eml. change ubsan_halts.Z.DeflateState.MIN_MATCH with 3. change Chunk.MIN_MATCH with 3.
  destruct (Z.leb_spec 3 (RtDeflate14.ls_matchlen l1)) as [Mt|Lt].
  - (* a match *)
    assert (Hml1 : RtDeflate14.ls_matchlen l1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)) by (destruct Fml; lia).
    pose proof (RiskIface.ms_fast_emit p0 Hms ((mtg_fast _ _) p0 Hm ltac:(lia)) Hla1 Mt) as Hlive.
    fold l1 in Hlive. rewrite ((cfg_max_dist _ _) _ Hc) in Hlive.
    assert (Edist : wrap32 (ubsan_halts.Z.DeflateState.ds_strstart s1 - ubsan_halts.Z.DeflateState.ds_match_start s1) =
      RtDeflate14.ls_strstart l1 - RtDeflate14.ls_matchstart l1)
      by (rewrite Ess, Ems; apply RiskIface.ms_wrap_dist; mpow; lia).
    rewrite Edist.
    destruct ((ep_dist _ EP) s1 (RtDeflate14.setD_ls l1 p0) po pi (RtDeflate14.ls_strstart l1 -
      RtDeflate14.ls_matchstart l1)
                (RtDeflate14.ls_matchlen l1 - 3) Hd1 He1 Hlb1 ltac:(lia)) as (T1 & T2 & T3 & T4).
    cbn [RtDeflate14.d_cfg RtDeflate14.d_ts RtDeflate14.setD_ls] in T1, T2, T3, T4 |- *.
    destruct (ubsan_halts.Z.Trees.tr_tally_dist s1 (RtDeflate14.ls_strstart l1 - RtDeflate14.ls_matchstart l1)
      (RtDeflate14.ls_matchlen l1 - 3))
      as [st bf] eqn:ET.
    destruct (PngModel.Trees.tr_tally_dist (RtDeflate14.ls_strstart l1 - RtDeflate14.ls_matchstart l1)
      (RtDeflate14.ls_matchlen l1 - 3)
                (Chunk.dg_sym_end (RtDeflate14.d_cfg p0)) (RtDeflate14.d_ts p0)) as [bf' ts'] eqn:ER.
    cbn [fst snd] in T1, T2, T3, T4 |- *. subst bf'.
    rewrite rt_ts_ls in T1. set (P1 := RtDeflate14.setD_ts ts' p0) in *.
    pose proof T1 as T1'. apply m_dst_split in T1' as [Hlz Hnl].
    pose proof (lzr_ml _ _ Hlz) as Eml'. pose proof (lzr_la _ _ Hlz) as Ela'.
    pose proof (lzr_ss _ _ Hlz) as Ess'.
    cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Eml', Ela', Ess'.
    assert (Hgt : geom_rel st (RtDeflate14.setD_ls l1 P1)) by (destruct Hnl; assumption).
    pose proof ((m_s5_geom_cf_g w m) st _ Hgt Hc) as Hgst.
    (* lookahead -= match_length *)
    assert (A1 : lz_rel (ubsan_halts.Z.DeflateState.set_lookahead st (ubsan_halts.Z.DeflateState.ds_lookahead st -
      ubsan_halts.Z.DeflateState.ds_match_length st))
                        (RtDeflate14.setD_ls (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 -
                          RtDeflate14.ls_matchlen l1) l1) P1))
      by (apply lz_set_lookahead; [exact Hlz | rewrite Ela', Eml'; reflexivity]).
    set (st1 := ubsan_halts.Z.DeflateState.set_lookahead st (ubsan_halts.Z.DeflateState.ds_lookahead st -
      ubsan_halts.Z.DeflateState.ds_match_length st)) in *.
    set (l2 := RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 - RtDeflate14.ls_matchlen l1) l1) in *.
    assert (Eml1 : ubsan_halts.Z.DeflateState.ds_match_length st1 = RtDeflate14.ls_matchlen l1) by (subst st1; rewrite
      ds_match_length__set_lookahead; exact Eml').
    assert (Ela1 : ubsan_halts.Z.DeflateState.ds_lookahead st1 = RtDeflate14.ls_lookahead l1 - RtDeflate14.ls_matchlen
      l1)
      by (subst st1; rewrite ds_lookahead__set_lookahead, Ela', Eml'; reflexivity).
    assert (Elz1 : ubsan_halts.Z.DeflateState.ds_max_lazy_match st1 = Chunk.dg_max_lazy_match (RtDeflate14.d_cfg p0))
      by (subst st1; rewrite ds_max_lazy_match__set_lookahead; exact (m_max_lazy st _ Hgt)).
    rewrite Eml1, Ela1, Elz1.
    assert (Hv1 : nonlz_view st1 = nonlz_view st) by reflexivity.
    assert (Hg_st1 : s5_geom_g w m st1) by (exact ((m_geom_nonlz_g w m) st st1 Hv1 Hgst)).
    assert (EBR : (RtDeflate14.ls_matchlen l2 <=? Chunk.dg_max_lazy_match (RtDeflate14.d_cfg p0)) && (3 <=?
      RtDeflate14.ls_lookahead l2)
                  = (RtDeflate14.ls_matchlen l1 <=? Chunk.dg_max_lazy_match (RtDeflate14.d_cfg p0))
                    && (3 <=? RtDeflate14.ls_lookahead l1 - RtDeflate14.ls_matchlen l1)) by (subst l2; rt_ls;
                      reflexivity).
    rewrite EBR.
    rt_ls.
    destruct (Z.leb (RtDeflate14.ls_matchlen l1) (Chunk.dg_max_lazy_match (RtDeflate14.d_cfg p0))
              && Z.leb 3 (RtDeflate14.ls_lookahead l1 - RtDeflate14.ls_matchlen l1)) eqn:EB; cbv iota beta.
    + (* insert the strings the match covers *)
      set (n := RtDeflate14.ls_matchlen l1 - 1).
      assert (A2 : lz_rel (ubsan_halts.Z.DeflateState.set_match_length st1 n) (RtDeflate14.setD_ls
        (RtDeflate14.setL_matchlen n l2) P1))
        by (apply lz_set_match_length; [exact A1 | reflexivity]).
      set (st2 := ubsan_halts.Z.DeflateState.set_match_length st1 n) in *.
      assert (Eml2 : ubsan_halts.Z.DeflateState.ds_match_length st2 = n) by (subst st2; rewrite
        ds_match_length__set_match_length; reflexivity).
      rewrite Eml2.
      assert (Hv2 : nonlz_view st2 = nonlz_view st) by reflexivity.
      assert (Hg_st2 : s5_geom_g w m st2) by (exact ((m_geom_nonlz_g w m) st st2 Hv2 Hgst)).
      assert (A2' : lz_rel st2 (RtDeflate14.setD_ls (RtDeflate14.setL_matchlen n (RtDeflate14.setL_matchlen n l2)) P1))
        by exact A2.
      assert (Hml258 : RtDeflate14.ls_matchlen l1 <= 258) by (destruct Fml; lia).
      assert (Q1 : cfg_facts_g w m (RtDeflate14.d_cfg P1)) by exact Hc.
      assert (Q2 : RtDeflate14.ls_windowsize (RtDeflate14.setL_matchlen n l2) = (2 * 2 ^ w)) by (subst l2; rt_ls;
        rewrite Fws; exact Hws).
      assert (Q3 : 1 <= n) by lia.
      assert (Q4 : n <= Z.of_nat (Z.to_nat n)) by lia.
      assert (Q5 : n < Z.of_nat (Z.to_nat n + 1)) by lia.
      assert (Q6 : 0 <= RtDeflate14.ls_strstart (RtDeflate14.setL_matchlen n l2)) by (subst l2; rt_ls; rewrite Fss;
        exact Hss0).
      assert (Q7 : RtDeflate14.ls_strstart (RtDeflate14.setL_matchlen n l2) + n + 2 < (2 * 2 ^ w)) by (subst l2; rt_ls;
        rewrite Fss; lia).
      destruct ((m_dfi_g w m) (Z.to_nat n) (Z.to_nat n + 1) st2 P1 (RtDeflate14.setL_matchlen n l2) n A2' Hg_st2 Q1 Q2
        Q3 Q4 Q5 Q6 Q7)
        as (D1 & D2 & D3).
      cbn [RtDeflate14.d_cfg] in D1, D3. subst P1. cbn [RtDeflate14.d_cfg RtDeflate14.setD_ts] in D1, D3. set (P1 :=
        RtDeflate14.setD_ts ts' p0) in *.
      subst l2.
      set (l3b := RtDeflate14.df_insert (Z.to_nat n + 1) (RtDeflate14.d_cfg p0) n
                    (RtDeflate14.setL_matchlen n (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 -
                      RtDeflate14.ls_matchlen l1) l1))) in *.
      pose proof (lzr_ss _ _ D1) as Ess3. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_matchlen
        RtDeflate14.ls_strstart] in Ess3.
      assert (A4 : lz_rel (ubsan_halts.Z.DeflateState.set_strstart (ubsan_halts.Z.DeflateBlk.deflate_fast_insert
        (Z.to_nat n) st2)
                             (ubsan_halts.Z.DeflateState.ds_strstart (ubsan_halts.Z.DeflateBlk.deflate_fast_insert
                               (Z.to_nat n) st2) + 1))
                          (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l3b + 1)
                            (RtDeflate14.setL_matchlen 0 l3b)) P1))
        by (apply lz_set_strstart; [exact D1 | rewrite Ess3; reflexivity]).
      cbn [fst snd].
      split; [reflexivity|].
      assert (Hvf : nonlz_view (ubsan_halts.Z.DeflateState.set_strstart (ubsan_halts.Z.DeflateBlk.deflate_fast_insert
        (Z.to_nat n) st2)
                                  (ubsan_halts.Z.DeflateState.ds_strstart (ubsan_halts.Z.DeflateBlk.deflate_fast_insert
                                    (Z.to_nat n) st2) + 1))
                    = nonlz_view st) by (cbv beta; rewrite <- Hv2, <- D2; reflexivity).
      split.
      * replace (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l3b + 1)
        (RtDeflate14.setL_matchlen 0 l3b))
                   (RtDeflate14.setD_ts ts' (RtDeflate14.setD_ls l1 p0)))
          with (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l3b + 1)
            (RtDeflate14.setL_matchlen 0 l3b))
                   (RtDeflate14.setD_ls l1 (RtDeflate14.setD_ts ts' p0))) by (destruct p0; reflexivity).
        eapply m_lz_step; [exact T1 | exact Hvf | exact A4].
      * split; [exact (em_core_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) T3)|].
        intros E. exact (em_inv_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) (T4 E)).
    + (* skip them and re-seed the hash *)
      set (mlen := RtDeflate14.ls_matchlen l1) in *.
      assert (B1 : lz_rel (ubsan_halts.Z.DeflateState.set_strstart st1 (ubsan_halts.Z.DeflateState.ds_strstart st1 +
        mlen))
                          (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l1 + mlen) l2) P1)).
      { apply lz_set_strstart; [exact A1|].
        subst st1. rewrite ds_strstart__set_lookahead, Ess'. reflexivity. }
      set (sb1 := ubsan_halts.Z.DeflateState.set_strstart st1 (ubsan_halts.Z.DeflateState.ds_strstart st1 + mlen)) in *.
      assert (B2 : lz_rel (ubsan_halts.Z.DeflateState.set_match_length sb1 0)
                          (RtDeflate14.setD_ls (RtDeflate14.setL_matchlen 0 (RtDeflate14.setL_strstart
                            (RtDeflate14.ls_strstart l1 + mlen) l2)) P1))
        by (apply lz_set_match_length; [exact B1 | reflexivity]).
      set (sb2 := ubsan_halts.Z.DeflateState.set_match_length sb1 0) in *.
      set (l3 := RtDeflate14.setL_matchlen 0 (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l1 + mlen) l2)) in *.
      assert (Ess2 : ubsan_halts.Z.DeflateState.ds_strstart sb2 = RtDeflate14.ls_strstart l1 + mlen).
      { subst sb2 sb1. rewrite ds_strstart__set_match_length, ds_strstart__set_strstart.
        subst st1. rewrite ds_strstart__set_lookahead, Ess'. reflexivity. }
      assert (Ew0 : arr_get (ubsan_halts.Z.DeflateState.ds_window sb2) (ubsan_halts.Z.DeflateState.ds_strstart sb2) =
        RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1 + mlen)).
      { assert (Hwst : arr_rel (ubsan_halts.Z.DeflateState.ds_window st) (RtDeflate14.ls_window l1) 0 (2 * 2 ^ w))
          by (pose proof (lzr_win _ _ Hlz) as W; cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in W; rewrite Fws, Hws in W;
            exact W).
        rewrite Ess2. subst sb2 sb1 st1.
        rewrite ds_window__set_match_length, ds_window__set_strstart, ds_window__set_lookahead.
        apply Hwst. lia. }
      assert (B3 : lz_rel (ubsan_halts.Z.DeflateState.set_ins_h sb2 (arr_get (ubsan_halts.Z.DeflateState.ds_window sb2)
        (ubsan_halts.Z.DeflateState.ds_strstart sb2)))
                          (RtDeflate14.setD_ls (RtDeflate14.setL_insh (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart
                            l1 + mlen)) l3) P1))
        by (apply lz_set_ins_h; [exact B2 | exact Ew0]).
      set (sb3 := ubsan_halts.Z.DeflateState.set_ins_h sb2 (arr_get (ubsan_halts.Z.DeflateState.ds_window sb2)
        (ubsan_halts.Z.DeflateState.ds_strstart sb2))) in *.
      assert (Ew1 : arr_get (ubsan_halts.Z.DeflateState.ds_window sb3) (ubsan_halts.Z.DeflateState.ds_strstart sb3 + 1)
        = RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1 + mlen + 1)).
      { assert (Hwst : arr_rel (ubsan_halts.Z.DeflateState.ds_window st) (RtDeflate14.ls_window l1) 0 (2 * 2 ^ w))
          by (pose proof (lzr_win _ _ Hlz) as W; cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in W; rewrite Fws, Hws in W;
            exact W).
        subst sb3. rewrite ds_strstart__set_ins_h, ds_window__set_ins_h, Ess2. subst sb2 sb1 st1.
        rewrite ds_window__set_match_length, ds_window__set_strstart, ds_window__set_lookahead.
        apply Hwst. lia. }
      assert (Eh : ubsan_halts.Z.DeflateLz.update_hash sb3 (ubsan_halts.Z.DeflateState.ds_ins_h sb3) (arr_get
        (ubsan_halts.Z.DeflateState.ds_window sb3) (ubsan_halts.Z.DeflateState.ds_strstart sb3 + 1))
                   = RtDeflate14.update_hash (RtDeflate14.d_cfg p0) (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart
                     l1 + mlen))
                       (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1 + mlen + 1))).
      { rewrite Ew1. subst sb3. rewrite ds_ins_h__set_ins_h, Ew0.
        apply (m_update_hash_g (m + 7)); [lia | | | exact ((cfg_hash_mask _ _) _ Hc)].
        - rewrite ds_hash_shift__set_ins_h. subst sb2 sb1 st1. rewrite ds_hash_shift__set_match_length,
            ds_hash_shift__set_strstart, ds_hash_shift__set_lookahead, ((sgg_hash_shift _ _) _ Hgst), ((cfg_hash_shift _ _) _ Hc).
          reflexivity.
        - rewrite ds_hash_mask__set_ins_h. subst sb2 sb1 st1. rewrite ds_hash_mask__set_match_length,
            ds_hash_mask__set_strstart, ds_hash_mask__set_lookahead. exact ((sgg_hash_mask _ _) _ Hgst). }
      assert (B4 : lz_rel (ubsan_halts.Z.DeflateState.set_ins_h sb3 (ubsan_halts.Z.DeflateLz.update_hash sb3
        (ubsan_halts.Z.DeflateState.ds_ins_h sb3) (arr_get (ubsan_halts.Z.DeflateState.ds_window sb3)
        (ubsan_halts.Z.DeflateState.ds_strstart sb3 + 1))))
                          (RtDeflate14.setD_ls (RtDeflate14.setL_insh (RtDeflate14.update_hash (RtDeflate14.d_cfg p0)
                            (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1 + mlen))
                                                       (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1 + mlen +
                                                         1))) l3) P1)).
      { pose proof (lz_set_ins_h sb3 P1 _ _ _ B3 Eh) as H. exact H. }
      cbn [fst snd].
      split; [reflexivity|].
      set (sfin := ubsan_halts.Z.DeflateState.set_ins_h sb3 (ubsan_halts.Z.DeflateLz.update_hash sb3
        (ubsan_halts.Z.DeflateState.ds_ins_h sb3) (arr_get (ubsan_halts.Z.DeflateState.ds_window sb3)
        (ubsan_halts.Z.DeflateState.ds_strstart sb3 + 1)))) in *.
      assert (Hvf : nonlz_view sfin = nonlz_view st) by reflexivity.
      split.
      * subst P1.
        replace (RtDeflate14.setD_ls _ (RtDeflate14.setD_ts ts' (RtDeflate14.setD_ls l1 p0)))
          with (RtDeflate14.setD_ls (RtDeflate14.setL_insh (RtDeflate14.update_hash (RtDeflate14.d_cfg p0)
            (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1 + mlen))
                                            (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1 + mlen + 1))) l3)
                  (RtDeflate14.setD_ls l1 (RtDeflate14.setD_ts ts' p0))) by (subst l3 l2; destruct p0; reflexivity).
        eapply m_lz_step; [exact T1 | exact Hvf | exact B4].
      * split; [exact (em_core_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) T3)|].
        intros E. exact (em_inv_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) (T4 E)).
  - (* a literal *)
    assert (Ew : arr_get (ubsan_halts.Z.DeflateState.ds_window s1) (ubsan_halts.Z.DeflateState.ds_strstart s1) =
      RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1))
      by (rewrite Ess; apply Hrw; rewrite Fss; lia).
    rewrite Ew.
    destruct ((ep_lit _ EP) s1 (RtDeflate14.setD_ls l1 p0) po pi (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1))
      Hd1 He1 Hlb1)
      as (T1 & T2 & T3 & T4).
    cbn [RtDeflate14.d_cfg RtDeflate14.d_ts RtDeflate14.setD_ls] in T1, T2, T3, T4 |- *.
    destruct (ubsan_halts.Z.Trees.tr_tally_lit s1 (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1))) as [st bf]
      eqn:ET.
    destruct (PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1)) (Chunk.dg_sym_end
      (RtDeflate14.d_cfg p0)) (RtDeflate14.d_ts p0))
      as [bf' ts'] eqn:ER.
    cbn [fst snd] in T1, T2, T3, T4 |- *. subst bf'.
    rewrite rt_ts_ls in T1. set (P1 := RtDeflate14.setD_ts ts' p0) in *.
    pose proof T1 as T1'. apply m_dst_split in T1' as [Hlz Hnl].
    pose proof (lzr_la _ _ Hlz) as Ela'. pose proof (lzr_ss _ _ Hlz) as Ess'.
    cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Ela', Ess'.
    assert (C1 : lz_rel (ubsan_halts.Z.DeflateState.set_lookahead st (ubsan_halts.Z.DeflateState.ds_lookahead st - 1))
                        (RtDeflate14.setD_ls (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 - 1) l1) P1))
      by (apply lz_set_lookahead; [exact Hlz | rewrite Ela'; reflexivity]).
    assert (C2 : lz_rel (ubsan_halts.Z.DeflateState.set_strstart (ubsan_halts.Z.DeflateState.set_lookahead st
      (ubsan_halts.Z.DeflateState.ds_lookahead st - 1))
                           (ubsan_halts.Z.DeflateState.ds_strstart (ubsan_halts.Z.DeflateState.set_lookahead st
                             (ubsan_halts.Z.DeflateState.ds_lookahead st - 1)) + 1))
                        (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l1 + 1)
                                       (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 - 1) l1)) P1))
      by (apply lz_set_strstart; [exact C1 | rewrite ds_strstart__set_lookahead, Ess'; reflexivity]).
    split; [reflexivity|].
    set (sfin := ubsan_halts.Z.DeflateState.set_strstart (ubsan_halts.Z.DeflateState.set_lookahead st
      (ubsan_halts.Z.DeflateState.ds_lookahead st - 1))
                   (ubsan_halts.Z.DeflateState.ds_strstart (ubsan_halts.Z.DeflateState.set_lookahead st
                     (ubsan_halts.Z.DeflateState.ds_lookahead st - 1)) + 1)) in *.
    assert (Hvf : nonlz_view sfin = nonlz_view st) by reflexivity.
    split.
    + subst P1.
      replace (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l1 + 1)
        (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 - 1) l1))
                 (RtDeflate14.setD_ts ts' (RtDeflate14.setD_ls l1 p0)))
        with (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l1 + 1)
          (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 - 1) l1))
                 (RtDeflate14.setD_ls l1 (RtDeflate14.setD_ts ts' p0))) by (destruct p0; reflexivity).
      eapply m_lz_step; [exact T1 | exact Hvf | exact C2].
    + split; [exact (em_core_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) T3)|].
      intros E. exact (em_inv_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) (T4 E)).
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

Theorem m_fast_emit : forall s1 p0 po pi,
  dst_rel s1 (RtDeflate14.setD_ls (RiskIface.df_l1 p0) p0) po pi -> em_inv s1 -> mt_inv p0 ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg p0) <= 3 ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= 65536 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  snd (s5_fast_emit s1) = fst (rt_fast_emit p0)
  /\ dst_rel (fst (s5_fast_emit s1)) (snd (rt_fast_emit p0)) po pi
  /\ em_core (fst (s5_fast_emit s1))
  /\ (snd (s5_fast_emit s1) = false -> em_inv (fst (s5_fast_emit s1))).
Proof.
  intros s1 p0 po pi Hd He Hm Hlev Hroom Hla.
  destruct (m_fast_emit_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s1 p0 po pi Hd (em_inv_w_of s1 He) (mt_inv_to_g p0 Hm)
              Hlev Hroom Hla) as (A1 & A2 & A3 & A4).
  assert (Ec : RtDeflate14.d_cfg (snd (rt_fast_emit p0)) = RtDeflate14.d_cfg p0)
    by (unfold rt_fast_emit; cbv zeta;
        repeat (match goal with |- context [if ?c then _ else _] => destruct c end); reflexivity).
  assert (L : 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize (fst (s5_fast_emit s1))).
  { assert (Hc' : cfg_facts (RtDeflate14.d_cfg (snd (rt_fast_emit p0)))) by (rewrite Ec; exact (m_cfg_facts p0 Hm)).
    rewrite (sg_lit_bufsize _ (MFill3.m_s5_geom_cf _ _ (proj1 A2) Hc')). lia. }
  split; [exact A1|]. split; [exact A2|]. split; [exact (em_core_of_w _ L A3)|].
  intros E. exact (em_inv_of_w _ L (A4 E)).
Qed.
