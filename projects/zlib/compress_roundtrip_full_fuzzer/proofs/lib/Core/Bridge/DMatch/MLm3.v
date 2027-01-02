(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MLm3 — group M: pair D20, [longest_match] whole.

    S5's [longest_match] returns the state with [match_start] set at the
    last hit and the length; RT's returns the length and the start.  Under
    [lz_rel] and [geom_rel] the lengths agree and S5's state is related to
    RT's window state with [match_start := ] RT's start.  The caller's
    facts: [strstart] has room for a full match ([strstart + 262 <= 65536],
    what [fill_window] leaves), the candidate is a real earlier position,
    and the hash chains point below [strstart] (group R's [ms_chain_ok],
    after the caller's [insert_string]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MLm1 Core.Bridge.DMatch.MLm2
  Core.Bridge.DMatch.MChainW.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma m_chain_range : forall level, 1 <= level <= 9 -> 4 <= Chunk.cfg_max_chain level <= 4096.
Proof.
  intros level Hl.
  assert (Hc : level = 1 \/ level = 2 \/ level = 3 \/ level = 4 \/ level = 5
               \/ level = 6 \/ level = 7 \/ level = 8 \/ level = 9) by lia.
  destruct Hc as [->|[->|[->|[->|[->|[->|[->|[->| -> ]]]]]]]]; vm_compute; split; discriminate.
Qed.

Theorem m_longest_match_g : forall w m s t cm,
  lz_rel s t -> geom_rel s t -> s5_geom_g w m s -> cfg_facts_g w m (RtDeflate14.d_cfg t) ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 2 * 2 ^ w ->
  1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) -> RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + 262 <= 2 * 2 ^ w
    ->
  1 <= cm < RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) <= 258 ->
  forall WS, pv_clg w (RtDeflate14.d_ls t) (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) WS -> WS (Z.land cm (2 ^ w -
    1)) ->
  snd (ubsan_halts.Z.DeflateLz.longest_match s cm) = fst (RtDeflate14.longest_match (RtDeflate14.d_cfg t)
    (RtDeflate14.d_ls t) cm)
  /\ lz_rel (fst (ubsan_halts.Z.DeflateLz.longest_match s cm))
            (RtDeflate14.setD_ls (RtDeflate14.setL_matchstart (snd (RtDeflate14.longest_match (RtDeflate14.d_cfg t)
              (RtDeflate14.d_ls t) cm)) (RtDeflate14.d_ls t)) t)
  /\ nonlz_view (fst (ubsan_halts.Z.DeflateLz.longest_match s cm)) = nonlz_view s.
Proof.
  intros w m s t cm Hl Hgr Hg Hc Hlev Hws Hss1 Hss2 Hcm Hpl WS Hprev Hcw.
  pose proof (cfg_geom _ _ _ Hc) as [Hw _].
  pose proof (pow_pos_w w Hw) as Pw.
  set (l := RtDeflate14.d_ls t) in *. set (g := RtDeflate14.d_cfg t) in *.
  pose proof (m_chain_range (Chunk.dg_level g) Hlev) as Hch.
  assert (Ecm : Chunk.dg_max_chain_length g = Chunk.cfg_max_chain (Chunk.dg_level g)) by (destruct Hc; assumption).
  unfold geom_rel in Hgr. cbv zeta in Hgr.
  destruct Hgr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hgood & _ & Hnice & Hmaxc & _).
  fold g in Hgood, Hnice, Hmaxc.
  pose proof (lzr_ss _ _ Hl) as Ess. pose proof (lzr_pl _ _ Hl) as Epl. pose proof (lzr_la _ _ Hl) as Ela.
  pose proof (lzr_win _ _ Hl) as Hrw. fold l in Ess, Epl, Ela, Hrw. rewrite Hws in Hrw.
  unfold ubsan_halts.Z.DeflateLz.longest_match, RtDeflate14.longest_match. cbv zeta.
  rewrite Hmaxc, Hgood, Hnice, Ess, Epl, Ela, (sgg_w_size _ _ _ Hg).
  change ubsan_halts.Z.DeflateState.MIN_LOOKAHEAD with 262. change ubsan_halts.Z.DeflateState.NIL with 0. change
    RtDeflate14.NIL with 0.
  rewrite (cfg_max_dist _ _ _ Hc).
  rewrite (Hrw (RtDeflate14.ls_strstart l + RtDeflate14.ls_prevlen l - 1)), (Hrw (RtDeflate14.ls_strstart l +
    RtDeflate14.ls_prevlen l)) by lia.
  set (chain0 := if Chunk.dg_good_match g <=? RtDeflate14.ls_prevlen l
                 then Z.shiftr (Chunk.dg_max_chain_length g) 2 else Chunk.dg_max_chain_length g).
  assert (Hc0 : 1 <= chain0 <= 4096).
  { subst chain0. rewrite Ecm. destruct (Chunk.dg_good_match g <=? RtDeflate14.ls_prevlen l); [|lia].
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4.
    split; [apply Z.div_le_lower_bound; lia | apply Z.div_le_upper_bound; lia]. }
  assert (Hc1 : chain0 <= Chunk.dg_max_chain_length g).
  { subst chain0. destruct (Chunk.dg_good_match g <=? RtDeflate14.ls_prevlen l); [|lia].
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. apply Z.div_le_upper_bound; lia. }
  set (nice := if RtDeflate14.ls_lookahead l <? Chunk.dg_nice_match g then RtDeflate14.ls_lookahead l else
    Chunk.dg_nice_match g).
  set (limit := if 2 ^ w - 262 <? RtDeflate14.ls_strstart l then RtDeflate14.ls_strstart l - (2 ^ w - 262) else 0).
  set (c := {| PngModel.Deflate.x_win := RtDeflate14.ls_window l; PngModel.Deflate.x_prev := RtDeflate14.ls_prev l;
    PngModel.Deflate.x_scan := RtDeflate14.ls_strstart l;
               PngModel.Deflate.x_nice := nice; PngModel.Deflate.x_limit := limit; PngModel.Deflate.x_wmask :=
                 Chunk.dg_w_mask g |}).
  set (st0 := {| PngModel.Deflate.m_cur := cm; PngModel.Deflate.m_best := RtDeflate14.ls_prevlen l;
    PngModel.Deflate.m_start := RtDeflate14.ls_matchstart l;
                 PngModel.Deflate.m_end1 := RtDeflate14.ls_window l (RtDeflate14.ls_strstart l + RtDeflate14.ls_prevlen
                   l - 1);
                 PngModel.Deflate.m_end := RtDeflate14.ls_window l (RtDeflate14.ls_strstart l + RtDeflate14.ls_prevlen
                   l);
                 PngModel.Deflate.m_chain := chain0 |}).
  assert (HL0 : lzm t s (RtDeflate14.m_start st0)) by exact Hl.
  assert (P1 : 1 <= RtDeflate14.m_cur st0 < RtDeflate14.ls_strstart l) by exact Hcm.
  assert (P2 : 0 <= RtDeflate14.m_best st0 <= 258) by exact Hpl.
  assert (P3 : 1 <= RtDeflate14.m_chain st0 <= Z.of_nat (Z.to_nat chain0)) by (cbn [RtDeflate14.m_chain st0]; lia).
  assert (P4 : RtDeflate14.m_chain st0 < Z.of_nat (Z.to_nat (Chunk.dg_max_chain_length g) + 2)) by (cbn
    [RtDeflate14.m_chain st0]; lia).
  assert (P5 : RtDeflate14.m_chain st0 <= 4096) by (cbn [RtDeflate14.m_chain st0]; lia).
  assert (Hlim : 0 <= limit) by (subst limit; destruct (Z.ltb_spec (2 ^ w - 262) (RtDeflate14.ls_strstart l)); lia).
  destruct (m_lm_loop_g w m t c nice limit Hw eq_refl eq_refl eq_refl eq_refl eq_refl (cfg_w_mask _ _ _ Hc) Hws
              (conj Hss1 Hss2) Hlim WS Hprev
              (Z.to_nat chain0) (Z.to_nat (Chunk.dg_max_chain_length g) + 2) s st0 HL0 Hg P1 Hcw P2 P3 P4 P5)
    as (R1 & R2 & R3).
  cbv zeta in R1, R2, R3. cbn [RtDeflate14.m_cur RtDeflate14.m_best RtDeflate14.m_chain RtDeflate14.m_end1
    RtDeflate14.m_end st0] in R1, R2, R3.
  destruct (ubsan_halts.Z.DeflateLz.longest_match_loop (Z.to_nat chain0) s cm chain0 (RtDeflate14.ls_prevlen l) nice
    limit
              (RtDeflate14.ls_window l (RtDeflate14.ls_strstart l + RtDeflate14.ls_prevlen l - 1))
              (RtDeflate14.ls_window l (RtDeflate14.ls_strstart l + RtDeflate14.ls_prevlen l))) as [s' best] eqn:EL.
  cbn [fst snd] in R1, R2, R3.
  unfold lzm in R2. pose proof (lzr_la _ _ R2) as Ela'.
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_matchstart RtDeflate14.ls_lookahead] in Ela'. fold l in
    Ela'.
  rewrite Ela', R1.
  destruct (RtDeflate14.m_best (RtDeflate14.lm_loop (Z.to_nat (Chunk.dg_max_chain_length g) + 2) c st0) <=?
    RtDeflate14.ls_lookahead l);
    cbn [fst snd]; (split; [reflexivity|]); (split; [exact R2 | exact R3]).
Qed.
Theorem m_longest_match : forall s t cm,
  lz_rel s t -> geom_rel s t -> s5_geom s -> cfg_facts (RtDeflate14.d_cfg t) ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536 ->
  1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) -> RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + 262 <= 65536 ->
  1 <= cm < RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) <= 258 ->
  (* J2-G2 batch: [prev] on the reachable slots [WS], the start [cm] on one of them *)
  forall WS, pv_cl (RtDeflate14.d_ls t) (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) WS -> WS (Z.land cm 32767) ->
  snd (ubsan_halts.Z.DeflateLz.longest_match s cm) = fst (RtDeflate14.longest_match (RtDeflate14.d_cfg t)
    (RtDeflate14.d_ls t) cm)
  /\ lz_rel (fst (ubsan_halts.Z.DeflateLz.longest_match s cm))
            (RtDeflate14.setD_ls (RtDeflate14.setL_matchstart (snd (RtDeflate14.longest_match (RtDeflate14.d_cfg t)
              (RtDeflate14.d_ls t) cm)) (RtDeflate14.d_ls t)) t)
  /\ nonlz_view (fst (ubsan_halts.Z.DeflateLz.longest_match s cm)) = nonlz_view s.
Proof.
  intros s t cm Hl Hgr Hg Hc Hlev Hws Hss1 Hss2 Hcm Hpl WS Hprev Hcw.
  exact (m_longest_match_g 15 8 s t cm Hl Hgr (s5_geom_to_g s Hg) (cfg_facts_to_g _ Hc) Hlev Hws Hss1 Hss2 Hcm Hpl
           WS (proj1 (pv_cl_is_g _ _ _) Hprev) Hcw).
Qed.
