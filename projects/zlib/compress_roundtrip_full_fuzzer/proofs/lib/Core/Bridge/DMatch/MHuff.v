(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MHuff — group M: pair D16-huff, the whole [deflate_huff] ([m_deflate_huff]).

    OWNER:              (J2,           item 1; the held D16-huff pair).

    S5's [deflate_huff] (Z/DeflateBlk) against RT's [deflate_huff] (Spec/PngModel/Deflate), in the shape of the
    deflate_fast pair (MFast1 / MFast4-7):
    - [m_huff_early]: the top-of-trip fill (both fill only at lookahead 0) and its two early exits;
    - [m_huff_emit]: the literal ([MFast5]'s literal branch, with match_length := 0 first);
    - [m_huff_step]: one trip, related by MFast6's [fstep_rel] (the measure [msr] drops on every continuing trip);
    - [m_huff_loop] / [m_deflate_huff]: MFast7's loop and tail, the tail with [insert := 0] on both sides.
    deflate_huff never inserts a hash and never searches, so group R's chain invariant survives a trip by
    monotonicity alone ([ms_inv_adv]): [head] / [prev] are untouched and [strstart] only grows.

    The fuel is relational as in MFast7: both fuels start above RT's [msr], which drops on every continuing trip,
    so neither loop runs out.  No S5-only termination fact is used. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6
  Core.Bridge.DMatch.MFast7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  Both trips, cut after the fill                                        *)
(* ------------------------------------------------------------------------- *)

Definition s5_huff_early (s : ubsan_halts.Z.DeflateState.deflate_state) (flush : Z) :
  ubsan_halts.Z.DeflateState.deflate_state * option ubsan_halts.Z.DeflateBlk.loop_out :=
  if Z.eqb (ubsan_halts.Z.DeflateState.ds_lookahead s) 0 then
    let s := ubsan_halts.Z.DeflateLz.fill_window s in
    if Z.eqb (ubsan_halts.Z.DeflateState.ds_lookahead s) 0 then
      if Z.eqb flush Z_NO_FLUSH then (s, Some (ubsan_halts.Z.DeflateBlk.LRet ubsan_halts.Z.DeflateLz.need_more)) else
        (s, Some ubsan_halts.Z.DeflateBlk.LBreak)
    else (s, None)
  else (s, None).

Definition s5_huff_emit (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state * bool
  :=
  let s := ubsan_halts.Z.DeflateState.set_match_length s 0 in
  let '(s, bflush) := ubsan_halts.Z.Trees.tr_tally_lit s (arr_get (ubsan_halts.Z.DeflateState.ds_window s)
    (ubsan_halts.Z.DeflateState.ds_strstart s)) in
  let s := ubsan_halts.Z.DeflateState.set_lookahead s (ubsan_halts.Z.DeflateState.ds_lookahead s - 1) in
  let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
  (s, bflush).

Lemma m_s5_huff_body_shape : forall s flush,
  ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush
  = match s5_huff_early s flush with
    | (s', Some o) => (s', o)
    | (s', None) => let (s3, bf) := s5_huff_emit s' in s5_flush_step s3 bf
    end.
Proof.
  intros s flush. unfold ubsan_halts.Z.DeflateBlk.deflate_huff_body. fold (s5_huff_early s flush).
  destruct (s5_huff_early s flush) as [s' [o|]]; [reflexivity|].
  unfold s5_huff_emit, s5_flush_step. cbv zeta.
  destruct (ubsan_halts.Z.Trees.tr_tally_lit _ _) as [s4 bf]. reflexivity.
Qed.

Definition rt_huff_emit (p0 : RtDeflate14.DSt) : bool * RtDeflate14.DSt :=
  let g := RtDeflate14.d_cfg p0 in
  let l0 := RtDeflate14.setL_matchlen 0 (RtDeflate14.d_ls p0) in
  let tt := PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window l0 (RtDeflate14.ls_strstart l0)) (Chunk.dg_sym_end g)
    (RtDeflate14.d_ts p0) in
  (fst tt, RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l0 + 1) (RtDeflate14.setL_lookahead
    (RtDeflate14.ls_lookahead l0 - 1) l0))
                      (RtDeflate14.setD_ts (snd tt) p0)).

Lemma m_rt_dh_body_shape : forall flush p0,
  RtDeflate14.dh_body flush p0 = rt_flush_step (fst (rt_huff_emit p0)) (snd (rt_huff_emit p0)).
Proof.
  intros flush p0. unfold rt_flush_step.
  (* [fb14] RT's loop body calls RT's FLUSH_BLOCK at 0; the twin's at 0 is the same term once reduced *)
  change (RtDeflate14.flush_block 0) with
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0).
  reflexivity.
Qed.

Lemma dh_fill_cfg : forall t, RtDeflate14.d_cfg (RtDeflate14.dh_fill t) = RtDeflate14.d_cfg t.
Proof. intros t. unfold RtDeflate14.dh_fill, RtDeflate14.fill_if. destruct (RtDeflate14.dh_need t); reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The top-of-trip fill                                                  *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_early_g : forall gw gm s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  let e := s5_huff_early s flush in
  let p0 := RtDeflate14.dh_fill t in
  dst_rel (fst e) p0 po pi /\ mt_inv_g gw gm p0 /\ em_inv_w (fst e)
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm p0)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)
     = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
  /\ match snd e with
     | Some (ubsan_halts.Z.DeflateBlk.LRet b) => b = ubsan_halts.Z.DeflateLz.need_more /\ (RtDeflate14.dh_need t &&
       RtDeflate14.dh_need p0) = true /\ Z.eqb flush 0 = true
     | Some ubsan_halts.Z.DeflateBlk.LBreak => (RtDeflate14.dh_need t && RtDeflate14.dh_need p0) = true /\ Z.eqb flush 0
       = false
     | Some ubsan_halts.Z.DeflateBlk.LCont => False
     | None => (RtDeflate14.dh_need t && RtDeflate14.dh_need p0) = false /\ 1 <= RtDeflate14.ls_lookahead
       (RtDeflate14.d_ls p0)
     end.
Proof.
  intros gw gm s t po pi flush Hd Hm He e p0.
  pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) Hd))) as Ela.
  pose proof ((m_cfg_facts_g gw gm) t Hm) as Hc.
  pose proof (RiskIface.mi_look _ ((mtg_ms _ _) t Hm)) as Hlk.
  subst e p0. unfold s5_huff_early, RtDeflate14.dh_fill, RtDeflate14.dh_need.
  change Z_NO_FLUSH with 0.
  rewrite Ela.
  destruct (Z.eqb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)) 0) as [L0|L0]; cbn [andb fst snd].
  - destruct ((m_fill_window_g gw gm) s t po pi Hd Hm ltac:(lia)) as (F1 & F2 & F3 & F4).
    pose proof ((m_fill_measure_g gw) t ((cfg_w_size _ _) _ Hc)) as Fm.
    pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) F1))) as Ela'.
    pose proof (RiskIface.mi_look _ ((mtg_ms _ _) _ F2)) as Hlk'.
    rewrite Ela'.
    assert (He' : em_inv_w (ubsan_halts.Z.DeflateLz.fill_window s)) by (exact (em_inv_w_frame s _ F4 He)).
    destruct (Z.eqb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.fill_if true t))) 0) as [L1|L1];
      [destruct (Z.eqb_spec flush 0) as [Fz|Fz]|]; cbn [andb fst snd];
      (split; [exact F1|]); (split; [exact F2|]); (split; [exact He'|]); (split; [exact Fm|]).
    + split; [reflexivity|]. split; reflexivity.
    + split; reflexivity.
    + split; [reflexivity | lia].
  - change (RtDeflate14.fill_if false t) with t.
    split; [exact Hd|]. split; [exact Hm|]. split; [exact He|]. split; [reflexivity|].
    split; [reflexivity | lia].
Qed.
(* Corollary of the general lemma above. *)
Theorem m_huff_early : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let e := s5_huff_early s flush in
  let p0 := RtDeflate14.dh_fill t in
  dst_rel (fst e) p0 po pi /\ mt_inv p0 /\ em_inv (fst e)
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm p0)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)
     = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
  /\ match snd e with
     | Some (ubsan_halts.Z.DeflateBlk.LRet b) => b = ubsan_halts.Z.DeflateLz.need_more /\ (RtDeflate14.dh_need t &&
       RtDeflate14.dh_need p0) = true /\ Z.eqb flush 0 = true
     | Some ubsan_halts.Z.DeflateBlk.LBreak => (RtDeflate14.dh_need t && RtDeflate14.dh_need p0) = true /\ Z.eqb flush 0
       = false
     | Some ubsan_halts.Z.DeflateBlk.LCont => False
     | None => (RtDeflate14.dh_need t && RtDeflate14.dh_need p0) = false /\ 1 <= RtDeflate14.ls_lookahead
       (RtDeflate14.d_ls p0)
     end.
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_huff_early_g 15 8 s t po pi flush Hd (mt_inv_to_g t Hm) (em_inv_w_of s He)) as G.
  cbv zeta in G |- *. destruct G as (A & B & C & D & E).
  (* mt_inv back: dh_fill touches only d_ls and d_strm, so the wrap is t's *)
  assert (Mt : mt_inv (RtDeflate14.dh_fill t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|].
    unfold RtDeflate14.dh_fill, RtDeflate14.fill_if. destruct (RtDeflate14.dh_need t); exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact Mt|].
  split; [|split; [exact D | exact E]].
  apply em_inv_of_w; [|exact C].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 A) B))). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The literal                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_emit_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s1 p0 po pi,
  dst_rel s1 p0 po pi -> em_inv_w s1 -> mt_inv_g gw gm p0 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  snd (s5_huff_emit s1) = fst (rt_huff_emit p0)
  /\ dst_rel (fst (s5_huff_emit s1)) (snd (rt_huff_emit p0)) po pi
  /\ em_core_w (fst (s5_huff_emit s1))
  /\ (snd (s5_huff_emit s1) = false -> em_inv_w (fst (s5_huff_emit s1))).
Proof.
  intros gw gm EP s1 p0 po pi Hd He Hm Hla1.
  pose proof ((mtg_ms _ _) p0 Hm) as Hms.
  pose proof (RiskIface.mi_room _ Hms) as Hrm. pose proof (RiskIface.mi_str _ Hms) as Hss0.
  pose proof ((mt_ws_g gw gm) p0 Hm) as Hws. rewrite Hws in Hrm.
  (* match_length := 0 on both sides *)
  assert (Hd0 : dst_rel (ubsan_halts.Z.DeflateState.set_match_length s1 0) (RtDeflate14.setD_ls
    (RtDeflate14.setL_matchlen 0 (RtDeflate14.d_ls p0)) p0) po pi).
  { pose proof Hd as Hd'. apply m_dst_split in Hd' as [Hl Hn].
    assert (Hl' : lz_rel s1 (RtDeflate14.setD_ls (RtDeflate14.d_ls p0) p0)) by (rewrite rt_setD_ls_eta; exact Hl).
    assert (Hd'' : dst_rel s1 (RtDeflate14.setD_ls (RtDeflate14.d_ls p0) p0) po pi) by (rewrite rt_setD_ls_eta; exact
      Hd).
    exact (m_lz_step s1 (ubsan_halts.Z.DeflateState.set_match_length s1 0) (RtDeflate14.setD_ls (RtDeflate14.d_ls p0)
      p0) (RtDeflate14.setL_matchlen 0 (RtDeflate14.d_ls p0))
             po pi Hd'' eq_refl (lz_set_match_length s1 p0 (RtDeflate14.d_ls p0) 0 0 Hl' eq_refl)). }
  assert (He0 : em_inv_w (ubsan_halts.Z.DeflateState.set_match_length s1 0))
    by (exact (em_inv_w_frame s1 (ubsan_halts.Z.DeflateState.set_match_length s1 0)
                 (MFill2.m_em_of_nonlz s1 (ubsan_halts.Z.DeflateState.set_match_length s1 0) eq_refl) He)).
  pose proof Hd0 as Hd0'. apply m_dst_split in Hd0' as [Hl1 Hn1].
  pose proof (lzr_ss _ _ Hl1) as Ess. pose proof (lzr_win _ _ Hl1) as Hrw.
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_matchlen RtDeflate14.ls_strstart RtDeflate14.ls_window
    RtDeflate14.ls_windowsize] in Ess, Hrw.
  rewrite Hws in Hrw. unfold arr_rel in Hrw.
  unfold s5_huff_emit, rt_huff_emit. cbv zeta.
  set (s1' := ubsan_halts.Z.DeflateState.set_match_length s1 0) in *.
  set (l0 := RtDeflate14.setL_matchlen 0 (RtDeflate14.d_ls p0)) in *.
  assert (Ew : arr_get (ubsan_halts.Z.DeflateState.ds_window s1') (ubsan_halts.Z.DeflateState.ds_strstart s1') =
    RtDeflate14.ls_window l0 (RtDeflate14.ls_strstart l0))
    by (rewrite Ess; subst l0; rt_ls; apply Hrw; lia).
  rewrite Ew.
  destruct ((ep_lit _ EP) s1' (RtDeflate14.setD_ls l0 p0) po pi (RtDeflate14.ls_window l0 (RtDeflate14.ls_strstart l0))
    Hd0 He0
      ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ Hd0 ((m_cfg_facts_g gw gm) p0 Hm)); lia))
    as (T1 & T2 & T3 & T4).
  cbn [RtDeflate14.d_cfg RtDeflate14.d_ts RtDeflate14.setD_ls] in T1, T2, T3, T4 |- *.
  destruct (ubsan_halts.Z.Trees.tr_tally_lit s1' (RtDeflate14.ls_window l0 (RtDeflate14.ls_strstart l0))) as [st bf]
    eqn:ET.
  destruct (PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window l0 (RtDeflate14.ls_strstart l0)) (Chunk.dg_sym_end
    (RtDeflate14.d_cfg p0)) (RtDeflate14.d_ts p0))
    as [bf' ts'] eqn:ER.
  cbn [fst snd] in T1, T2, T3, T4 |- *. subst bf'.
  rewrite rt_ts_ls in T1. set (P1 := RtDeflate14.setD_ts ts' p0) in *.
  pose proof T1 as T1'. apply m_dst_split in T1' as [Hlz Hnl].
  pose proof (lzr_la _ _ Hlz) as Ela'. pose proof (lzr_ss _ _ Hlz) as Ess'.
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Ela', Ess'.
  assert (C1 : lz_rel (ubsan_halts.Z.DeflateState.set_lookahead st (ubsan_halts.Z.DeflateState.ds_lookahead st - 1))
                      (RtDeflate14.setD_ls (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l0 - 1) l0) P1))
    by (apply lz_set_lookahead; [exact Hlz | rewrite Ela'; reflexivity]).
  assert (C2 : lz_rel (ubsan_halts.Z.DeflateState.set_strstart (ubsan_halts.Z.DeflateState.set_lookahead st
    (ubsan_halts.Z.DeflateState.ds_lookahead st - 1))
                         (ubsan_halts.Z.DeflateState.ds_strstart (ubsan_halts.Z.DeflateState.set_lookahead st
                           (ubsan_halts.Z.DeflateState.ds_lookahead st - 1)) + 1))
                      (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l0 + 1)
                                     (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l0 - 1) l0)) P1))
    by (apply lz_set_strstart; [exact C1 | rewrite ds_strstart__set_lookahead, Ess'; reflexivity]).
  split; [reflexivity|].
  set (sfin := ubsan_halts.Z.DeflateState.set_strstart (ubsan_halts.Z.DeflateState.set_lookahead st
    (ubsan_halts.Z.DeflateState.ds_lookahead st - 1))
                 (ubsan_halts.Z.DeflateState.ds_strstart (ubsan_halts.Z.DeflateState.set_lookahead st
                   (ubsan_halts.Z.DeflateState.ds_lookahead st - 1)) + 1)) in *.
  assert (Hvf : nonlz_view sfin = nonlz_view st) by reflexivity.
  split.
  - change (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l0 + 1) (RtDeflate14.setL_lookahead
    (RtDeflate14.ls_lookahead l0 - 1) l0)) P1)
      with (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l0 + 1) (RtDeflate14.setL_lookahead
        (RtDeflate14.ls_lookahead l0 - 1) l0))
              (RtDeflate14.setD_ls l0 P1)).
    eapply m_lz_step; [exact T1 | exact Hvf | exact C2].
  - split; [exact (em_core_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) T3)|].
    intros E. exact (em_inv_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) (T4 E)).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_huff_emit : forall s1 p0 po pi,
  dst_rel s1 p0 po pi -> em_inv s1 -> mt_inv p0 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  snd (s5_huff_emit s1) = fst (rt_huff_emit p0)
  /\ dst_rel (fst (s5_huff_emit s1)) (snd (rt_huff_emit p0)) po pi
  /\ em_core (fst (s5_huff_emit s1))
  /\ (snd (s5_huff_emit s1) = false -> em_inv (fst (s5_huff_emit s1))).
Proof.
  intros s1 p0 po pi Hd He Hm Hla.
  destruct (m_huff_emit_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s1 p0 po pi Hd (em_inv_w_of s1 He) (mt_inv_to_g p0 Hm)
              Hla) as (A & B & C & D).
  (* lit_bufsize: the output's geometry is p0's (rt_huff_emit keeps d_cfg), 16384 at 15 / 8 *)
  assert (LB : 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize (fst (s5_huff_emit s1))).
  { pose proof (proj1 B) as Gr. unfold geom_rel in Gr. cbv zeta in Gr.
    destruct Gr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Lb & _). rewrite Lb.
    assert (Cf : RtDeflate14.d_cfg (snd (rt_huff_emit p0)) = RtDeflate14.d_cfg p0)
      by (unfold rt_huff_emit; cbv zeta; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
          reflexivity).
    rewrite Cf, (cf_lit_bufsize _ (m_cfg_facts p0 Hm)). lia. }
  split; [exact A|]. split; [exact B|]. split; [exact (em_core_of_w _ LB C)|].
  intros N. exact (em_inv_of_w _ LB (D N)).
Qed.

(** RT's literal, field by field. *)
(** RT's literal, field by field. *)
Lemma rt_huff_emit_facts_g : forall gw gm p0,
  mt_inv_g gw gm p0 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) -> emit_facts p0 (snd (rt_huff_emit p0)).
Proof.
  intros gw gm p0 Hm Hla1.
  unfold rt_huff_emit. cbv zeta. cbn [snd].
  constructor; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls
    RtDeflate14.setD_ts]; rt_ls;
    try reflexivity; try lia.
  all: constructor; reflexivity.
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

Lemma rt_huff_emit_facts : forall p0,
  mt_inv p0 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) -> emit_facts p0 (snd (rt_huff_emit p0)).
Proof.
  intros. first [ eapply (rt_huff_emit_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_huff_emit_facts_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Group R's invariants across a trip                                    *)
(* ------------------------------------------------------------------------- *)

(** A trip that leaves [head], [prev], [insert] and the window size alone, moves [strstart] up and keeps
    [strstart + lookahead], keeps the chain invariant: every chain entry below the old [strstart] is below the new. *)
Lemma ms_inv_adv : forall p t',
  RiskIface.ms_inv p -> RtDeflate14.d_cfg t' = RtDeflate14.d_cfg p ->
  RtDeflate14.ls_head (RtDeflate14.d_ls t') = RtDeflate14.ls_head (RtDeflate14.d_ls p) -> RtDeflate14.ls_prev
    (RtDeflate14.d_ls t') = RtDeflate14.ls_prev (RtDeflate14.d_ls p) ->
  RtDeflate14.ls_insert (RtDeflate14.d_ls t') = RtDeflate14.ls_insert (RtDeflate14.d_ls p) ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t') = RtDeflate14.ls_windowsize (RtDeflate14.d_ls p) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t') ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t') + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t')
    = RtDeflate14.ls_strstart (RtDeflate14.d_ls p) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p) ->
  0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t') ->
  RiskIface.ms_inv t'.
Proof.
  intros p t' Hp Ec Eh Epv Ei Ews Hss Hsum Hla.
  destruct Hp as [C1 C2 C3 C4 C5 C6 C7 C8 C9 C10].
  unfold MsDefs.ms_chain_ok, MsDefs.ms_prev_cl in C1. destruct C1 as [Ch Cp].
  constructor; rewrite ?Ec, ?Ews; try assumption; try lia.
  unfold MsDefs.ms_chain_ok, MsDefs.ms_prev_cl. rewrite ?Ec, Eh, Epv. split.
  - intros i Hi. destruct (Ch i Hi) as [A [B|B]]; split; [exact A | left; exact B | exact A | right; lia].
  - (* J2-G2 batch: the reachable-slot clause, monotone in strstart *)
    destruct Cp as [WS [Ph Pq]]. exists WS. split; [exact Ph|].
    intros q Hq. destruct (Pq q Hq) as (A & B & C). split; [exact A|]. split; [exact B|].
    destruct C as [C|[C D]]; [left; exact C | right; split; [lia | exact D]].
Qed.

(** ... and so does a flush, which moves only [block_start] (and the output side). *)
Lemma ms_inv_fb : forall last t, RiskIface.ms_inv t -> RiskIface.ms_inv (snd (RtDeflate14.flush_block last t)).
Proof.
  intros last t Hm. destruct (rt_fb_frame last t) as [FR FL].
  apply (ms_inv_adv t _ Hm (rf_cfg _ _ FR)); rewrite FL; rt_ls; try reflexivity; try lia.
  exact (RiskIface.mi_look _ Hm).
Qed.

(** The trip's end state, with or without its flush, keeps [mt_inv]. *)
(** The trip's end state, with or without its flush, keeps [mt_inv_g gw gm]. *)
Lemma mt_inv_huff_end_g : forall gw gm p0 t',
  mt_inv_g gw gm p0 -> emit_facts p0 t' ->
  RtDeflate14.ls_head (RtDeflate14.d_ls t') = RtDeflate14.ls_head (RtDeflate14.d_ls p0) -> RtDeflate14.ls_prev
    (RtDeflate14.d_ls t') = RtDeflate14.ls_prev (RtDeflate14.d_ls p0) ->
  RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') = 0 ->
  (* B4: the symbol count's bound at t' (sym_rel + geom_rel at the caller) *)
  0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') <= 3 * 2 ^ 15 ->
  mt_inv_g gw gm t'.
Proof.
  intros gw gm p0 t' Hm Ef Eh Epv Eml0 Sb.
  pose proof Ef as [EF Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Eins Ews Esym Eadv2].
  pose proof ((mtg_ma _ _) p0 Hm) as Hma0. pose proof ((mtg_ml _ _) p0 Hm) as Hml0.
  assert (Hms : RiskIface.ms_inv t')
    by (apply (ms_inv_adv p0 t' ((mtg_ms _ _) p0 Hm) (rf_cfg _ _ EF) Eh Epv Eins Ews); lia).
  apply ((mt_inv_trip_g gw gm) p0 t' Hm Hms).
  - intros Hq. rewrite (rf_cfg _ _ EF) in Hq. pose proof ((mtg_fast _ _) p0 Hm Hq) as [_ HF2].
    unfold MsDefs.ms_fast_inv. rewrite Eml0, Epl. change Chunk.MIN_MATCH with 3 in *. lia.
  - intros _. unfold MsDefs.ms_slow_inv. rewrite Eml0. change Chunk.MIN_MATCH with 3. split; [left; lia | lia].
  - exact EF.
  - exact Ew.
  - exact Ehw.
  - rewrite Ema. destruct Hma0 as [M|[M1 M2]]; [left; exact M | right; split; [exact M1 | lia]].
  - lia.
  - rewrite Epl. exact (proj2 Hml0).
  - exact Esum.
  - lia.
  - left; exact Ebs.
  - intros Hq. exfalso. rewrite Eml0 in Hq. change Chunk.MIN_MATCH with 3 in Hq. lia.
  - intros Hq. change Chunk.MIN_MATCH with 3 in Hq. lia.
  - (* B4: one literal tallied, one byte *)
    apply ((blk_ok_trip gw gm) p0 t' Hm Ews Sb Ebs). rewrite Esym, Ema. lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_huff_end : forall p0 t',
  mt_inv p0 -> emit_facts p0 t' ->
  RtDeflate14.ls_head (RtDeflate14.d_ls t') = RtDeflate14.ls_head (RtDeflate14.d_ls p0) -> RtDeflate14.ls_prev
    (RtDeflate14.d_ls t') = RtDeflate14.ls_prev (RtDeflate14.d_ls p0) ->
  RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') = 0 ->
  0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') <= 3 * 2 ^ 15 ->
  mt_inv t'.
Proof.
  intros p0 t' Hp Ef Hh Hpv Hml Sb.
  exact (mt_inv_of_g_frame p0 t' Hp (ef_frame _ _ Ef)
           (mt_inv_huff_end_g 15 8 p0 t' (mt_inv_to_g p0 Hp) Ef Hh Hpv Hml Sb)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  One trip                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_step_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  (fstep_rel_g gw gm) t po pi (msr t) (ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush) (RtDeflate14.dh_step flush
    t).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  destruct ((m_huff_early_g gw gm) s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E5 & E6).
  cbv zeta in E1, E2, E3, E5, E6.
  rewrite m_s5_huff_body_shape. unfold RtDeflate14.dh_step. change Base.Z_NO_FLUSH with 0.
  set (p0 := RtDeflate14.dh_fill t) in *.
  destruct (s5_huff_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [destruct E6 | |].
    + (* LBreak *)
      destruct E6 as [C1 C2]. rewrite C1, C2. cbn [fstep_rel_g].
      split; [exact E1|]. split; [exact E2 | exact E3].
    + (* LRet need_more *)
      destruct E6 as (Eb & C1 & C2). subst b. rewrite C1, C2. cbn [fstep_rel_g].
      split; [reflexivity|]. split; [exact E1|]. split; [exact E2|]. intros _. exact E3.
  - destruct E6 as (C1 & Hla1). rewrite C1. cbv iota. rewrite m_rt_dh_body_shape.
    destruct ((m_huff_emit_g gw gm EP) s' p0 po pi E1 E3 E2 Hla1) as (X1 & X2 & X3 & X4).
    pose proof ((rt_huff_emit_facts_g gw gm) p0 E2 Hla1) as Ef.
    pose proof ((fb_lz_of_emit_g gw gm) p0 _ E2 Ef) as Hfb.
    assert (Ehd : RtDeflate14.ls_head (RtDeflate14.d_ls (snd (rt_huff_emit p0))) = RtDeflate14.ls_head (RtDeflate14.d_ls
      p0)) by reflexivity.
    assert (Epv : RtDeflate14.ls_prev (RtDeflate14.d_ls (snd (rt_huff_emit p0))) = RtDeflate14.ls_prev (RtDeflate14.d_ls
      p0)) by reflexivity.
    assert (Eml0 : RtDeflate14.ls_matchlen (RtDeflate14.d_ls (snd (rt_huff_emit p0))) = 0) by reflexivity.
    destruct (s5_huff_emit s') as [s3 bf] eqn:ES.
    destruct (rt_huff_emit p0) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb, Ehd, Epv, Eml0 |- *. subst bf'.
    pose proof ((mt_inv_huff_end_g gw gm) p0 t3 E2 Ef Ehd Epv Eml0
                  ((symnext_of_rel_fr gw gm p0 _ _ po pi) E2 (ef_frame _ _ Ef) X2)) as Hmt3.
    pose proof Ef as [EF Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Eins Ews].
    unfold rt_flush_step, s5_flush_step.
    destruct bf.
    + (* a flush *)
      destruct ((ep_fb _ EP) s3 t3 po pi 0 X2 X3
                ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ X2 ((m_cfg_facts_g gw gm) t3 Hmt3)); lia) Hfb ltac:(lia))
        as (Y1 & Y2 & Y3).
      destruct (rt_fb_frame 0 t3) as [FF FL].
      pose proof (s5_flush_none_avail s3) as Hnav.
      pose proof ((mt_inv_flush_block_g gw gm) 0 t3 Hmt3) as Hmt4.
      destruct (ubsan_halts.Z.DeflateBlk.flush_block s3 0) as [s4 r5] eqn:EF5.
      destruct (RtDeflate14.flush_block 0 t3) as [r4 t4] eqn:EF4.
      cbn [fst snd] in Y1, Y2, Y3, FF, FL, Hnav, Hmt4.
      destruct r5 as [bs|]; cbn [option_map] in Y2; subst r4; cbn [fstep_rel_g].
      * split; [reflexivity|]. split; [exact Y1|]. split; [exact Hmt4 | exact Y3].
      * split; [exact Y1|]. split; [exact Hmt4|]. split; [exact (Y3 (Hnav eq_refl))|].
        split; [|rewrite (rf_cfg _ _ FF), (rf_cfg _ _ EF); subst p0; apply dh_fill_cfg].
        unfold msr. rewrite (rf_in _ _ FF), FL. rt_ls. rewrite (rf_in _ _ EF). lia.
    + (* no flush *)
      cbn [fstep_rel_g].
      split; [exact X2|]. split; [exact Hmt3|]. split; [exact (X4 eq_refl)|].
      split; [|rewrite (rf_cfg _ _ EF); subst p0; apply dh_fill_cfg].
      unfold msr. rewrite (rf_in _ _ EF). lia.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_huff_step : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  fstep_rel t po pi (msr t) (ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush) (RtDeflate14.dh_step flush t).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_huff_step_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He)) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RtDeflate14.d_cfg u = RtDeflate14.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg u) = RtDeflate14.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_dh_step flush t) as Cf.
  revert G Cf. destruct (ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.dh_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g fstep_rel RtParamsFacts.rp_st];
    intros G Cf; try exact G.
  - destruct G as (A & B & C & D & E). split; [exact A|]. split; [exact (MT t' Cf B)|].
    split; [exact (EM s' t' po pi A B C)|]. split; [exact D | exact E].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  The loop, the tail, the whole call                                    *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_loop_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  (floop_rel_g gw gm) po pi (ubsan_halts.Z.DeflateBlk.deflate_huff_loop n s flush) (RtDeflate14.dh_loop m flush t).
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_huff_step_g gw gm EP) s t po pi flush Hd Hm He) as Hs.
  cbn [ubsan_halts.Z.DeflateBlk.deflate_huff_loop RtDeflate14.dh_loop].
  destruct (ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.dh_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply IH; try assumption; lia.
  - exact Hs.
  - exact Hs.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_huff_loop : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  floop_rel po pi (ubsan_halts.Z.DeflateBlk.deflate_huff_loop n s flush) (RtDeflate14.dh_loop m flush t).
Proof.
  intros n m s t po pi flush Hd Hm He Hn Hmm.
  pose proof (m_huff_loop_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hn Hmm) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RtDeflate14.d_cfg u = RtDeflate14.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg u) = RtDeflate14.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_dh_loop m flush t) as Cf.
  revert G Cf. destruct (ubsan_halts.Z.DeflateBlk.deflate_huff_loop n s flush) as [s' [bs|]];
    destruct (RtDeflate14.dh_loop m flush t) as [[bs'|] t']; cbn [floop_rel_g floop_rel snd]; intros G Cf; try exact G.
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
Qed.

Lemma rt_tail_huff_shape : forall flush t,
  RtDeflate14.ds_tail flush false false t = rt_tail_core flush (RtDeflate14.setD_ls (RtDeflate14.setL_insert 0
    (RtDeflate14.d_ls t)) t).
Proof. intros flush t. reflexivity. Qed.

Theorem m_huff_tail_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  let s2 := ubsan_halts.Z.DeflateState.set_insert s 0 in
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) = fst (RtDeflate14.ds_tail flush false false t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) (snd (RtDeflate14.ds_tail flush false false t)) po
    pi
  /\ mt_inv_g gw gm (snd (RtDeflate14.ds_tail flush false false t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He s2. subst s2. rewrite rt_tail_huff_shape.
  pose proof (RiskIface.mi_str _ ((mtg_ms _ _) t Hm)) as Hst.
  destruct ((m_tail_insert_g gw gm) s t po pi 0 0 Hd Hm He eq_refl ltac:(lia)) as (J1 & J2 & J3).
  exact ((m_tail_core_g gw gm EP) _ _ po pi flush J1 J2 (em_inv_w_core _ J3)).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_huff_tail : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let s2 := ubsan_halts.Z.DeflateState.set_insert s 0 in
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) = fst (RtDeflate14.ds_tail flush false false t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) (snd (RtDeflate14.ds_tail flush false false t)) po
    pi
  /\ mt_inv (snd (RtDeflate14.ds_tail flush false false t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_huff_tail_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He)) as G.
  cbv zeta in G |- *.
  destruct G as (A & B & C & D).
  set (t' := snd (RtDeflate14.ds_tail flush false false t)) in *.
  (* mt_inv back: ds_tail keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_ds_tail, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

Theorem m_deflate_huff_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)) = fst (RtDeflate14.deflate_huff flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)) (snd (RtDeflate14.deflate_huff flush t)) pre_out
    pre_in
  /\ mt_inv_g gw gm (snd (RtDeflate14.deflate_huff flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_huff s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (ubsan_halts.Z.DeflateBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold ubsan_halts.Z.DeflateBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RtDeflate14.ds_fuel t)) by (unfold RtDeflate14.ds_fuel, msr; lia).
  pose proof ((m_huff_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hn Hf) as HL.
  unfold ubsan_halts.Z.DeflateBlk.deflate_huff, RtDeflate14.deflate_huff.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_huff_loop (ubsan_halts.Z.DeflateBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RtDeflate14.dh_loop (RtDeflate14.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try
      contradiction.
  - exact HL.
  - destruct HL as (H1 & H2 & H3). exact ((m_huff_tail_g gw gm EP) s1 t1 po pi flush H1 H2 H3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_huff : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)) = fst (RtDeflate14.deflate_huff flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)) (snd (RtDeflate14.deflate_huff flush t)) pre_out
    pre_in
  /\ mt_inv (snd (RtDeflate14.deflate_huff flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_huff s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He.
  destruct (m_deflate_huff_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He)) as (A & B & C & D).
  set (t' := snd (RtDeflate14.deflate_huff flush t)) in *.
  (* mt_inv back: deflate_huff keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_huff, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

