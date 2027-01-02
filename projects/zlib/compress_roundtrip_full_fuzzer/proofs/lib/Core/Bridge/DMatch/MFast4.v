(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFast4 — group M: pair D14, the symbol a [deflate_fast] trip emits.

    [s5_fast_emit] / [rt_fast_emit]: after the insert and the search, a
    trip tallies a match (then inserts the strings it covers, or skips
    them and re-seeds the hash) or a literal; the flush that a full symbol
    buffer triggers is [s5_flush_step] / [rt_flush_step].  The shape lemmas
    cut each model's trip there.  [m_fast_emit] relates the two emits under
    group D's tally pairs ([DEmitIface]) and the match-start live range
    (group R's [ms_fast_emit]), and returns the RT facts the flush and the
    loop need. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2.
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
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  Both trips, cut after the search                                      *)
(* ------------------------------------------------------------------------- *)

Definition s5_fast_emit (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state * bool
  :=
  if Z.leb ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_match_length s) then
    let '(s, bflush) := ubsan_halts.Z.Trees.tr_tally_dist s (wrap32 (ubsan_halts.Z.DeflateState.ds_strstart s -
      ubsan_halts.Z.DeflateState.ds_match_start s))
                                          (ubsan_halts.Z.DeflateState.ds_match_length s -
                                            ubsan_halts.Z.DeflateState.MIN_MATCH) in
    let s := ubsan_halts.Z.DeflateState.set_lookahead s (ubsan_halts.Z.DeflateState.ds_lookahead s -
      ubsan_halts.Z.DeflateState.ds_match_length s) in
    let s :=
      if Z.leb (ubsan_halts.Z.DeflateState.ds_match_length s) (ubsan_halts.Z.DeflateState.ds_max_lazy_match s) && Z.leb
        ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_lookahead s)
      then
        let s := ubsan_halts.Z.DeflateState.set_match_length s (ubsan_halts.Z.DeflateState.ds_match_length s - 1) in
        let s := ubsan_halts.Z.DeflateBlk.deflate_fast_insert (Z.to_nat (ubsan_halts.Z.DeflateState.ds_match_length s))
          s in
        ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1)
      else
        let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s +
          ubsan_halts.Z.DeflateState.ds_match_length s) in
        let s := ubsan_halts.Z.DeflateState.set_match_length s 0 in
        let s := ubsan_halts.Z.DeflateState.set_ins_h s (arr_get (ubsan_halts.Z.DeflateState.ds_window s)
          (ubsan_halts.Z.DeflateState.ds_strstart s)) in
        ubsan_halts.Z.DeflateState.set_ins_h s (ubsan_halts.Z.DeflateLz.update_hash s
          (ubsan_halts.Z.DeflateState.ds_ins_h s) (arr_get (ubsan_halts.Z.DeflateState.ds_window s)
          (ubsan_halts.Z.DeflateState.ds_strstart s + 1)))
    in (s, bflush)
  else
    let '(s, bflush) := ubsan_halts.Z.Trees.tr_tally_lit s (arr_get (ubsan_halts.Z.DeflateState.ds_window s)
      (ubsan_halts.Z.DeflateState.ds_strstart s)) in
    let s := ubsan_halts.Z.DeflateState.set_lookahead s (ubsan_halts.Z.DeflateState.ds_lookahead s - 1) in
    let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
    (s, bflush).

Definition s5_flush_step (s : ubsan_halts.Z.DeflateState.deflate_state) (bflush : bool) :
  ubsan_halts.Z.DeflateState.deflate_state * ubsan_halts.Z.DeflateBlk.loop_out :=
  if bflush then
    let '(s, r) := ubsan_halts.Z.DeflateBlk.flush_block s 0 in
    match r with Some bs => (s, ubsan_halts.Z.DeflateBlk.LRet bs) | None => (s, ubsan_halts.Z.DeflateBlk.LCont) end
  else (s, ubsan_halts.Z.DeflateBlk.LCont).

Lemma m_s5_fast_body_shape : forall s flush,
  ubsan_halts.Z.DeflateBlk.deflate_fast_body s flush
  = match s5_early s flush with
    | (s', Some o) => (s', o)
    | (s', None) => let (s3, bf) := s5_fast_emit (s5_fast_l1 s') in s5_flush_step s3 bf
    end.
Proof.
  intros s flush. unfold ubsan_halts.Z.DeflateBlk.deflate_fast_body. fold (s5_early s flush).
  destruct (s5_early s flush) as [s' [o|]]; [reflexivity|].
  unfold s5_fast_l1.
  destruct (if Z.leb ubsan_halts.Z.DeflateState.MIN_MATCH (ubsan_halts.Z.DeflateState.ds_lookahead s') then
    ubsan_halts.Z.DeflateLz.insert_string s' (ubsan_halts.Z.DeflateState.ds_strstart s')
            else (s', ubsan_halts.Z.DeflateState.NIL)) as [s0 hh].
  reflexivity.
Qed.

Definition rt_fast_emit (p0 : RtDeflate14.DSt) : bool * RtDeflate14.DSt :=
  let g := RtDeflate14.d_cfg p0 in
  let l1 := RiskIface.df_l1 p0 in
  let s2 := RtDeflate14.setD_ls l1 p0 in
  if Z.leb Chunk.MIN_MATCH (RtDeflate14.ls_matchlen l1) then
    let tt := PngModel.Trees.tr_tally_dist (RtDeflate14.ls_strstart l1 - RtDeflate14.ls_matchstart l1)
                               (RtDeflate14.ls_matchlen l1 - Chunk.MIN_MATCH) (Chunk.dg_sym_end g) (RtDeflate14.d_ts s2)
                                 in
    let l2 := RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 - RtDeflate14.ls_matchlen l1) l1 in
    let l4 :=
      if (Z.leb (RtDeflate14.ls_matchlen l2) (Chunk.dg_max_lazy_match g)) && (Z.leb Chunk.MIN_MATCH
        (RtDeflate14.ls_lookahead l2)) then
        let l3 := RtDeflate14.setL_matchlen (RtDeflate14.ls_matchlen l2 - 1) l2 in
        let l3b := RtDeflate14.df_insert (Z.to_nat (RtDeflate14.ls_matchlen l3) + 1) g (RtDeflate14.ls_matchlen l3) l3
          in
        RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l3b + 1) (RtDeflate14.setL_matchlen 0 l3b)
      else
        let l3 := RtDeflate14.setL_matchlen 0 (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l2 +
          RtDeflate14.ls_matchlen l2) l2) in
        let h0 := RtDeflate14.ls_window l3 (RtDeflate14.ls_strstart l3) in
        RtDeflate14.setL_insh (RtDeflate14.update_hash g h0 (RtDeflate14.ls_window l3 (RtDeflate14.ls_strstart l3 + 1)))
          l3 in
    (fst tt, RtDeflate14.setD_ls l4 (RtDeflate14.setD_ts (snd tt) s2))
  else
    let tt := PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window l1 (RtDeflate14.ls_strstart l1)) (Chunk.dg_sym_end g)
      (RtDeflate14.d_ts s2) in
    (fst tt, RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l1 + 1)
                          (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 - 1) l1))
                        (RtDeflate14.setD_ts (snd tt) s2)).

Definition rt_flush_step (bflush : bool) (s3 : RtDeflate14.DSt) : RtDeflate14.DsStep :=
  if bflush then
    match RtDeflate14.flush_block 0 s3 with
    | (Some bs, s4) => RtDeflate14.DsRet bs s4
    | (None, s4) => RtDeflate14.DsCont s4
    end
  else RtDeflate14.DsCont s3.

Lemma m_rt_df_body_shape : forall flush p0,
  RtDeflate14.df_body flush p0 = rt_flush_step (fst (rt_fast_emit p0)) (snd (rt_fast_emit p0)).
Proof.
  intros flush p0. unfold RtDeflate14.df_body, rt_fast_emit, rt_flush_step, RiskIface.df_l1. cbv zeta.
  (* [fb14] RT's loop body calls RT's FLUSH_BLOCK at 0; the twin's at 0 is the same term once reduced *)
  assert (F : forall s,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 s
    = RtDeflate14.flush_block 0 s) by reflexivity.
  rewrite <- !F. clear F.
  match goal with |- context [if Z.leb Chunk.MIN_MATCH (RtDeflate14.ls_matchlen ?l1) then _ else _] =>
    destruct (Z.leb Chunk.MIN_MATCH (RtDeflate14.ls_matchlen l1)) end; cbv beta iota delta [fst snd]; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT's emit, field by field                                             *)
(* ------------------------------------------------------------------------- *)

Lemma rt_dfi_frame_g : forall gw gm m g n l, 0 <= gm ->
  Chunk.dg_hash_mask g = 2 ^ (gm + 7) - 1 -> Chunk.dg_w_mask g = (2 ^ gw - 1) ->
  1 <= n -> n < Z.of_nat m -> dfi_frame l (RtDeflate14.df_insert m g n l) n.
Proof.
  induction m as [|m IH]; intros g n l Hm0 Hhm Hwm Hn Hm; [lia|].
  cbn [RtDeflate14.df_insert]. cbv zeta.
  destruct ((rt_ins_facts_g gw gm) g (RtDeflate14.ls_strstart (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l + 1)
    l))
              (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l + 1) l) Hm0 Hhm Hwm)
    as (_ & _ & _ & _ & Kw & Kss & Kla & Kml & Kpl & Kms & Kpm & Kma & Kbs & Kins & Khw & Kws).
  rt_ls.
  cbn [RtDeflate14.setL_strstart RtDeflate14.ls_window RtDeflate14.ls_strstart RtDeflate14.ls_lookahead
    RtDeflate14.ls_matchlen RtDeflate14.ls_prevlen
       RtDeflate14.ls_matchstart RtDeflate14.ls_prevmatch RtDeflate14.ls_matchavail RtDeflate14.ls_blockstart
         RtDeflate14.ls_insert RtDeflate14.ls_highwater
       RtDeflate14.ls_windowsize] in Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
  set (l2 := snd (RtDeflate14.insert_string g (RtDeflate14.ls_strstart l + 1) (RtDeflate14.setL_strstart
    (RtDeflate14.ls_strstart l + 1) l))) in *.
  destruct (Z.eqb_spec (n - 1) 0) as [E|E].
  - unfold dfi_frame. rewrite Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
  - destruct (IH g (n - 1) l2 Hm0 Hhm Hwm ltac:(lia) ltac:(lia))
      as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
    unfold dfi_frame. rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12.
    rewrite Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rt_dfi_frame : forall m g n l,
  Chunk.dg_hash_mask g = 32767 -> Chunk.dg_w_mask g = 32767 ->
  1 <= n -> n < Z.of_nat m -> dfi_frame l (RtDeflate14.df_insert m g n l) n.
Proof.
  intros. first [ eapply (rt_dfi_frame_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_dfi_frame_g 15 8); via_g_close ].
Qed.

Record emit_facts (p0 t3 : RtDeflate14.DSt) : Prop := mkEmitFacts {
  ef_frame : rt_frame p0 t3;
  ef_win : RtDeflate14.ls_window (RtDeflate14.d_ls t3) = RtDeflate14.ls_window (RtDeflate14.d_ls p0);
  ef_hw : RtDeflate14.ls_highwater (RtDeflate14.d_ls t3) = RtDeflate14.ls_highwater (RtDeflate14.d_ls p0);
  ef_ma : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t3) = RtDeflate14.ls_matchavail (RtDeflate14.d_ls p0);
  ef_ml : 0 <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t3) < 3;
  ef_pl : RtDeflate14.ls_prevlen (RtDeflate14.d_ls t3) = RtDeflate14.ls_prevlen (RtDeflate14.d_ls p0);
  ef_sum : RtDeflate14.ls_strstart (RtDeflate14.d_ls t3) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t3)
           = RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0);
  ef_adv : RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t3);
  ef_la : 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t3);
  ef_bs : RtDeflate14.ls_blockstart (RtDeflate14.d_ls t3) = RtDeflate14.ls_blockstart (RtDeflate14.d_ls p0);
  ef_ms : RtDeflate14.ls_matchstart (RtDeflate14.d_ls t3) = RtDeflate14.ls_matchstart (RtDeflate14.d_ls p0)
          \/ 1 <= RtDeflate14.ls_matchstart (RtDeflate14.d_ls t3) < RtDeflate14.ls_strstart (RtDeflate14.d_ls p0);
  ef_ins : RtDeflate14.ls_insert (RtDeflate14.d_ls t3) = RtDeflate14.ls_insert (RtDeflate14.d_ls p0);
  ef_ws : RtDeflate14.ls_windowsize (RtDeflate14.d_ls t3) = RtDeflate14.ls_windowsize (RtDeflate14.d_ls p0);
  (* B4: the trip tallies one symbol and covers at most 258 bytes (a match, or one literal) *)
  ef_sym : PngModel.Trees.ts_symnext (RtDeflate14.d_ts t3) = PngModel.Trees.ts_symnext (RtDeflate14.d_ts p0) + 3;
  ef_adv2 : RtDeflate14.ls_strstart (RtDeflate14.d_ls t3) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 258
}.

Lemma rt_fast_emit_facts_g : forall gw gm p0,
  mt_inv_g gw gm p0 -> Chunk.dg_level (RtDeflate14.d_cfg p0) <= 3 ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= (2 * 2 ^ gw) -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls
    p0) ->
  emit_facts p0 (snd (rt_fast_emit p0)).
Proof.
  intros gw gm p0 Hm Hlev Hroom Hla1.
  pose proof ((m_cfg_facts_g gw gm) p0 Hm) as Hc.
  destruct ((mtg_fast _ _) p0 Hm Hlev) as [Hf1 Hf2]. change Chunk.MIN_MATCH with 3 in Hf1, Hf2.
  pose proof ((mtg_ml _ _) p0 Hm) as Hml.
  destruct ((rt_df_l1_facts_g gw gm) p0 Hm Hroom) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fpl & Fws & Fpm & Fml & Fms).
  unfold rt_fast_emit. cbv zeta. set (l1 := RiskIface.df_l1 p0) in *.
  change Chunk.MIN_MATCH with 3.
  destruct (Z.leb_spec 3 (RtDeflate14.ls_matchlen l1)) as [Mt|Lt]; cbn [snd].
  - assert (Hml1 : RtDeflate14.ls_matchlen l1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)) by (destruct Fml; lia).
    rt_ls.
    destruct (Z.leb (RtDeflate14.ls_matchlen l1) (Chunk.dg_max_lazy_match (RtDeflate14.d_cfg p0)) && (3 <=?
      RtDeflate14.ls_lookahead l1 - RtDeflate14.ls_matchlen l1)).
    + set (n := RtDeflate14.ls_matchlen l1 - 1).
      destruct ((rt_dfi_frame_g gw gm) (Z.to_nat n + 1) (RtDeflate14.d_cfg p0) n
                  (RtDeflate14.setL_matchlen n (RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l1 -
                    RtDeflate14.ls_matchlen l1) l1))
                  ltac:(destruct (cfg_geom _ _ _ Hc); lia)
                  ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc) ltac:(lia) ltac:(lia))
        as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
      rt_ls. constructor; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm
        RtDeflate14.setD_ls RtDeflate14.setD_ts]; rt_ls;
        rewrite ?B1, ?B2, ?B3, ?B4, ?B5, ?B6, ?B7, ?B8, ?B9, ?B10, ?B11, ?B12; rt_ls;
        rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
      all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
    + rt_ls. constructor; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm
      RtDeflate14.setD_ls RtDeflate14.setD_ts]; rt_ls;
        rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
      all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
  - rt_ls. constructor; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm
    RtDeflate14.setD_ls RtDeflate14.setD_ts]; rt_ls;
      rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fpl, ?Fws; try reflexivity; try lia.
    all: first [ constructor; reflexivity | exact Fms | destruct Fml; lia ].
Qed.
Lemma rt_fast_emit_facts : forall p0,
  mt_inv p0 -> Chunk.dg_level (RtDeflate14.d_cfg p0) <= 3 ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= 65536 -> 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) ->
  emit_facts p0 (snd (rt_fast_emit p0)).
Proof.
  intros. first [ eapply (rt_fast_emit_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_fast_emit_facts_g 15 8); via_g_close ].
Qed.
