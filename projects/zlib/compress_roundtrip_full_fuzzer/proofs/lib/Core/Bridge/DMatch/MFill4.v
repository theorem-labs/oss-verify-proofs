(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFill4 — group M: pair D17b, [fill_window] whole.

    - [m_fw_loop]: the loops in lockstep.  S5 runs at most 263 trips, RT at
      most [avail_in + 2]; the induction carries both measures at once: a
      trip that does not stop grows the lookahead (the loop continues only
      below 262) and shrinks the unread input ([MFill3.m_fw_body]).
    - [m_highwater]: the [WIN_INIT] zero-fill.
    - [m_fill_window]: [DMatchIface.dm_fill_window].  The [ms_*] part of
      [mt_inv] afterwards is group R's [RiskIface.ms_fill]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MReadBuf Core.Bridge.DMatch.MFill1
  Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The loops                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma m_avail_zlen : forall s t po pi,
  dst_rel s t po pi -> ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) = Chunk.zlen
    (RtDeflate14.zs_in (RtDeflate14.d_strm t)).
Proof.
  intros s t po pi H. destruct H as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
  destruct Hst as (Hni & Hai & Hfit & Hby & Hin & _). rewrite <- Hin. symmetry. apply m_zlen_slice. lia.
Qed.

Theorem m_fw_loop_g : forall gw gm n m s t po pi,
  dst_rel s t po pi -> (fw_inv_g gw gm) t -> RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) < 262 ->
  262 - RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= Z.of_nat n ->
  Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) < Z.of_nat m ->
  let r := RtDeflate14.fw_loop m (RtDeflate14.d_cfg t) (RtDeflate14.d_wrap t) (RtDeflate14.d_ls t) (RtDeflate14.d_strm
    t) in
  let t' := RtDeflate14.setD_strm (snd r) (RtDeflate14.setD_ls (fst r) t) in
  dst_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_loop n s (2 ^
    gw)) t' po pi
  /\ (fw_inv_g gw gm) t'
  /\ RtDeflate14.ls_strstart (fst r) + 262 <= (2 * 2 ^ gw)
  /\ RtDeflate14.ls_matchlen (fst r) = RtDeflate14.ls_matchlen (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_prevlen (fst r) = RtDeflate14.ls_prevlen (RtDeflate14.d_ls t)
  /\ DEmitDefs.em_view
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_loop n s (2 ^ gw)) =
    DEmitDefs.em_view s.
Proof.
  induction n as [|n IH]; intros m s t po pi Hd Hf Hla Hn Hm r t'; [lia|].
  destruct m as [|m]; [unfold Chunk.zlen in Hm; lia|].
  subst r t'. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_loop
    RtDeflate14.fw_loop].
  destruct ((m_fw_body_g gw gm) s t po pi Hd Hf Hla) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
  cbv zeta in B1, B2, B3, B4, B5, B6, B7, B8.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_body s (2 ^
    gw)) as [s1 brk] eqn:EB.
  destruct (RtDeflate14.fw_step (RtDeflate14.d_cfg t) (RtDeflate14.d_wrap t) (RtDeflate14.d_ls t) (RtDeflate14.d_strm
    t)) as [[brk' l1] st1] eqn:ER.
  cbn [fst snd] in B1, B2, B3, B4, B5, B6, B7, B8. subst brk'.
  set (t1 := RtDeflate14.setD_strm st1 (RtDeflate14.setD_ls l1 t)) in *.
  destruct brk.
  - cbn [fst snd]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
    split; [exact B5|]. split; [exact B6|exact B8].
  - destruct (B7 eq_refl) as [G1 G2]. clear B7.
    pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) B2))) as Ela.
    pose proof (m_avail_zlen _ _ _ _ B2) as Eav.
    subst t1. cbn [RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls RtDeflate14.setD_strm] in Ela, Eav, G1, G2,
      B4, B5, B6.
    rewrite Ela, Eav.
    change ubsan_halts.Z.DeflateState.MIN_LOOKAHEAD with 262. change Chunk.MIN_LOOKAHEAD with 262.
    destruct (Z.ltb_spec (RtDeflate14.ls_lookahead l1) 262) as [Lt|Ge]; cbn [andb].
    + destruct (Z.eqb_spec (Chunk.zlen (RtDeflate14.zs_in st1)) 0) as [Z0|Z0]; cbn [negb].
      * cbn [fst snd]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
        split; [exact B5|]. split; [exact B6|exact B8].
      * set (t1 := RtDeflate14.setD_strm st1 (RtDeflate14.setD_ls l1 t)) in *.
        assert (I1 : RtDeflate14.ls_lookahead (RtDeflate14.d_ls t1) < 262) by exact Lt.
        assert (I2 : 262 - RtDeflate14.ls_lookahead (RtDeflate14.d_ls t1) <= Z.of_nat n) by (subst t1; cbn; lia).
        assert (I3 : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1)) < Z.of_nat m) by (subst t1; cbn; lia).
        destruct (IH m s1 t1 po pi B2 B3 I1 I2 I3) as (C1 & C2 & C3 & C4 & C5 & C6).
        cbv zeta in C1, C2, C3, C4, C5, C6. subst t1.
        cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls
          RtDeflate14.setD_strm] in C1, C2, C3, C4, C5, C6.
        replace (RtDeflate14.setD_strm (snd (RtDeflate14.fw_loop m (RtDeflate14.d_cfg t) (RtDeflate14.d_wrap t) l1 st1))
                   (RtDeflate14.setD_ls (fst (RtDeflate14.fw_loop m (RtDeflate14.d_cfg t) (RtDeflate14.d_wrap t) l1
                     st1))
                      (RtDeflate14.setD_strm st1 (RtDeflate14.setD_ls l1 t))))
          with (RtDeflate14.setD_strm (snd (RtDeflate14.fw_loop m (RtDeflate14.d_cfg t) (RtDeflate14.d_wrap t) l1 st1))
                   (RtDeflate14.setD_ls (fst (RtDeflate14.fw_loop m (RtDeflate14.d_cfg t) (RtDeflate14.d_wrap t) l1
                     st1)) t))
          in C1, C2 by (destruct t; reflexivity).
        split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
        split; [rewrite C4; exact B5|]. split; [rewrite C5; exact B6|]. rewrite C6. exact B8.
    + cbn [fst snd]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
      split; [exact B5|]. split; [exact B6|exact B8].
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption) ].

Theorem m_fw_loop : forall n m s t po pi,
  dst_rel s t po pi -> fw_inv t -> RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) < 262 ->
  262 - RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= Z.of_nat n ->
  Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) < Z.of_nat m ->
  let r := RtDeflate14.fw_loop m (RtDeflate14.d_cfg t) (RtDeflate14.d_wrap t) (RtDeflate14.d_ls t) (RtDeflate14.d_strm
    t) in
  let t' := RtDeflate14.setD_strm (snd r) (RtDeflate14.setD_ls (fst r) t) in
  dst_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_loop n s 32768)
    t' po pi
  /\ fw_inv t'
  /\ RtDeflate14.ls_strstart (fst r) + 262 <= 65536
  /\ RtDeflate14.ls_matchlen (fst r) = RtDeflate14.ls_matchlen (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_prevlen (fst r) = RtDeflate14.ls_prevlen (RtDeflate14.d_ls t)
  /\ DEmitDefs.em_view
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_loop n s 32768) =
    DEmitDefs.em_view s.
Proof.
  intros n m s t po pi Hd Hf Hla Hn Hm r t'.
  destruct (m_fw_loop_g 15 8 n m s t po pi Hd (fw_inv_to_g t Hf) Hla Hn Hm) as (A1 & A2 & A3 & A4 & A5 & A6).
  split; [exact A1|]. split; [apply fw_inv_of_g; [exact A2 | exact (fi_cfg _ Hf) | exact (fi_wrap _ Hf)]|].
  split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. exact A6.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The WIN_INIT zero-fill                                                *)
(* ------------------------------------------------------------------------- *)

(** What [fw_highwater] changes on RT's side: the window (zeroes only) and
    [high_water] (up to the window end); nothing else. *)
(** What [fw_highwater] changes on RT's side: the window (zeroes only) and
    [high_water] (up to the window end); nothing else. *)
Lemma rt_hw_fields_g : forall gw l,
  RtDeflate14.ls_windowsize l = (2 * 2 ^ gw) -> 0 <= RtDeflate14.ls_strstart l -> 0 <= RtDeflate14.ls_lookahead l ->
  RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead l <= (2 * 2 ^ gw) -> 0 <= RtDeflate14.ls_highwater l <= (2 * 2 ^
    gw) ->
  let l' := RtDeflate14.fw_highwater l in
  RtDeflate14.ls_strstart l' = RtDeflate14.ls_strstart l /\ RtDeflate14.ls_lookahead l' = RtDeflate14.ls_lookahead l
  /\ RtDeflate14.ls_insert l' = RtDeflate14.ls_insert l /\ RtDeflate14.ls_matchlen l' = RtDeflate14.ls_matchlen l
  /\ RtDeflate14.ls_prevlen l' = RtDeflate14.ls_prevlen l /\ RtDeflate14.ls_matchavail l' = RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_blockstart l' = RtDeflate14.ls_blockstart l /\ RtDeflate14.ls_matchstart l' =
    RtDeflate14.ls_matchstart l
  /\ RtDeflate14.ls_windowsize l' = RtDeflate14.ls_windowsize l
  /\ 0 <= RtDeflate14.ls_highwater l' <= (2 * 2 ^ gw)
  /\ (forall i, RtDeflate14.ls_window l' i = 0 \/ RtDeflate14.ls_window l' i = RtDeflate14.ls_window l i).
Proof.
  intros gw l Hws Hss Hla Hroom Hhw l'. subst l'. unfold RtDeflate14.fw_highwater, RtDeflate14.WIN_INIT,
    Chunk.MAX_MATCH.
  rewrite Hws. cbv zeta.
  repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end;
    rt_ls; repeat split; try lia;
    intros i; unfold RtDeflate14.win_zero; try (destruct (_ && _)); first [left; reflexivity | right; reflexivity].
Qed.
Lemma rt_hw_fields : forall l,
  RtDeflate14.ls_windowsize l = 65536 -> 0 <= RtDeflate14.ls_strstart l -> 0 <= RtDeflate14.ls_lookahead l ->
  RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead l <= 65536 -> 0 <= RtDeflate14.ls_highwater l <= 65536 ->
  let l' := RtDeflate14.fw_highwater l in
  RtDeflate14.ls_strstart l' = RtDeflate14.ls_strstart l /\ RtDeflate14.ls_lookahead l' = RtDeflate14.ls_lookahead l
  /\ RtDeflate14.ls_insert l' = RtDeflate14.ls_insert l /\ RtDeflate14.ls_matchlen l' = RtDeflate14.ls_matchlen l
  /\ RtDeflate14.ls_prevlen l' = RtDeflate14.ls_prevlen l /\ RtDeflate14.ls_matchavail l' = RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_blockstart l' = RtDeflate14.ls_blockstart l /\ RtDeflate14.ls_matchstart l' =
    RtDeflate14.ls_matchstart l
  /\ RtDeflate14.ls_windowsize l' = RtDeflate14.ls_windowsize l
  /\ 0 <= RtDeflate14.ls_highwater l' <= 65536
  /\ (forall i, RtDeflate14.ls_window l' i = 0 \/ RtDeflate14.ls_window l' i = RtDeflate14.ls_window l i).
Proof.
  intros. first [ eapply (rt_hw_fields_g 15); via_g_close
    | apply s5_geom_of_g; eapply (rt_hw_fields_g 15); via_g_close ].
Qed.

Lemma m_fill_rel_g : forall gw (a : arr) (z : Base.zarr) ofs cnt,
  arr_rel a z 0 (2 * 2 ^ gw) -> arr_len a = (2 * 2 ^ gw) -> 0 <= cnt < 2 ^ 32 ->
  arr_rel (arr_fill a ofs (wrap32 cnt) 0) (RtDeflate14.win_zero ofs cnt z) 0 (2 * 2 ^ gw).
Proof.
  intros gw a z ofs cnt Hr Hl Hc j Hj. rewrite arr_get_fill, wrap32_id by exact Hc.
  unfold arr_inb, RtDeflate14.win_zero. rewrite Hl.
  destruct (Z.leb_spec ofs j); destruct (Z.ltb_spec j (ofs + Z.max 0 cnt)); destruct (Z.ltb_spec j (ofs + cnt));
    destruct (Z.leb_spec 0 j); destruct (Z.ltb_spec j (2 * 2 ^ gw)); cbn [andb]; try lia; try reflexivity;
    apply Hr; lia.
Qed.
Lemma m_fill_rel : forall (a : arr) (z : Base.zarr) ofs cnt,
  arr_rel a z 0 65536 -> arr_len a = 65536 -> 0 <= cnt < 2 ^ 32 ->
  arr_rel (arr_fill a ofs (wrap32 cnt) 0) (RtDeflate14.win_zero ofs cnt z) 0 65536.
Proof.
  intros. first [ eapply (m_fill_rel_g 15); via_g_close
    | apply s5_geom_of_g; eapply (m_fill_rel_g 15); via_g_close ].
Qed.

Theorem m_highwater_g : forall gw s t l, 9 <= gw <= 15 ->
  lz_rel s (RtDeflate14.setD_ls l t) -> RtDeflate14.ls_windowsize l = (2 * 2 ^ gw) ->
  0 <= RtDeflate14.ls_strstart l -> 0 <= RtDeflate14.ls_lookahead l -> RtDeflate14.ls_strstart l +
    RtDeflate14.ls_lookahead l <= (2 * 2 ^ gw) ->
  0 <= RtDeflate14.ls_highwater l <= (2 * 2 ^ gw) ->
  lz_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_high s)
    (RtDeflate14.setD_ls (RtDeflate14.fw_highwater l) t)
  /\ nonlz_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_high s) =
    nonlz_view s.
Proof.
  intros gw s t l Hw9 Hl Hws Hss Hla Hroom Hhw. pose proof (pow_pos_w gw Hw9) as Pw.
  pose proof (lzr_hw _ _ Hl) as Ehw. pose proof (lzr_wsz _ _ Hl) as Ews. pose proof (lzr_ss _ _ Hl) as Ess.
  pose proof (lzr_la _ _ Hl) as Ela. pose proof (lzr_win _ _ Hl) as Hrw. pose proof (lzr_wlen _ _ Hl) as Hwl.
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Ehw, Ews, Ess, Ela, Hrw, Hwl. rewrite Hws in Ews, Hrw, Hwl.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_high,
    RtDeflate14.fw_highwater.
  change ubsan_halts.Z.DeflateState.WIN_INIT with 258. unfold RtDeflate14.WIN_INIT, Chunk.MAX_MATCH.
  rewrite Ehw, Ews, Ess, Ela, Hws. cbv zeta.
  destruct (Z.ltb_spec (RtDeflate14.ls_highwater l) (2 * 2 ^ gw));
    [| split; [rewrite <- rt_setD_ls_ls with (b := l); exact Hl | reflexivity]].
  destruct (Z.ltb_spec (RtDeflate14.ls_highwater l) (RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead l)).
  - set (curr := RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead l).
    set (init := if 258 <? (2 * 2 ^ gw) - curr then 258 else (2 * 2 ^ gw) - curr).
    assert (Hi : 0 <= init <= 258) by (subst init; destruct (Z.ltb_spec 258 ((2 * 2 ^ gw) - curr)); lia).
    split; [|reflexivity].
    apply lz_set_high_water; [|reflexivity].
    apply lz_set_window; [exact Hl | apply arr_len_fill |].
    rewrite Hws. apply (m_fill_rel_g gw); [exact Hrw | exact Hwl | mpow; lia].
  - destruct (Z.ltb_spec (RtDeflate14.ls_highwater l) (RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead l + 258)).
    + set (init := if (2 * 2 ^ gw) - RtDeflate14.ls_highwater l <? RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead
      l + 258 - RtDeflate14.ls_highwater l
                   then (2 * 2 ^ gw) - RtDeflate14.ls_highwater l
                   else RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead l + 258 - RtDeflate14.ls_highwater l).
      assert (Hi : 0 <= init <= (2 * 2 ^ gw))
        by (subst init; destruct (Z.ltb_spec ((2 * 2 ^ gw) - RtDeflate14.ls_highwater l)
              (RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead l + 258 - RtDeflate14.ls_highwater l)); lia).
      split; [|reflexivity].
      apply lz_set_high_water; [|rewrite ds_high_water__set_window, Ehw; reflexivity].
      apply lz_set_window; [exact Hl | apply arr_len_fill |].
      rewrite Hws. apply (m_fill_rel_g gw); [exact Hrw | exact Hwl | mpow; lia].
    + split; [exact Hl | reflexivity].
Qed.
Theorem m_highwater : forall s t l,
  lz_rel s (RtDeflate14.setD_ls l t) -> RtDeflate14.ls_windowsize l = 65536 ->
  0 <= RtDeflate14.ls_strstart l -> 0 <= RtDeflate14.ls_lookahead l -> RtDeflate14.ls_strstart l +
    RtDeflate14.ls_lookahead l <= 65536 ->
  0 <= RtDeflate14.ls_highwater l <= 65536 ->
  lz_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_high s)
    (RtDeflate14.setD_ls (RtDeflate14.fw_highwater l) t)
  /\ nonlz_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_high s) =
    nonlz_view s.
Proof.
  intros. first [ eapply (m_highwater_g 15); via_g_close
    | apply s5_geom_of_g; eapply (m_highwater_g 15); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  fill_window                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem m_fill_window_g : forall gw gm s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) < 262 ->
  dst_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window s)
    (RtDeflate14.fill_if true t) pre_out pre_in
  /\ mt_inv_g gw gm (RtDeflate14.fill_if true t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (RtDeflate14.fill_if true t)) + 262 <= (2 * 2 ^ gw)
  /\ DEmitDefs.em_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window s)
    = DEmitDefs.em_view s.
Proof.
  intros gw gm s t po pi Hd Hm Hla.
  pose proof ((m_fw_inv_of_mt_g gw gm) t Hm) as Hf.
  pose proof ((m_s5_geom_g gw gm) s t (proj1 Hd) Hm) as Hg.
  (* group R's half of mt_inv_g gw gm afterwards *)
  assert (Hfill : RtDeflate14.ds_fill t = RtDeflate14.fill_if true t)
    by (unfold RtDeflate14.ds_fill, RtDeflate14.ds_need; change Chunk.MIN_LOOKAHEAD with 262; rewrite (proj2 (Z.ltb_lt _
      _) Hla); reflexivity).
  pose proof (RiskIface.ms_fill t ((mtg_ms _ _) t Hm)) as (Ms1 & Ms2 & Ms3). rewrite Hfill in Ms1, Ms2, Ms3.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window. rewrite
    ((sgg_w_size _ _) _ Hg). cbv zeta.
  unfold RtDeflate14.fill_if, RtDeflate14.fill_window in *. cbv zeta in *. cbn [fst snd] in *.
  assert (Hz : 0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  pose proof ((fi_la_g gw gm) t Hf) as Hla0.
  destruct ((m_fw_loop_g gw gm) 263 (Z.to_nat (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) + 2) s t po pi Hd
    Hf Hla)
    as (L1 & L2 & L3 & L4 & L5 & L6); [lia | lia |].
  cbv zeta in L1, L2, L3, L4, L5, L6.
  set (r0 := RtDeflate14.fw_loop (Z.to_nat (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) + 2)
    (RtDeflate14.d_cfg t) (RtDeflate14.d_wrap t)
               (RtDeflate14.d_ls t) (RtDeflate14.d_strm t)) in *.
  set (sL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_loop 263 s (2
    ^ gw)) in *.
  rewrite rt_strm_ls in L1, L2 |- *.
  rewrite rt_strm_ls in Ms1, Ms2, Ms3.
  destruct L2 as [Fc Fw Frb Fws Fss Fla Froom Fins Fwin Fma Fbs Fhw Fslid Finl].
  cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls
    RtDeflate14.setD_strm] in Fc, Fw, Frb, Fws, Fss, Fla, Froom,
    Fins, Fwin, Fma, Fbs, Fhw, Fslid, Finl.
  pose proof L1 as L1'. apply m_dst_split in L1' as [Hl1 _].
  destruct ((m_highwater_g gw) sL (RtDeflate14.setD_strm (snd r0) t) (fst r0) (proj1 (mtg_geom _ _ _ Hm)) Hl1 Fws Fss
    Fla
              Froom Fhw) as [H1 H2].
  destruct ((rt_hw_fields_g gw) (fst r0) Fws Fss Fla Froom Fhw) as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
  split.
  { rewrite <- (rt_setD_ls_ls (RtDeflate14.fw_highwater (fst r0)) (fst r0)).
    eapply m_lz_step; [exact L1 | exact H2 | rewrite rt_setD_ls_ls; exact H1]. }
  split.
  { destruct Hm as [Hgeo Hlev Hcfg Hwr Hrb Hms Hfa Hsl Hwin Hma Hml Hbs Hhw Hslid Hinl].
    destruct Fslid as (slid & Z0 & Z1 & Z2 & Z3 & Z4).
    constructor; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_ls
      RtDeflate14.setD_strm];
      rewrite ?W1, ?W2, ?W3, ?W4, ?W5, ?W6, ?W7, ?W8, ?W9; try assumption.
    all: first
      [ intros Hq; first [apply Ms2 | apply Ms3]; first [apply Hfa | apply Hsl]; exact Hq
      | intros i Hi; destruct (W11 i) as [E|E]; rewrite E; [lia | apply Fwin; exact Hi]
      | rewrite L4, L5; exact Hml
      | exists slid; lia
      (* B4: the high-water fill moves neither strstart nor block_start *)
      | (split;
         [ refine (blk_ok_ls _ _ _ _ _ _ _ (proj1 Finl));
           cbn [RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls RtDeflate14.setD_strm];
           first [ reflexivity | eassumption | etransitivity; [eassumption | reflexivity] ]
         | first [ exact (proj2 Finl) | cbn [RtDeflate14.d_strm RtDeflate14.setD_ls RtDeflate14.setD_strm] in Finl |- *;
           exact (proj2 Finl) ] ]) ]. }
  split; [cbn [RtDeflate14.d_ls RtDeflate14.setD_ls]; rewrite W1; exact L3|].
  rewrite (m_em_of_nonlz sL
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window_high sL) H2). exact
    L6.
Qed.
Theorem m_fill_window : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) < 262 ->
  dst_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window s)
    (RtDeflate14.fill_if true t) pre_out pre_in
  /\ mt_inv (RtDeflate14.fill_if true t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (RtDeflate14.fill_if true t)) + 262 <= 65536
  /\ DEmitDefs.em_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.fill_window s)
    = DEmitDefs.em_view s.
Proof.
  intros s t po pi Hd Hm Hla.
  destruct (m_fill_window_g 15 8 s t po pi Hd (mt_inv_to_g t Hm) Hla) as (A1 & A2 & A3 & A4).
  split; [exact A1|]. split; [apply (proj2 (mt_inv_g_15_8 _)); split; [exact A2 | exact (mt_wrap _ Hm)]|].
  split; [exact A3 | exact A4].
Qed.
