(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFill2 — group M: pair D17b, one trip of [fill_window]'s loop.

    [m_s5_body_shape] / [m_rt_body_shape] cut each model's trip at the same
    seams: the slide ([s5_pre] / [rt_pre]), the no-input stop, the
    [read_buf] into the window, the lookahead bump and the re-seed.  The
    trip lemma [m_fw_body] relates the two trips under [dst_rel] and the
    RT-side loop invariant [fw_inv], and returns the progress facts the loop
    induction ([MFill3]) needs: a trip that does not stop reads at least one
    byte, so the lookahead grows and the unread input shrinks. *)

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
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MReadBuf Core.Bridge.DMatch.MFill1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The loop invariant (RT side)                                          *)
(* ------------------------------------------------------------------------- *)

(** What one trip needs and keeps, on RT's state.  [mt_inv] gives it
    ([m_fw_inv_of_mt]); with group R's [ms_fill] it gives [mt_inv] back. *)
(** What one trip needs and keeps, on RT's state.  [mt_inv_g w m] gives it
    ([m_fw_inv_of_mt_g]); with group R's [ms_fill] it gives [mt_inv_g w m] back. *)
Record fw_inv_g (w m : Z) (t : RtDeflate14.DSt) : Prop := mkFwInv_g  {
  fi_cfg_g   : cfg_facts_g w m (RtDeflate14.d_cfg t);
  fi_wrap_g  : 0 <= RtDeflate14.d_wrap t <= 2;   (* B1/B3: raw's wrap 0 admitted, as in [mt_inv_g] *)
  fi_rb_g    : rb_ok t;
  fi_ws_g    : RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = (2 * 2 ^ w);
  fi_ss_g    : 0 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  fi_la_g    : 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t);
  fi_room_g  : RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= (2 * 2 ^
    w);
  fi_ins_g   : 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  fi_win_g   : forall i, 0 <= i < (2 * 2 ^ w) -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256;
  fi_ma_g    : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0
             \/ (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 1 /\ 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
               t));
  fi_bs_g    : RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  fi_hw_g    : 0 <= RtDeflate14.ls_highwater (RtDeflate14.d_ls t) <= (2 * 2 ^ w);
  fi_slid_g  : exists slid, 0 <= slid
             /\ Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))
                = slid + RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
             /\ 0 <= slid + RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
             (* J2-G2 batch: guarded as mt_inv's (mtg_slid _ _) is *)
             /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) -> 0 <= slid +
               RtDeflate14.ls_matchstart (RtDeflate14.d_ls t))
             /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) ->
                 RtDeflate14.ls_matchstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t));
  (* B4: the open block's reach, as mt_inv_g's (mtg_blk _ _) (was the whole input below 2^32) *)
  fi_blk_g   : blk_ok t /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32;
  fi_pend_g  : Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) -> 1 <= RtDeflate14.ls_strstart
    (RtDeflate14.d_ls t)
}.

Record fw_inv (t : RtDeflate14.DSt) : Prop := mkFwInv {
  fi_cfg   : cfg_facts (RtDeflate14.d_cfg t);
  fi_wrap  : RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2;   (* J2-G2: was [= 1] *)
  fi_rb    : rb_ok t;
  fi_ws    : RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536;
  fi_ss    : 0 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  fi_la    : 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t);
  fi_room  : RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= 65536;
  fi_ins   : 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  fi_win   : forall i, 0 <= i < 65536 -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256;
  fi_ma    : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0
             \/ (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 1 /\ 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
               t));
  fi_bs    : RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  fi_hw    : 0 <= RtDeflate14.ls_highwater (RtDeflate14.d_ls t) <= 65536;
  fi_slid  : exists slid, 0 <= slid
             /\ Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))
                = slid + RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
             /\ 0 <= slid + RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
             (* J2-G2 batch: guarded as mt_inv's mt_slid is *)
             /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) -> 0 <= slid +
               RtDeflate14.ls_matchstart (RtDeflate14.d_ls t))
             /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) ->
                 RtDeflate14.ls_matchstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t));
  (* B4: as fw_inv_g's fi_blk_g (was the whole input below 2^32) *)
  fi_blk   : blk_ok t /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32;
  fi_pend  : Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) -> 1 <= RtDeflate14.ls_strstart
    (RtDeflate14.d_ls t)
}.

Lemma m_fw_inv_of_mt_g : forall w m t, mt_inv_g w m t -> (fw_inv_g w m) t.
Proof.
  intros w m t H. pose proof ((m_cfg_facts_g w m) t H) as Hc.
  destruct H as [Hgeo Hlev Hcfg Hwr Hrb Hms Hfa Hsl Hwin Hma Hml Hbs Hhw Hslid Hinl].
  destruct Hms as [Hch Hws Hmd Hwz Hstr Hlk Hrm Hins].
  rewrite ((cfg_w_size _ _) _ Hc) in Hwz.
  constructor; try assumption; lia.
Qed.
(** [fw_inv] is [fw_inv_g 15 8] with wrap 1 or 2. *)
Lemma fw_inv_to_g : forall t, fw_inv t -> fw_inv_g 15 8 t.
Proof.
  intros t H. destruct H. constructor; try assumption; try (apply cfg_facts_to_g; assumption); lia.
Qed.
Lemma fw_inv_of_g : forall t, fw_inv_g 15 8 t -> cfg_facts (RtDeflate14.d_cfg t) ->
  RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2 -> fw_inv t.
Proof. intros t H Hc Hw. destruct H. constructor; assumption. Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption) ].

Lemma m_fw_inv_of_mt : forall t, mt_inv t -> fw_inv t.
Proof.
  intros t H. apply fw_inv_of_g; [| exact (m_cfg_facts t H) | exact (mt_wrap _ H)].
  apply (m_fw_inv_of_mt_g 15 8). apply mt_inv_to_g. exact H.
Qed.

Lemma m_em_of_nonlz : forall s s',
  nonlz_view s' = nonlz_view s -> DEmitDefs.em_view s' = DEmitDefs.em_view s.
Proof.
  intros s s' Hv. destruct s, s'. unfold nonlz_view in Hv. cbn in Hv.
  injection Hv; intros; subst. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The trip, cut at the same seams in both models                        *)
(* ------------------------------------------------------------------------- *)

Definition s5_slide (s : ubsan_halts.Z.DeflateState.deflate_state) (wsize more : Z) :
  ubsan_halts.Z.DeflateState.deflate_state :=
  let s := ubsan_halts.Z.DeflateState.set_window s (arr_blit (ubsan_halts.Z.DeflateState.ds_window s) 0
    (ubsan_halts.Z.DeflateState.ds_window s) wsize (wrap32 (wsize - more))) in
  let s := ubsan_halts.Z.DeflateState.set_match_start s (wrap32 (ubsan_halts.Z.DeflateState.ds_match_start s - wsize))
    in
  let s := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s - wsize) in
  let s := ubsan_halts.Z.DeflateState.set_block_start s (ubsan_halts.Z.DeflateState.ds_block_start s - wsize) in
  let s := if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s) (ubsan_halts.Z.DeflateState.ds_insert s) then
    ubsan_halts.Z.DeflateState.set_insert s (ubsan_halts.Z.DeflateState.ds_strstart s) else s in
  ubsan_halts.Z.DeflateLz.slide_hash s.

Definition s5_pre (s : ubsan_halts.Z.DeflateState.deflate_state) (wsize : Z) : ubsan_halts.Z.DeflateState.deflate_state
  * Z :=
  let more := wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s - ubsan_halts.Z.DeflateState.ds_lookahead s -
    ubsan_halts.Z.DeflateState.ds_strstart s) in
  if Z.leb (wsize + (ubsan_halts.Z.DeflateState.ds_w_size s - ubsan_halts.Z.DeflateState.MIN_LOOKAHEAD))
    (ubsan_halts.Z.DeflateState.ds_strstart s)
  then (s5_slide s wsize more, wrap32 (more + wsize)) else (s, more).

Lemma m_s5_body_shape : forall s wsize,
  ubsan_halts.Z.DeflateLz.fill_window_body s wsize
  = match s5_pre s wsize with
    | (s1, more) =>
        if Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s1)) 0 then (s1, true)
        else match ubsan_halts.Z.DeflateLz.read_buf s1 (ubsan_halts.Z.DeflateLz.RB_window
          (ubsan_halts.Z.DeflateState.ds_strstart s1 + ubsan_halts.Z.DeflateState.ds_lookahead s1)) more with
             | (s2, n) => (s5_seed (ubsan_halts.Z.DeflateState.set_lookahead s2 (ubsan_halts.Z.DeflateState.ds_lookahead
               s2 + n)), false)
             end
    end.
Proof. reflexivity. Qed.

Definition rt_slide (g : Chunk.DeflGeom) (l : RtDeflate14.LSt) (more0 : Z) : RtDeflate14.LSt :=
  let wsize := Chunk.dg_w_size g in
  let l1 := RtDeflate14.setL_window (RtDeflate14.win_move 0 wsize (wsize - more0) (RtDeflate14.ls_window l)) l in
  let l2 := RtDeflate14.setL_matchstart (RtDeflate14.ls_matchstart l1 - wsize) l1 in
  let l3 := RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l2 - wsize) l2 in
  let l4 := RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart l3 - wsize) l3 in
  let l5 := if Z.ltb (RtDeflate14.ls_strstart l4) (RtDeflate14.ls_insert l4)
            then RtDeflate14.setL_insert (RtDeflate14.ls_strstart l4) l4 else l4 in
  RtDeflate14.slide_hash g l5.

Definition rt_pre (g : Chunk.DeflGeom) (l : RtDeflate14.LSt) : RtDeflate14.LSt * Z :=
  let wsize := Chunk.dg_w_size g in
  let more0 := Base.u32 (RtDeflate14.ls_windowsize l - RtDeflate14.ls_lookahead l - RtDeflate14.ls_strstart l) in
  if Z.leb (wsize + Chunk.dg_max_dist g) (RtDeflate14.ls_strstart l)
  then (rt_slide g l more0, more0 + wsize) else (l, more0).

Definition rt_blit (dat : list Z) (l : RtDeflate14.LSt) : RtDeflate14.LSt :=
  let l6 := RtDeflate14.setL_window (RtDeflate14.win_blit dat (RtDeflate14.ls_strstart l + RtDeflate14.ls_lookahead l)
    (RtDeflate14.ls_window l)) l in
  RtDeflate14.setL_lookahead (RtDeflate14.ls_lookahead l6 + Chunk.zlen dat) l6.

Lemma m_rt_body_shape : forall g wrap l st,
  RtDeflate14.fw_step g wrap l st
  = if Z.eqb (Chunk.zlen (RtDeflate14.zs_in st)) 0 then (true, fst (rt_pre g l), st)
    else (false,
          RtDeflate14.fw_seed g (rt_blit (fst (RtDeflate14.read_buf wrap (snd (rt_pre g l)) st)) (fst (rt_pre g l))),
          snd (RtDeflate14.read_buf wrap (snd (rt_pre g l)) st)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The slide                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma m_wrap32_sub : forall a b, wrap32 (wrap32 a - b) = wrap32 (a - b).
Proof.
  intros a b. rewrite !wrap32_mod. rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

(** The slide before [slide_hash], LZ half. *)
(** The slide before [slide_hash], LZ half. *)
Lemma m_slide_pre_hash_g : forall w m s t more,
  lz_rel s t -> s5_geom_g w m s -> RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = (2 * 2 ^ w) ->
  0 <= more <= 262 ->
  let s1 := ubsan_halts.Z.DeflateState.set_window s (arr_blit (ubsan_halts.Z.DeflateState.ds_window s) 0
    (ubsan_halts.Z.DeflateState.ds_window s) (2 ^ w) (wrap32 ((2 ^ w) - more))) in
  let s2 := ubsan_halts.Z.DeflateState.set_match_start s1 (wrap32 (ubsan_halts.Z.DeflateState.ds_match_start s1 - (2 ^
    w))) in
  let s3 := ubsan_halts.Z.DeflateState.set_strstart s2 (ubsan_halts.Z.DeflateState.ds_strstart s2 - (2 ^ w)) in
  let s4 := ubsan_halts.Z.DeflateState.set_block_start s3 (ubsan_halts.Z.DeflateState.ds_block_start s3 - (2 ^ w)) in
  let s5 := if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s4) (ubsan_halts.Z.DeflateState.ds_insert s4) then
    ubsan_halts.Z.DeflateState.set_insert s4 (ubsan_halts.Z.DeflateState.ds_strstart s4) else s4 in
  let l := RtDeflate14.d_ls t in
  let l1 := RtDeflate14.setL_window (RtDeflate14.win_move 0 (2 ^ w) ((2 ^ w) - more) (RtDeflate14.ls_window l)) l in
  let l2 := RtDeflate14.setL_matchstart (RtDeflate14.ls_matchstart l1 - (2 ^ w)) l1 in
  let l3 := RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l2 - (2 ^ w)) l2 in
  let l4 := RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart l3 - (2 ^ w)) l3 in
  let l5 := if Z.ltb (RtDeflate14.ls_strstart l4) (RtDeflate14.ls_insert l4)
            then RtDeflate14.setL_insert (RtDeflate14.ls_strstart l4) l4 else l4 in
  lz_rel s5 (RtDeflate14.setD_ls l5 t) /\ nonlz_view s5 = nonlz_view s.
Proof.
  intros w m s t more Hl Hg Hws Hmore s1 s2 s3 s4 s5 l l1 l2 l3 l4 l5.
  pose proof (sgg_geom _ _ _ Hg) as [Hw9 _]. pose proof (pow_pos_w w Hw9) as Pw.
  assert (Hl0 : lz_rel s (RtDeflate14.setD_ls l t)) by exact Hl.
  pose proof (lzr_win _ _ Hl) as Hrw. pose proof (lzr_wlen _ _ Hl) as Hlw. rewrite Hws in Hrw, Hlw.
  assert (H1 : lz_rel s1 (RtDeflate14.setD_ls l1 t)).
  { apply lz_set_window; [exact Hl0 | apply arr_len_blit |].
    unfold l. rewrite Hws.
    intros j Hj. rewrite arr_get_blit. unfold arr_inb, RtDeflate14.win_move. rewrite Hlw.
    rewrite wrap32_id by (mpow; lia).
    destruct (Z.leb_spec 0 j); destruct (Z.ltb_spec j (0 + Z.max 0 ((2 ^ w) - more)));
      destruct (Z.ltb_spec j (2 * 2 ^ w)); destruct (Z.ltb_spec j (0 + ((2 ^ w) - more))); cbn [andb]; try lia.
    - replace (j - 0 + (2 ^ w)) with ((2 ^ w) + (j - 0)) by lia. apply Hrw. lia.
    - apply Hrw. lia. }
  assert (H2 : lz_rel s2 (RtDeflate14.setD_ls l2 t)).
  { apply lz_set_match_start; [exact H1|].
    subst s1. rewrite ds_match_start__set_window, (lzr_ms _ _ Hl).
    subst l1. cbn [RtDeflate14.setL_window RtDeflate14.ls_matchstart]. apply m_wrap32_sub. }
  assert (H3 : lz_rel s3 (RtDeflate14.setD_ls l3 t)).
  { apply lz_set_strstart; [exact H2|].
    pose proof (lzr_ss _ _ H2) as E. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in E. rewrite E. reflexivity. }
  assert (H4 : lz_rel s4 (RtDeflate14.setD_ls l4 t)).
  { apply lz_set_block_start; [exact H3|].
    pose proof (lzr_bs _ _ H3) as E. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in E. rewrite E. reflexivity. }
  pose proof (lzr_ss _ _ H4) as Hss4. pose proof (lzr_ins _ _ H4) as Hin4.
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Hss4, Hin4.
  subst s5 l5. rewrite Hss4, Hin4.
  destruct (Z.ltb (RtDeflate14.ls_strstart l4) (RtDeflate14.ls_insert l4)).
  - split; [apply lz_set_insert; [exact H4 | reflexivity] | reflexivity].
  - split; [exact H4 | reflexivity].
Qed.
Lemma m_slide_pre_hash : forall s t more,
  lz_rel s t -> s5_geom s -> RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536 ->
  0 <= more <= 262 ->
  let s1 := ubsan_halts.Z.DeflateState.set_window s (arr_blit (ubsan_halts.Z.DeflateState.ds_window s) 0
    (ubsan_halts.Z.DeflateState.ds_window s) 32768 (wrap32 (32768 - more))) in
  let s2 := ubsan_halts.Z.DeflateState.set_match_start s1 (wrap32 (ubsan_halts.Z.DeflateState.ds_match_start s1 -
    32768)) in
  let s3 := ubsan_halts.Z.DeflateState.set_strstart s2 (ubsan_halts.Z.DeflateState.ds_strstart s2 - 32768) in
  let s4 := ubsan_halts.Z.DeflateState.set_block_start s3 (ubsan_halts.Z.DeflateState.ds_block_start s3 - 32768) in
  let s5 := if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s4) (ubsan_halts.Z.DeflateState.ds_insert s4) then
    ubsan_halts.Z.DeflateState.set_insert s4 (ubsan_halts.Z.DeflateState.ds_strstart s4) else s4 in
  let l := RtDeflate14.d_ls t in
  let l1 := RtDeflate14.setL_window (RtDeflate14.win_move 0 32768 (32768 - more) (RtDeflate14.ls_window l)) l in
  let l2 := RtDeflate14.setL_matchstart (RtDeflate14.ls_matchstart l1 - 32768) l1 in
  let l3 := RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l2 - 32768) l2 in
  let l4 := RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart l3 - 32768) l3 in
  let l5 := if Z.ltb (RtDeflate14.ls_strstart l4) (RtDeflate14.ls_insert l4)
            then RtDeflate14.setL_insert (RtDeflate14.ls_strstart l4) l4 else l4 in
  lz_rel s5 (RtDeflate14.setD_ls l5 t) /\ nonlz_view s5 = nonlz_view s.
Proof. intros. eapply (m_slide_pre_hash_g 15 8); via_g_close. Qed.
