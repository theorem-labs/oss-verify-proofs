(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStTailG — pair D13 ([deflate_stored]), part 4 at Z_NO_FLUSH or Z_FINISH: the tail.

    [DStTail.pair_final] / [pair_tail] with a variable [flush] in {Z_NO_FLUSH, Z_FINISH} in place of [Z_FINISH]
    (J2-M4 at level 0).  RT's last seam [DStTail.rt_tail_final] has Z_FINISH written in; [rt_tail_final_g] is the same
    text with [flush], and [rt_tail_eq_g] splits [RtDeflate14.dst_tail flush] at DStTail's seams for both flushes (the
    BlockDone guard is false at both).  The slide, the refill and high_water ([pair_t_slide], [pair_t_fill],
    [pair_hw]) are flush-free and come from DStTail / DStWin unchanged.  The proof of [pair_final_g] is DStTail's
    with the flush left abstract.

    pc-inflate,            (J2-M4 level 0, L3).  port-small's DStTail is untouched. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStTrip Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MReadBuf
  Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  RT's last seam at a variable flush                                    *)
(* ------------------------------------------------------------------------- *)

Definition rt_tail_final_g (g : Chunk.DeflGeom) (flush : Z) (s6 : RtDeflate14.DSt) : RtDeflate14.BlockState *
  RtDeflate14.DSt :=
  let have2a := Z.shiftr (ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts s6)) + 42) 3 in
  let have2 := RtDeflate14.zmin (Chunk.dg_pending_buf_size g - have2a) RtDeflate14.MAX_STORED in
  let mb2 := RtDeflate14.zmin have2 (Chunk.dg_w_size g) in
  let left := RtDeflate14.ls_strstart (RtDeflate14.d_ls s6) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls s6) in
  if (Z.leb mb2 left)
     || ((negb (Z.eqb left 0) || Z.eqb flush Base.Z_FINISH) && negb (Z.eqb flush Base.Z_NO_FLUSH)
         && (Z.eqb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm s6))) 0) && (Z.leb left have2))
  then
    let len := RtDeflate14.zmin left have2 in
    let last := if (Z.eqb flush Base.Z_FINISH) && (Z.eqb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm s6))) 0)
                   && (Z.eqb len left) then 1 else 0 in
    let dat := RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls s6)) (RtDeflate14.ls_blockstart
      (RtDeflate14.d_ls s6)) len in
    let s7 := RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block dat len last (RtDeflate14.d_ts s6))
                (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_blockstart (RtDeflate14.d_ls s6) +
                  len) (RtDeflate14.d_ls s6)) s6) in
    let s8 := RtDeflate14.flush_pending s7 in
    (if Z.eqb last 0 then RtDeflate14.NeedMore else RtDeflate14.FinishStarted, s8)
  else (RtDeflate14.NeedMore, s6).

Lemma rt_tail_eq_g : forall g s3 flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  RtDeflate14.dst_tail flush g s3
  = rt_tail_final_g g flush (RtDeflate14.dst_highwater (rt_t_fill g (fst (rt_t_slide g s3)) (snd (rt_t_slide g s3)))).
Proof.
  intros g s3 flush E. cbv beta delta [RtDeflate14.dst_tail].
  lazymatch goal with |- (if ?c then _ else _) = _ =>
    replace c with false by (destruct E as [-> | ->]; reflexivity) end. cbv iota.
  (* the slide: both sides hold the same test, so a variable stands for it *)
  do 3 LetStep.drop_let.
  lazymatch goal with |- (let p := ?P in @?b p) = _ =>
    assert (ES : rt_t_slide g s3
      = (RtDeflate14.setD_ts (if snd P && Z.ltb (PngModel.Trees.ts_matches (RtDeflate14.d_ts s3)) 2
                     then PngModel.Trees.set_matches (PngModel.Trees.ts_matches (RtDeflate14.d_ts s3) + 1)
                       (RtDeflate14.d_ts s3) else RtDeflate14.d_ts s3)
           (RtDeflate14.setD_ls (fst (fst P)) s3), snd (fst P))) by reflexivity;
    rewrite ES; clear ES; generalize P end.
  intros p. cbv beta iota delta [fst snd]. do 7 LetStep.drop_let.
  (* the refill and the high-water mark *)
  lazymatch goal with |- _ = ?F (RtDeflate14.dst_highwater ?f) => LetStep.meet_let f end.
  lazymatch goal with |- _ = ?F ?f => LetStep.meet_let f end.
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The last block from the window, any flush                             *)
(* ------------------------------------------------------------------------- *)

Lemma pair_final_g_w : forall w m s t pre_out pre_in g flush, (sti_g w m) s t pre_out pre_in -> cfg_facts_g w m g ->
  bs_of (snd (ubsan_halts.Z.RefDeflStored6.st_final s flush)) = fst (rt_tail_final_g g flush t)
  /\ dst_rel (fst (ubsan_halts.Z.RefDeflStored6.st_final s flush)) (snd (rt_tail_final_g g flush t)) pre_out pre_in
  /\ post_ok (fst (ubsan_halts.Z.RefDeflStored6.st_final s flush)).
Proof.
  intros w m s t pre_out pre_in g flush Si Hg.
  spow.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc)
    as (Ews & Epbs & Epbl & _ & _ & Ess & Ebs & _ & Eai & Eao & Eto & _ & _ & _ & Ebv).
  pose proof ((cfg_w_size _ _) _ Hg) as Cws. pose proof ((cfg_pbs _ _) _ Hg) as Cpbs.
  (* J2-M6: [h] = (bi_valid + 42) >> 3 header bytes, 5 or 6 *)
  pose proof (hb_range _ Hbv) as HB.
  (* B1: the block budget [have] = MIN (pending_buf_size - h) MAX_STORED and [min_block] = MIN have w_size stay
     symbolic (HV, MB); at (15, 8) they were 65536 - h and 32768.  At memory level 9 the budget is MAX_STORED. *)
  set (PB := 2 ^ (m + 6) * 4) in *.
  assert (PBb : 512 <= PB <= 131072) by (unfold PB; lia).
  assert (Eth : ubsan_halts.Z.RefDeflStored5.t_have s = RtDeflate14.zmin (PB - hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)) RtDeflate14.MAX_STORED).
  { unfold ubsan_halts.Z.RefDeflStored5.t_have, ubsan_halts.Z.DeflateBlk.MIN, ubsan_halts.Z.DeflateState.MAX_STORED,
    RtDeflate14.zmin, RtDeflate14.MAX_STORED. rewrite Epbs.
    change (Z.shiftr (ubsan_halts.Z.DeflateState.ds_bi_valid s + 42) 3) with (hb (ubsan_halts.Z.DeflateState.ds_bi_valid
      s)). reflexivity. }
  assert (Etm : ubsan_halts.Z.RefDeflStored5.t_mb s = RtDeflate14.zmin (RtDeflate14.zmin (PB - hb
    (ubsan_halts.Z.DeflateState.ds_bi_valid s)) RtDeflate14.MAX_STORED) (2 ^ w)).
  { unfold ubsan_halts.Z.RefDeflStored5.t_mb. rewrite Eth, Ews. unfold ubsan_halts.Z.DeflateBlk.MIN, RtDeflate14.zmin.
    reflexivity. }
  unfold ubsan_halts.Z.RefDeflStored6.st_final, rt_tail_final_g. cbv zeta.
  rewrite Eth, Etm, <- Ebv, Cpbs, Cws.
  change (Z.shiftr (ubsan_halts.Z.DeflateState.ds_bi_valid s + 42) 3) with (hb (ubsan_halts.Z.DeflateState.ds_bi_valid
    s)).
  change (2 ^ (m + 6) * 4) with PB.
  set (h := hb (ubsan_halts.Z.DeflateState.ds_bi_valid s)) in *.
  assert (HVb : 0 < RtDeflate14.zmin (PB - h) RtDeflate14.MAX_STORED <= PB - h /\ RtDeflate14.zmin (PB - h)
    RtDeflate14.MAX_STORED <= 65535).
  { unfold RtDeflate14.zmin, RtDeflate14.MAX_STORED. destruct (Z.ltb_spec 65535 (PB - h)); lia. }
  remember (RtDeflate14.zmin (PB - h) RtDeflate14.MAX_STORED) as HV eqn:EHV.
  assert (MBb : 0 < RtDeflate14.zmin HV (2 ^ w) <= HV /\ RtDeflate14.zmin HV (2 ^ w) <= 2 ^ w).
  { unfold RtDeflate14.zmin. destruct (Z.ltb_spec (2 ^ w) HV); lia. }
  remember (RtDeflate14.zmin HV (2 ^ w)) as MB eqn:EMB.
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s)) by lia.
  rewrite <- Ess, <- Ebs, <- Eai.
  change Base.Z_FINISH with Z_FINISH. change Base.Z_NO_FLUSH with Z_NO_FLUSH.
  unfold ubsan_halts.Z.DeflateBlk.MIN, RtDeflate14.zmin.
  match goal with |- context [if ?c then _ else (RtDeflate14.NeedMore, t)] => destruct c eqn:Cf end.
  2: { cbn [fst snd bs_of]. split; [reflexivity|]. split; [exact Hrel | exact ((sti_post_ok_w w m) _ _ _ _ Si)]. }
  remember (if HV <? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s then HV
            else ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s) as LEN
              eqn:HLEN.
  assert (HL : 0 <= LEN <= HV /\ LEN <= ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_block_start s)
    by (subst LEN; destruct (Z.ltb_spec HV (ubsan_halts.Z.DeflateState.ds_strstart s -
      ubsan_halts.Z.DeflateState.ds_block_start s)); lia).
  remember (if (flush =? Z_FINISH) && (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) =?
    0)
               && (LEN =? ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_block_start s)
            then 1 else 0) as LAST eqn:HLAST.
  destruct (send_bits3_b s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + LAST) Hbv) as (SB1 & SB2).
  destruct (bi_windup_b (ubsan_halts.Z.Trees.send_bits s (Z.shiftl ubsan_halts.Z.DeflateState.STORED_BLOCK 1 + LAST) 3)
    ltac:(lia)) as (BW1 & _).
  pose proof (tsb_pending s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) as TP0. rewrite BW1, SB1,
    SB2, Hp in TP0.
  assert (TP : ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.tr_stored_block s (Some
    (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) = h + LEN)
    by (rewrite TP0; pose proof (hb_split _ Hbv); unfold h; lia).
  clear TP0.
  assert (Hsrc : stored_src_rt t (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN
                   (RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
                     (ubsan_halts.Z.DeflateState.ds_block_start s) LEN)).
  { unfold stored_src_rt. split; [lia|]. split; [lia|]. split; [reflexivity|]. intros i Hi. apply Hwin. lia. }
  destruct (pair_tr_stored_block s t pre_out pre_in (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST
              (RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
                (ubsan_halts.Z.DeflateState.ds_block_start s) LEN) Hrel Hsn Hpo
              ltac:(lia) ltac:(lia) Hsrc) as (H1 & Hpo1 & Hsn1).
  pose proof (bw4_tr_stored_block s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST ltac:(lia)) as F1.
  destruct (bw4_proj _ _ F1) as (_ & Est1 & _ & _).
  assert (Ebs1 : ubsan_halts.Z.DeflateState.ds_block_start (ubsan_halts.Z.Trees.tr_stored_block s (Some
    (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) = ubsan_halts.Z.DeflateState.ds_block_start s)
    by (destruct F1 as (E & _); rewrite E; unfold set4; s5bw; reflexivity).
  assert (L1 : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.tr_stored_block s (Some
    (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST)) = PB)
    by (destruct F1 as (_ & L & _); lia).
  pose proof (tsb_biv s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) as V1.
  clear F1.
  revert H1 Hpo1 Hsn1 Est1 Ebs1 L1 V1 TP.
  generalize (ubsan_halts.Z.Trees.tr_stored_block s (Some (ubsan_halts.Z.DeflateState.ds_block_start s)) LEN LAST) as
    x1.
  generalize (PngModel.Trees.tr_stored_block (RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
    (ubsan_halts.Z.DeflateState.ds_block_start s) LEN) LEN LAST
                (RtDeflate14.d_ts t)) as ts1.
  intros ts1 x1 H1 Hpo1 Hsn1 Est1 Ebs1 L1 V1 TP.
  rewrite Ebs1.
  remember (RtDeflate14.setD_ts ts1 (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart
    (ubsan_halts.Z.DeflateState.ds_block_start s + LEN) (RtDeflate14.d_ls t)) t))
    as T2 eqn:ET2.
  remember (ubsan_halts.Z.DeflateState.set_block_start x1 (ubsan_halts.Z.DeflateState.ds_block_start s + LEN)) as x2
    eqn:EX2.
  assert (H2 : dst_rel x2 T2 pre_out pre_in).
  { subst x2 T2. rewrite <- rt_ls_ts. apply (m_lz_step _ _ _ _ _ _ H1); [apply nonlz_bs|].
    apply lz_set_block_start; [|reflexivity].
    apply lz_rel_same; [reflexivity | exact (proj1 (proj2 H1))]. }
  assert (Fx2 : ubsan_halts.Z.DeflateState.ds_pending x2 = h + LEN /\ ubsan_halts.Z.DeflateState.ds_pending_out x2 = 0
    /\ ubsan_halts.Z.DeflateState.ds_bi_valid x2 = 0
                /\ ubsan_halts.Z.DeflateState.ds_sym_next x2 = 0 /\ ubsan_halts.Z.DeflateState.ds_strm x2 =
                  ubsan_halts.Z.DeflateState.ds_strm s
                /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf x2) = PB).
  { subst x2. autorewrite with s5f_block_start. repeat split; first [lia | assumption]. }
  destruct Fx2 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  assert (ET2s : RtDeflate14.d_strm T2 = RtDeflate14.d_strm t) by (subst T2; reflexivity).
  assert (ET2c : RtDeflate14.d_cfg T2 = RtDeflate14.d_cfg t) by (subst T2; reflexivity).
  assert (Hok2 : fp_ok x2) by (unfold fp_ok; rewrite Q5, Q6; lia).
  assert (Hfr2 : flush_room x2) by (left; lia).
  pose proof (dst_flush_pending x2 T2 pre_out pre_in H2 Q4 Hfr2 Hok2) as H3.
  cbn [fst snd].
  split; [destruct (LAST =? 0); reflexivity|]. split; [exact H3|].
  destruct (rt_flush_pending_frame T2) as (G1 & _).
  assert (Hc3 : cfg_facts_g w m (RtDeflate14.d_cfg (RtDeflate14.flush_pending T2))) by (rewrite G1, ET2c; exact Hc).
  destruct ((rel_view_g w m) _ _ _ _ H3 Hc3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Eao3 & Eto3 & _).
  assert (Hav2 : 0 <= RtDeflate14.zs_availout (RtDeflate14.d_strm T2)) by (rewrite ET2s, <- Eao; lia).
  destruct (rt_flush_pending_out T2 Hav2) as (O1 & O2 & O3).
  rewrite ET2s in O2, O3.
  split; [rewrite flush_sym_next; exact Q4|]. split.
  - unfold fp_ok. rewrite flush_pending_pb_len, Q6, Eao3, Eto3. lia.
  - intros Hne. destruct (flush_pending_drained x2 Q2 ltac:(lia) ltac:(lia) ltac:(lia) Hne) as (D1 & D2 & _).
    split; [exact D2|]. rewrite D1, flush_pending_pb_len, Q6. lia.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma pair_final_g : forall s t pre_out pre_in g flush, sti s t pre_out pre_in -> cfg_facts g ->
  bs_of (snd (ubsan_halts.Z.RefDeflStored6.st_final s flush)) = fst (rt_tail_final_g g flush t)
  /\ dst_rel (fst (ubsan_halts.Z.RefDeflStored6.st_final s flush)) (snd (rt_tail_final_g g flush t)) pre_out pre_in
  /\ post_ok (fst (ubsan_halts.Z.RefDeflStored6.st_final s flush)).
Proof.
  intros. first [ eapply (pair_final_g_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (pair_final_g_w 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The tail, Z_NO_FLUSH or Z_FINISH                                      *)
(* ------------------------------------------------------------------------- *)

Theorem pair_tail_g_w : forall w m s t pre_out pre_in g flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  (sti_g w m) s t pre_out pre_in -> cfg_facts_g w m g ->
  bs_of (snd (ubsan_halts.Z.RefDeflStored6.post_hw s 0 flush)) = fst (RtDeflate14.dst_tail flush g t)
  /\ dst_rel (fst (ubsan_halts.Z.RefDeflStored6.post_hw s 0 flush)) (snd (RtDeflate14.dst_tail flush g t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.RefDeflStored6.post_hw s 0 flush)).
Proof.
  intros w m s t pre_out pre_in g flush Hfl Si Hg.
  spow.
  rewrite ubsan_halts.Z.RefDeflStored6.post_hw_eq, (rt_tail_eq_g g t flush Hfl).
  assert (Eg : negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) = false)
    by (destruct Hfl as [-> | ->]; reflexivity).
  cbn [negb Z.eqb]. rewrite Eg. cbn [andb].
  destruct ((pair_t_slide_w w m) s t pre_out pre_in g Si Hg) as (S4 & H4e & H4s).
  revert S4 H4e.
  destruct (ubsan_halts.Z.RefDeflStored6.st_slide3 s (wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s -
    ubsan_halts.Z.DeflateState.ds_strstart s))) as [s4 h4].
  cbn [fst snd]. intros S4 H4e.
  rewrite ubsan_halts.Z.RefDeflStored6.post_slide_eq. subst h4.
  pose proof ((si_ss_g w m) _ _ _ _ S4) as Hss4.
  pose proof ((pair_t_fill_w w m) s4 (fst (rt_t_slide g t)) pre_out pre_in g (snd (rt_t_slide g t)) S4 Hg
                ltac:(lia) ltac:(lia)) as S5'.
  pose proof ((pair_hw_w w m) _ _ _ _ S5') as S6.
  exact ((pair_final_g_w w m) _ _ _ _ g flush S6 Hg).
Qed.
Theorem pair_tail_g : forall s t pre_out pre_in g flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  sti s t pre_out pre_in -> cfg_facts g ->
  bs_of (snd (ubsan_halts.Z.RefDeflStored6.post_hw s 0 flush)) = fst (RtDeflate14.dst_tail flush g t)
  /\ dst_rel (fst (ubsan_halts.Z.RefDeflStored6.post_hw s 0 flush)) (snd (RtDeflate14.dst_tail flush g t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.RefDeflStored6.post_hw s 0 flush)).
Proof.
  intros. first [ eapply (pair_tail_g_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (pair_tail_g_w 15 8); via_g_close ].
Qed.
