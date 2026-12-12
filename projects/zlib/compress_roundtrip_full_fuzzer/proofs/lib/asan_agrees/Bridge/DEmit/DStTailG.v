(** * Bridge.DEmit.DStTailG — pair D13 ([deflate_stored]), part 4 at Z_NO_FLUSH or Z_FINISH: the tail.

    [DStTail.pair_final] / [pair_tail] with a variable [flush] in {Z_NO_FLUSH, Z_FINISH} in place of [Z_FINISH]
    (J2-M4 at level 0).  RT's last seam [DStTail.rt_tail_final] has Z_FINISH written in; [rt_tail_final_g] is the same
    text with [flush], and [rt_tail_eq_g] splits [RD.dst_tail flush] at DStTail's seams for both flushes (the
    BlockDone guard is false at both).  The slide, the refill and high_water ([pair_t_slide], [pair_t_fill],
    [pair_hw]) are flush-free and come from DStTail / DStWin unchanged.  The proof of [pair_final_g] is DStTail's
    with the flush left abstract.

    pc-inflate,            (J2-M4 level 0, L3).  port-small's DStTail is untouched. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Trees DeflateLz DeflateBlk
  RefDeflStored5 RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields asan_agrees.Bridge.BrBits asan_agrees.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrDFlush DTrStored DZHeader
  DStKit DStTrip DStWin DStTail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MReadBuf DMatchIface.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module T5g := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored5 expanded *)
(* kitfix4 alias stage: Module T6g := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6 expanded *)

(* ------------------------------------------------------------------------- *)
(* 1.  RT's last seam at a variable flush                                    *)
(* ------------------------------------------------------------------------- *)

Definition rt_tail_final_g (g : RC.DeflGeom) (flush : Z) (s6 : RD.DSt) : RD.BlockState * RD.DSt :=
  let have2a := Z.shiftr (ZBitsOut.bw_valid (RT.ts_bw (RD.d_ts s6)) + 42) 3 in
  let have2 := RD.zmin (RC.dg_pending_buf_size g - have2a) RD.MAX_STORED in
  let mb2 := RD.zmin have2 (RC.dg_w_size g) in
  let left := RD.ls_strstart (RD.d_ls s6) - RD.ls_blockstart (RD.d_ls s6) in
  if (Z.leb mb2 left)
     || ((negb (Z.eqb left 0) || Z.eqb flush Base.Z_FINISH) && negb (Z.eqb flush Base.Z_NO_FLUSH)
         && (Z.eqb (RC.zlen (RD.zs_in (RD.d_strm s6))) 0) && (Z.leb left have2))
  then
    let len := RD.zmin left have2 in
    let last := if (Z.eqb flush Base.Z_FINISH) && (Z.eqb (RC.zlen (RD.zs_in (RD.d_strm s6))) 0)
                   && (Z.eqb len left) then 1 else 0 in
    let dat := RD.win_take (RD.ls_window (RD.d_ls s6)) (RD.ls_blockstart (RD.d_ls s6)) len in
    let s7 := RD.setD_ts (RT.tr_stored_block dat len last (RD.d_ts s6))
                (RD.setD_ls (RD.setL_blockstart (RD.ls_blockstart (RD.d_ls s6) + len) (RD.d_ls s6)) s6) in
    let s8 := RD.flush_pending s7 in
    (if Z.eqb last 0 then RD.NeedMore else RD.FinishStarted, s8)
  else (RD.NeedMore, s6).

Lemma rt_tail_eq_g : forall g s3 flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  RD.dst_tail flush g s3
  = rt_tail_final_g g flush (RD.dst_highwater (rt_t_fill g (fst (rt_t_slide g s3)) (snd (rt_t_slide g s3)))).
Proof.
  intros g s3 flush [-> | ->];
    unfold RD.dst_tail, rt_tail_final_g, rt_t_fill, rt_t_slide, RD.dst_highwater; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The last block from the window, any flush                             *)
(* ------------------------------------------------------------------------- *)

Lemma pair_final_g_w : forall w m s t pre_out pre_in g flush, (sti_g w m) s t pre_out pre_in -> cfg_facts_g w m g ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.st_final s flush)) = fst (rt_tail_final_g g flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.st_final s flush)) (snd (rt_tail_final_g g flush t)) pre_out pre_in
  /\ post_ok (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.st_final s flush)).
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
  assert (Eth : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored5.t_have s = RD.zmin (PB - hb (DS.ds_bi_valid s)) RD.MAX_STORED).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored5.t_have, DB.MIN, DS.MAX_STORED, RD.zmin, RD.MAX_STORED. rewrite Epbs.
    change (Z.shiftr (DS.ds_bi_valid s + 42) 3) with (hb (DS.ds_bi_valid s)). reflexivity. }
  assert (Etm : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored5.t_mb s = RD.zmin (RD.zmin (PB - hb (DS.ds_bi_valid s)) RD.MAX_STORED) (2 ^ w)).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored5.t_mb. rewrite Eth, Ews. unfold DB.MIN, RD.zmin. reflexivity. }
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.st_final, rt_tail_final_g. cbv zeta.
  rewrite Eth, Etm, <- Ebv, Cpbs, Cws.
  change (Z.shiftr (DS.ds_bi_valid s + 42) 3) with (hb (DS.ds_bi_valid s)).
  change (2 ^ (m + 6) * 4) with PB.
  set (h := hb (DS.ds_bi_valid s)) in *.
  assert (HVb : 0 < RD.zmin (PB - h) RD.MAX_STORED <= PB - h /\ RD.zmin (PB - h) RD.MAX_STORED <= 65535).
  { unfold RD.zmin, RD.MAX_STORED. destruct (Z.ltb_spec 65535 (PB - h)); lia. }
  remember (RD.zmin (PB - h) RD.MAX_STORED) as HV eqn:EHV.
  assert (MBb : 0 < RD.zmin HV (2 ^ w) <= HV /\ RD.zmin HV (2 ^ w) <= 2 ^ w).
  { unfold RD.zmin. destruct (Z.ltb_spec (2 ^ w) HV); lia. }
  remember (RD.zmin HV (2 ^ w)) as MB eqn:EMB.
  rewrite (wrap32_id (DS.ds_strstart s - DS.ds_block_start s)) by lia.
  rewrite <- Ess, <- Ebs, <- Eai.
  change Base.Z_FINISH with Z_FINISH. change Base.Z_NO_FLUSH with Z_NO_FLUSH.
  unfold DB.MIN, RD.zmin.
  match goal with |- context [if ?c then _ else (RD.NeedMore, t)] => destruct c eqn:Cf end.
  2: { cbn [fst snd bs_of]. split; [reflexivity|]. split; [exact Hrel | exact ((sti_post_ok_w w m) _ _ _ _ Si)]. }
  remember (if HV <? DS.ds_strstart s - DS.ds_block_start s then HV
            else DS.ds_strstart s - DS.ds_block_start s) as LEN eqn:HLEN.
  assert (HL : 0 <= LEN <= HV /\ LEN <= DS.ds_strstart s - DS.ds_block_start s)
    by (subst LEN; destruct (Z.ltb_spec HV (DS.ds_strstart s - DS.ds_block_start s)); lia).
  remember (if (flush =? Z_FINISH) && (DS.cs_avail_in (DS.ds_strm s) =? 0)
               && (LEN =? DS.ds_strstart s - DS.ds_block_start s)
            then 1 else 0) as LAST eqn:HLAST.
  destruct (send_bits3_b s (Z.shiftl DS.STORED_BLOCK 1 + LAST) Hbv) as (SB1 & SB2).
  destruct (bi_windup_b (DT.send_bits s (Z.shiftl DS.STORED_BLOCK 1 + LAST) 3) ltac:(lia)) as (BW1 & _).
  pose proof (tsb_pending s (Some (DS.ds_block_start s)) LEN LAST) as TP0. rewrite BW1, SB1, SB2, Hp in TP0.
  assert (TP : DS.ds_pending (DT.tr_stored_block s (Some (DS.ds_block_start s)) LEN LAST) = h + LEN)
    by (rewrite TP0; pose proof (hb_split _ Hbv); unfold h; lia).
  clear TP0.
  assert (Hsrc : stored_src_rt t (Some (DS.ds_block_start s)) LEN
                   (RD.win_take (RD.ls_window (RD.d_ls t)) (DS.ds_block_start s) LEN)).
  { unfold stored_src_rt. split; [lia|]. split; [lia|]. split; [reflexivity|]. intros i Hi. apply Hwin. lia. }
  destruct (pair_tr_stored_block s t pre_out pre_in (Some (DS.ds_block_start s)) LEN LAST
              (RD.win_take (RD.ls_window (RD.d_ls t)) (DS.ds_block_start s) LEN) Hrel Hsn Hpo
              ltac:(lia) ltac:(lia) Hsrc) as (H1 & Hpo1 & Hsn1).
  pose proof (bw4_tr_stored_block s (Some (DS.ds_block_start s)) LEN LAST ltac:(lia)) as F1.
  destruct (bw4_proj _ _ F1) as (_ & Est1 & _ & _).
  assert (Ebs1 : DS.ds_block_start (DT.tr_stored_block s (Some (DS.ds_block_start s)) LEN LAST) = DS.ds_block_start s)
    by (destruct F1 as (E & _); rewrite E; unfold set4; s5bw; reflexivity).
  assert (L1 : arr_len (DS.ds_pending_buf (DT.tr_stored_block s (Some (DS.ds_block_start s)) LEN LAST)) = PB)
    by (destruct F1 as (_ & L & _); lia).
  pose proof (tsb_biv s (Some (DS.ds_block_start s)) LEN LAST) as V1.
  clear F1.
  revert H1 Hpo1 Hsn1 Est1 Ebs1 L1 V1 TP.
  generalize (DT.tr_stored_block s (Some (DS.ds_block_start s)) LEN LAST) as x1.
  generalize (RT.tr_stored_block (RD.win_take (RD.ls_window (RD.d_ls t)) (DS.ds_block_start s) LEN) LEN LAST
                (RD.d_ts t)) as ts1.
  intros ts1 x1 H1 Hpo1 Hsn1 Est1 Ebs1 L1 V1 TP.
  rewrite Ebs1.
  remember (RD.setD_ts ts1 (RD.setD_ls (RD.setL_blockstart (DS.ds_block_start s + LEN) (RD.d_ls t)) t))
    as T2 eqn:ET2.
  remember (DS.set_block_start x1 (DS.ds_block_start s + LEN)) as x2 eqn:EX2.
  assert (H2 : dst_rel x2 T2 pre_out pre_in).
  { subst x2 T2. rewrite <- rt_ls_ts. apply (m_lz_step _ _ _ _ _ _ H1); [apply nonlz_bs|].
    apply lz_set_block_start; [|reflexivity].
    apply lz_rel_same; [reflexivity | exact (proj1 (proj2 H1))]. }
  assert (Fx2 : DS.ds_pending x2 = h + LEN /\ DS.ds_pending_out x2 = 0 /\ DS.ds_bi_valid x2 = 0
                /\ DS.ds_sym_next x2 = 0 /\ DS.ds_strm x2 = DS.ds_strm s
                /\ arr_len (DS.ds_pending_buf x2) = PB).
  { subst x2. autorewrite with s5f_block_start. repeat split; first [lia | assumption]. }
  destruct Fx2 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  assert (ET2s : RD.d_strm T2 = RD.d_strm t) by (subst T2; reflexivity).
  assert (ET2c : RD.d_cfg T2 = RD.d_cfg t) by (subst T2; reflexivity).
  assert (Hok2 : fp_ok x2) by (unfold fp_ok; rewrite Q5, Q6; lia).
  assert (Hfr2 : flush_room x2) by (left; lia).
  pose proof (dst_flush_pending x2 T2 pre_out pre_in H2 Q4 Hfr2 Hok2) as H3.
  cbn [fst snd].
  split; [destruct (LAST =? 0); reflexivity|]. split; [exact H3|].
  destruct (rt_flush_pending_frame T2) as (G1 & _).
  assert (Hc3 : cfg_facts_g w m (RD.d_cfg (RD.flush_pending T2))) by (rewrite G1, ET2c; exact Hc).
  destruct ((rel_view_g w m) _ _ _ _ H3 Hc3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Eao3 & Eto3 & _).
  assert (Hav2 : 0 <= RD.zs_availout (RD.d_strm T2)) by (rewrite ET2s, <- Eao; lia).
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
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.st_final s flush)) = fst (rt_tail_final_g g flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.st_final s flush)) (snd (rt_tail_final_g g flush t)) pre_out pre_in
  /\ post_ok (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.st_final s flush)).
Proof.
  intros. first [ eapply (pair_final_g_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (pair_final_g_w 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The tail, Z_NO_FLUSH or Z_FINISH                                      *)
(* ------------------------------------------------------------------------- *)

Theorem pair_tail_g_w : forall w m s t pre_out pre_in g flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  (sti_g w m) s t pre_out pre_in -> cfg_facts_g w m g ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.post_hw s 0 flush)) = fst (RD.dst_tail flush g t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.post_hw s 0 flush)) (snd (RD.dst_tail flush g t)) pre_out pre_in
  /\ post_ok (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.post_hw s 0 flush)).
Proof.
  intros w m s t pre_out pre_in g flush Hfl Si Hg.
  spow.
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.post_hw_eq, (rt_tail_eq_g g t flush Hfl).
  assert (Eg : negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) = false)
    by (destruct Hfl as [-> | ->]; reflexivity).
  cbn [negb Z.eqb]. rewrite Eg. cbn [andb].
  destruct ((pair_t_slide_w w m) s t pre_out pre_in g Si Hg) as (S4 & H4e & H4s).
  revert S4 H4e.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.st_slide3 s (wrap32 (DS.ds_window_size s - DS.ds_strstart s))) as [s4 h4].
  cbn [fst snd]. intros S4 H4e.
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.post_slide_eq. subst h4.
  pose proof ((si_ss_g w m) _ _ _ _ S4) as Hss4.
  pose proof ((pair_t_fill_w w m) s4 (fst (rt_t_slide g t)) pre_out pre_in g (snd (rt_t_slide g t)) S4 Hg
                ltac:(lia) ltac:(lia)) as S5'.
  pose proof ((pair_hw_w w m) _ _ _ _ S5') as S6.
  exact ((pair_final_g_w w m) _ _ _ _ g flush S6 Hg).
Qed.
Theorem pair_tail_g : forall s t pre_out pre_in g flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  sti s t pre_out pre_in -> cfg_facts g ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.post_hw s 0 flush)) = fst (RD.dst_tail flush g t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.post_hw s 0 flush)) (snd (RD.dst_tail flush g t)) pre_out pre_in
  /\ post_ok (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflStored6.post_hw s 0 flush)).
Proof.
  intros. first [ eapply (pair_tail_g_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (pair_tail_g_w 15 8); via_g_close ].
Qed.
