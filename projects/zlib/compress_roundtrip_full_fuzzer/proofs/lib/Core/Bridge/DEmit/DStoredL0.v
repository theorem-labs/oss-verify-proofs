(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStoredL0 — J2-M4 at level 0, L5: deflate_stored's pair at Z_NO_FLUSH / Z_FINISH with what RT
    keeps besides the relation.

    [st_deflate_stored_l0] is [DStoredG.st_deflate_stored_g] plus, on RT's side: the fields a level-0 call never
    writes ([DStRt0.fr]), the progress facts ([DStRt0.rp]: chains against strstart by [matches], insert, high_water),
    and [sti]'s RT half at the end ([sti_rt]; [sti] itself does not hold after a last block that left bytes in the
    queue).  The proof walks DStoredG's / DStTailG's seams once more, with DStRt0's step lemmas beside the pair
    lemmas.

    pc-inflate,            (J2-M4 level 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStTrip Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStTripG
  Core.Bridge.DEmit.DStTailG Core.Bridge.DEmit.DStRt0 Core.Bridge.DEmit.DSt5L0 Core.Bridge.DEmit.DStEm0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  sti's RT half                                                         *)
(* ------------------------------------------------------------------------- *)

Definition sti_rt_w (w m : Z) (t : RtDeflate14.DSt) : Prop :=
  cfg_facts_g w m (RtDeflate14.d_cfg t) /\ rb_ok t /\ RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = (2 * 2 ^ w)
  /\ 0 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) /\
    RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= (2 * 2 ^ w)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32   (* B4: per call, as DStKit.si_inlen_g *)
  /\ (forall i, 0 <= i < (2 * 2 ^ w) -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256)
  /\ 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= (2 ^ w)
  (* B4: the symbol count's bound, as mt_inv_g's block field reads it (level 0 tallies nothing: S5's si_sym_g 0) *)
  /\ 0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) <= 3 * 2 ^ 15.

Definition sti_rt (t : RtDeflate14.DSt) : Prop :=
  cfg_facts (RtDeflate14.d_cfg t) /\ rb_ok t /\ RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536
  /\ 0 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) /\
    RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= 65536
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32   (* B4: per call, as DStKit.si_inlen *)
  /\ (forall i, 0 <= i < 65536 -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256)
  /\ 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= 32768
  /\ 0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) <= 3 * 2 ^ 15.   (* B4: as sti_rt_w *)

Lemma sti_sti_rt_w : forall w m s t pre_out pre_in, (sti_g w m) s t pre_out pre_in -> (sti_rt_w w m) t.
Proof.
  intros w m s t pre_out pre_in [Hrel _ _ _ Hsn _ _ _ Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  spow.
  unfold sti_rt_w. split; [exact Hc|]. split; [exact Hrb|]. split; [exact Hwsz|]. split; [exact Hbs|].
  split; [exact Hss|]. split; [exact Hdone|]. split; [exact Hinl|]. split; [exact Hwin|]. split; [exact Hins|].
  (* B4: RT's symbol count is S5's (sym_rel), which is 0 here (si_sym_g) *)
  destruct Hrel as (_ & _ & _ & (Sn & _) & _). rewrite <- Sn, Hsn. change (2 ^ 15) with 32768. lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma sti_sti_rt : forall s t pre_out pre_in, sti s t pre_out pre_in -> sti_rt t.
Proof.
  intros s t pre_out pre_in Si.
  destruct (sti_sti_rt_w 15 8 s t pre_out pre_in (sti_to_g _ _ _ _ Si)) as (_ & R).
  split; [exact (si_cfg _ _ _ _ Si) | exact R].
Qed.

(** The last block from the window moves block_start by at most what the window holds. *)
(** The last block from the window moves block_start by at most what the window holds. *)
Lemma rt_final_sti_rt_w : forall w m g flush t, (sti_rt_w w m) t -> 0 <= ZBitsOut.bw_valid (PngModel.Trees.ts_bw
  (RtDeflate14.d_ts t)) <= 7 ->
  Chunk.dg_pending_buf_size g = 2 ^ (m + 6) * 4 -> (sti_rt_w w m) (snd (rt_tail_final_g g flush t)).
Proof.
  intros w m g flush t Hs Hbv Hpbs.
  pose proof Hs as (Hc & Hrb & Hwsz & Hbs & Hss & Hdone & Hinl & Hwin & Hins & Hsym).
  spow.
  unfold rt_tail_final_g. cbv zeta. rewrite Hpbs.
  pose proof (hb_range _ Hbv) as HB.
  change (Z.shiftr (ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) + 42) 3) with (hb (ZBitsOut.bw_valid
    (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)))).
  set (h := hb (ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)))) in *.
  (* B1: the block budget MIN (PB - h) MAX_STORED stays symbolic (HV) *)
  assert (HVb : 0 <= RtDeflate14.zmin (2 ^ (m + 6) * 4 - h) RtDeflate14.MAX_STORED).
  { unfold RtDeflate14.zmin, RtDeflate14.MAX_STORED. destruct (Z.ltb_spec 65535 (2 ^ (m + 6) * 4 - h)); lia. }
  remember (RtDeflate14.zmin (2 ^ (m + 6) * 4 - h) RtDeflate14.MAX_STORED) as HV eqn:EHV.
  match goal with |- context [if ?c then _ else (RtDeflate14.NeedMore, t)] => destruct c end.
  2: { cbn [snd]. exact Hs. }
  cbn [snd].
  match goal with |- context [RtDeflate14.flush_pending ?x] =>
    destruct (rt_flush_pending_frame x) as (F1 & _ & _ & F4 & F5 & F6 & F7 & F8 & _) end.
  unfold sti_rt_w. rewrite F1, F5, F7, F6.
  cbn [RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.d_wrap RtDeflate14.setD_ts RtDeflate14.setD_ls
    RtDeflate14.setL_blockstart RtDeflate14.ls_windowsize
       RtDeflate14.ls_blockstart RtDeflate14.ls_strstart RtDeflate14.ls_window RtDeflate14.ls_insert].
  assert (Hlen : 0 <= RtDeflate14.zmin (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart
    (RtDeflate14.d_ls t)) HV
                 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)).
  { unfold RtDeflate14.zmin.
    destruct (Z.ltb_spec HV (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls
      t))); lia. }
  split; [exact Hc|]. split.
  { apply (rb_ok_frame t); [rewrite F4; reflexivity | exact F6 | exact F8 | exact Hrb]. }
  split; [exact Hwsz|]. split; [lia|]. split; [exact Hss|]. split; [exact Hdone|]. split; [exact Hinl|].
  split; [exact Hwin|]. split; [exact Hins|].
  (* B4: a stored block and a flush move bits only *)
  rewrite flush_pending_symnext. exact Hsym.
Qed.
(* Corollary of the general lemma above. *)
Lemma rt_final_sti_rt : forall g flush t, sti_rt t -> 0 <= ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t))
  <= 7 ->
  Chunk.dg_pending_buf_size g = 65536 -> sti_rt (snd (rt_tail_final_g g flush t)).
Proof.
  intros g flush t Hs Hbv Hpbs.
  pose proof Hs as (Hc & HR).
  destruct (rt_final_sti_rt_w 15 8 g flush t (conj (cfg_facts_to_g _ Hc) HR) Hbv Hpbs) as (_ & R).
  assert (Ec : RtDeflate14.d_cfg (snd (rt_tail_final_g g flush t)) = RtDeflate14.d_cfg t).
  { unfold rt_tail_final_g. cbv zeta.
    match goal with |- context [if ?c then _ else (RtDeflate14.NeedMore, t)] => destruct c end.
    - cbn [snd]. match goal with |- context [RtDeflate14.flush_pending ?x] =>
        destruct (rt_flush_pending_frame x) as (F1 & _) end.
      rewrite F1. reflexivity.
    - reflexivity. }
  split; [rewrite Ec; exact Hc | exact R].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The pair with RT's extra facts, any flush (J2-M6 piece C: deflateParams' internal Z_BLOCK call takes the
       block_done exit when the input is used up at a block boundary)                                          *)
(* ------------------------------------------------------------------------- *)

(** RT's tail at any flush: the block_done exit, else the slide / refill / last block (RT's own flush constants,
    so that the test matches [RtDeflate14.dst_tail]'s text). *)
Definition rt_bd_cond (flush : Z) (t : RtDeflate14.DSt) : bool :=
  negb (Z.eqb flush OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Base.Z_NO_FLUSH)
  && negb (Z.eqb flush OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Base.Z_FINISH)
  && (Z.eqb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) 0)
  && (Z.eqb (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t))).

Lemma rt_tail_bd : forall g s3 flush, rt_bd_cond flush s3 = true -> RtDeflate14.dst_tail flush g s3 =
  (RtDeflate14.BlockDone, s3).
Proof. intros g s3 flush E. unfold rt_bd_cond in E. unfold RtDeflate14.dst_tail. rewrite E. reflexivity. Qed.

Lemma rt_tail_eq_g2 : forall g s3 flush, rt_bd_cond flush s3 = false ->
  RtDeflate14.dst_tail flush g s3
  = rt_tail_final_g g flush (RtDeflate14.dst_highwater (rt_t_fill g (fst (rt_t_slide g s3)) (snd (rt_t_slide g s3)))).
Proof.
  intros g s3 flush E. unfold rt_bd_cond in E.
  cbv beta delta [RtDeflate14.dst_tail]. rewrite E.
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

(** S5's block_done test reads the same four values. *)
(** S5's block_done test reads the same four values. *)
Lemma bd_cond_eq_w : forall w m s t pre_out pre_in flush, (sti_g w m) s t pre_out pre_in ->
  negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH)
  && (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) =? 0) &&
    (ubsan_halts.Z.DeflateState.ds_strstart s =? ubsan_halts.Z.DeflateState.ds_block_start s)
  = rt_bd_cond flush t.
Proof.
  intros w m s t pre_out pre_in flush H.
  spow.
  destruct ((rel_view_g w m) _ _ _ _ ((si_rel_g w m) _ _ _ _ H) ((si_cfg_g w m) _ _ _ _ H))
    as (_ & _ & _ & _ & _ & Ess & Ebs & _ & Eai & _).
  unfold rt_bd_cond. rewrite Eai, Ess, Ebs. reflexivity.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply mt0_inv_to_g; eassumption)
  | (apply rt_bi_to_g; eassumption)
  | (apply em_core_b0_to_w; eassumption)
  | (apply em_core_bl_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma bd_cond_eq : forall s t pre_out pre_in flush, sti s t pre_out pre_in ->
  negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH)
  && (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) =? 0) &&
    (ubsan_halts.Z.DeflateState.ds_strstart s =? ubsan_halts.Z.DeflateState.ds_block_start s)
  = rt_bd_cond flush t.
Proof.
  intros. first [ eapply (bd_cond_eq_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (bd_cond_eq_w 15 8); via_g_close ].
Qed.

Theorem st_deflate_stored_l0g_w : forall w m s t pre_out pre_in flush,
  (sti_g w m) s t pre_out pre_in -> rp t -> em_core_b0_w s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = fst (RtDeflate14.deflate_stored flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) (snd (RtDeflate14.deflate_stored flush t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ fr t (snd (RtDeflate14.deflate_stored flush t)) /\ rp (snd (RtDeflate14.deflate_stored flush t))
  /\ (sti_rt_w w m) (snd (RtDeflate14.deflate_stored flush t))
  /\ em_core_b0_w (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ (fst (RtDeflate14.deflate_stored flush t) = RtDeflate14.FinishDone -> ubsan_halts.Z.DeflateState.ds_pending (fst
    (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = 0).
Proof.
  intros w m s t pre_out pre_in flush Si Hr He.
  spow.
  assert (Q0 : q5 s s).
  { split; [reflexivity|]. destruct He as [_ [[C0 _] _] _ _].
    split; [exact (ecw_pbb _ C0) | exact (ecw_bib _ C0)]. }
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g w m) _ _ _ _ Hrel Hc) as (Ews & Epbs & _ & _ & _ & _ & _ & _ & Eai & Eao & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel) as D0.
  pose proof Hrel as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
  destruct Hst as (Hni & Hai & _).
  pose proof ((cfg_w_size _ _) _ Hc) as Cws. pose proof ((cfg_pbs _ _) _ Hc) as Cpbs.
  rewrite ubsan_halts.Z.RefDeflStored6.deflate_stored_eq1.
  unfold RtDeflate14.deflate_stored. cbv zeta.
  (* B1: min_block = MIN (pending_buf_size - 5) w_size stays symbolic (MBK); at (15, 8) it was 32768 *)
  assert (MBKb : 0 <= RtDeflate14.zmin (2 ^ (m + 6) * 4 - 5) (2 ^ w) < 2 ^ 32).
  { unfold RtDeflate14.zmin. destruct (Z.ltb_spec (2 ^ w) (2 ^ (m + 6) * 4 - 5)); lia. }
  replace (wrap32 (ubsan_halts.Z.DeflateBlk.MIN (ubsan_halts.Z.DeflateState.ds_pending_buf_size s - 5)
    (ubsan_halts.Z.DeflateState.ds_w_size s)))
    with (RtDeflate14.zmin (2 ^ (m + 6) * 4 - 5) (2 ^ w))
    by (rewrite Epbs, Ews; change (ubsan_halts.Z.DeflateBlk.MIN (2 ^ (m + 6) * 4 - 5) (2 ^ w)) with (RtDeflate14.zmin (2
      ^ (m + 6) * 4 - 5) (2 ^ w));
        rewrite wrap32_id by lia; reflexivity).
  rewrite Cpbs, Cws.
  remember (RtDeflate14.zmin (2 ^ (m + 6) * 4 - 5) (2 ^ w)) as MBK eqn:EMBK.
  pose proof ((st_loop_g_w w m) (Z.to_nat (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
    s) + 1))
                (Z.to_nat (RtDeflate14.zs_availout (RtDeflate14.d_strm t) / 5) + 3) s t pre_out pre_in MBK flush Si
                ltac:(lia) ltac:(rewrite <- Eao; lia)) as L.
  pose proof (rt_loop_same (Z.to_nat (RtDeflate14.zs_availout (RtDeflate14.d_strm t) / 5) + 3) flush MBK t) as LS.
  pose proof (q5_loop (Z.to_nat (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 1)) s
    s flush MBK Q0) as QL.
  cbv zeta in L. revert L LS QL.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_stored_loop (Z.to_nat (ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm s) + 1)) s flush MBK)
    as [s1 last].
  destruct (RtDeflate14.dst_loop (Z.to_nat (RtDeflate14.zs_availout (RtDeflate14.d_strm t) / 5) + 3) flush MBK t) as
    [last0 t1].
  cbn [fst snd]. intros (L1 & L2 & L3 & L4 & L5 & L6) LS QL. subst last0.
  rewrite ubsan_halts.Z.RefDeflStored6.post_loop_eq.
  pose proof ((si_rel_g w m) _ _ _ _ L2) as Hrel1.
  destruct ((rel_view_g w m) _ _ _ _ Hrel1 ((si_cfg_g w m) _ _ _ _ L2)) as (_ & _ & _ & _ & _ & _ & _ & _ & Eai1 & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel1) as D1.
  assert (Z1 : 0 <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  assert (Z2 : 0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1))) by (unfold Chunk.zlen; lia).
  assert (Z3 : 0 <= Chunk.zlen pre_in) by (unfold Chunk.zlen; lia).
  rewrite (wrap32_id (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) -
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s1))) by lia.
  rewrite Eai, Eai1.
  pose proof ((pair_wupd_w w m) s1 t1 pre_out pre_in
                (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) - Chunk.zlen (RtDeflate14.zs_in
                  (RtDeflate14.d_strm t1))) (RtDeflate14.d_cfg t)
                L2 Cws ltac:(lia) ltac:(lia)) as W.
  pose proof ((pair_hw_w w m) _ _ _ _ W) as H.
  (* RT: the loop, the window update, high_water *)
  pose proof (same_rp _ _ LS Hr) as R1. pose proof (same_fr _ _ LS) as F1.
  assert (Ec1 : RtDeflate14.d_cfg t1 = RtDeflate14.d_cfg t) by (destruct F1 as (E & _); exact E).
  destruct ((rt_wupd_rp_w w) (RtDeflate14.d_cfg t) (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) - Chunk.zlen
    (RtDeflate14.zs_in (RtDeflate14.d_strm t1))) t1
              Ec1 R1 Cws ((si_wsz_g w m) _ _ _ _ L2) ltac:(lia)) as (FW & RW).
  destruct (rt_hw_rp _ RW) as (FH & RH).
  pose proof (fr_trans _ _ _ F1 (fr_trans _ _ _ FW FH)) as F3.
  pose proof (q5_hw _ _ (q5_wupd _ _ (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) - Chunk.zlen
    (RtDeflate14.zs_in (RtDeflate14.d_strm t1))) QL))
    as Q3.
  revert H FH RH F3 Q3.
  generalize (RtDeflate14.dst_highwater
                (RtDeflate14.dst_win_update (RtDeflate14.d_cfg t) (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))
                  - Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1)))
                   t1)) as t3.
  generalize (ubsan_halts.Z.RefDeflStored5.hw_st (ubsan_halts.Z.RefDeflStored6.st_wupd s1 (Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t)) - Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1)))))
    as s3.
  intros s3 t3 H FH RH F3 Q3.
  assert (Ec3 : RtDeflate14.d_cfg t3 = RtDeflate14.d_cfg t) by (destruct F3 as (E & _); exact E).
  destruct (Z.eqb_spec last 0) as [E0|E0].
  2:{ rewrite ubsan_halts.Z.RefDeflStored6.post_hw_eq.
      replace (negb (last =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact E0).
      cbn [fst snd bs_of].
      split; [reflexivity|]. split; [exact ((si_rel_g w m) _ _ _ _ H)|]. split; [exact ((sti_post_ok_w w m) _ _ _ _ H)|].
      split; [exact F3|]. split; [exact RH|]. split; [exact ((sti_sti_rt_w w m) _ _ _ _ H)|].
      destruct ((rel_view_g w m) _ _ _ _ ((si_rel_g w m) _ _ _ _ H) ((si_cfg_g w m) _ _ _ _ H)) as (_ & _ & Epl3 & _).
      split; [| intros _; exact ((si_pend_g w m) _ _ _ _ H)].
      apply (em_core_b0_of_g s s3 He Q3 ((si_biv_g w m) _ _ _ _ H)).
      all: pose proof ((si_pend_g w m) _ _ _ _ H); pose proof ((si_pout_g w m) _ _ _ _ H); pose proof ((si_tout_g w m) _ _ _ _ H);
           pose proof ((si_aout_g w m) _ _ _ _ H); pose proof ((si_room_g w m) _ _ _ _ H); lia. }
  subst last. cbn [negb Z.eqb].
  (* the tail, at DStTailG's seams; first the block_done exit (a flush other than Z_NO_FLUSH / Z_FINISH, the input
     used up, strstart = block_start) *)
  rewrite ubsan_halts.Z.RefDeflStored6.post_hw_eq. cbn [negb Z.eqb].
  rewrite ((bd_cond_eq_w w m) s3 t3 pre_out pre_in flush H).
  destruct (rt_bd_cond flush t3) eqn:Ebd.
  { rewrite (rt_tail_bd (RtDeflate14.d_cfg t) t3 flush Ebd).
    cbn [fst snd bs_of].
    split; [reflexivity|]. split; [exact ((si_rel_g w m) _ _ _ _ H)|]. split; [exact ((sti_post_ok_w w m) _ _ _ _ H)|].
    split; [exact F3|]. split; [exact RH|]. split; [exact ((sti_sti_rt_w w m) _ _ _ _ H)|].
    destruct ((rel_view_g w m) _ _ _ _ ((si_rel_g w m) _ _ _ _ H) ((si_cfg_g w m) _ _ _ _ H)) as (_ & _ & Epl3 & _).
    split; [| intros E; discriminate E].
    apply (em_core_b0_of_g s s3 He Q3 ((si_biv_g w m) _ _ _ _ H)).
    all: pose proof ((si_pend_g w m) _ _ _ _ H); pose proof ((si_pout_g w m) _ _ _ _ H); pose proof ((si_tout_g w m) _ _ _ _ H);
         pose proof ((si_aout_g w m) _ _ _ _ H); pose proof ((si_room_g w m) _ _ _ _ H); lia. }
  rewrite (rt_tail_eq_g2 (RtDeflate14.d_cfg t) t3 flush Ebd).
  destruct ((pair_t_slide_w w m) s3 t3 pre_out pre_in (RtDeflate14.d_cfg t) H Hc) as (S4 & H4e & H4s).
  destruct ((rt_slide_rp_w w) (RtDeflate14.d_cfg t) t3 Ec3 RH Cws ((si_wsz_g w m) _ _ _ _ H) (proj2 ((si_bs_g w m) _ _ _
    _ H))) as (FS & RS).
  pose proof (q5_slide3 _ _ (wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s3 -
    ubsan_halts.Z.DeflateState.ds_strstart s3)) Q3) as Q4.
  revert S4 H4e FS RS Q4.
  destruct (ubsan_halts.Z.RefDeflStored6.st_slide3 s3 (wrap32 (ubsan_halts.Z.DeflateState.ds_window_size s3 -
    ubsan_halts.Z.DeflateState.ds_strstart s3))) as [s4 h4].
  cbn [fst snd]. intros S4 H4e FS RS Q4.
  rewrite ubsan_halts.Z.RefDeflStored6.post_slide_eq. subst h4.
  pose proof ((si_ss_g w m) _ _ _ _ S4) as Hss4.
  pose proof ((pair_t_fill_w w m) s4 (fst (rt_t_slide (RtDeflate14.d_cfg t) t3)) pre_out pre_in (RtDeflate14.d_cfg t)
                (snd (rt_t_slide (RtDeflate14.d_cfg t) t3)) S4 Hc ltac:(lia) ltac:(lia)) as S5'.
  pose proof (fr_trans _ _ _ F3 FS) as F4.
  assert (Ec4 : RtDeflate14.d_cfg (fst (rt_t_slide (RtDeflate14.d_cfg t) t3)) = RtDeflate14.d_cfg t) by (destruct F4 as
    (E & _); exact E).
  destruct ((rt_fill_rp_w w) (RtDeflate14.d_cfg t) (fst (rt_t_slide (RtDeflate14.d_cfg t) t3)) (snd (rt_t_slide
    (RtDeflate14.d_cfg t) t3))
              Ec4 RS Cws ltac:(lia) ltac:(rewrite ((si_wsz_g w m) _ _ _ _ S4); lia)) as (FF & RF).
  pose proof ((pair_hw_w w m) _ _ _ _ S5') as S6.
  destruct (rt_hw_rp _ RF) as (FH2 & RH2).
  pose proof (fr_trans _ _ _ F4 (fr_trans _ _ _ FF FH2)) as F6.
  destruct ((pair_final_g_w w m) _ _ _ _ (RtDeflate14.d_cfg t) flush S6 Hc) as (P1 & P2 & P3).
  pose proof (rt_final_same (RtDeflate14.d_cfg t) flush
                (RtDeflate14.dst_highwater (rt_t_fill (RtDeflate14.d_cfg t) (fst (rt_t_slide (RtDeflate14.d_cfg t) t3))
                                    (snd (rt_t_slide (RtDeflate14.d_cfg t) t3))))) as FS7.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split; [exact (fr_trans _ _ _ F6 (same_fr _ _ FS7))|].
  split; [exact (same_rp _ _ FS7 RH2)|].
  destruct ((rel_view_g w m) _ _ _ _ ((si_rel_g w m) _ _ _ _ S6) ((si_cfg_g w m) _ _ _ _ S6))
    as (Ews6 & Epbs6 & _ & _ & _ & Ess6 & Ebs6 & _ & _ & _ & _ & _ & _ & _ & Ebv6).
  split.
  { apply (rt_final_sti_rt_w w m); [exact ((sti_sti_rt_w w m) _ _ _ _ S6) | | exact ((cfg_pbs _ _) _ Hc)].
    rewrite <- Ebv6. exact ((si_biv_g w m) _ _ _ _ S6). }
  (* S5: q5 through the slide, the refill, high_water and the last block, then em_core_b0_w *)
  pose proof (q5_hw _ _ (q5_fillw _ _ (ubsan_halts.Z.RefDeflStored5.fmin (snd (rt_t_slide (RtDeflate14.d_cfg t) t3))
                                         (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm
                                           s4))) Q4)) as Q6.
  pose proof ((si_bs_g w m) _ _ _ _ S6) as Bs6. pose proof ((si_ss_g w m) _ _ _ _ S6) as Ss6.
  rewrite <- Ebs6, <- Ess6 in Bs6. rewrite <- Ess6 in Ss6.
  pose proof ((si_biv_g w m) _ _ _ _ S6) as Bv6. pose proof (hb_range _ Bv6) as HB6.
  (* B1: q5_final takes any non-negative budget; t_have = MIN (PB - h) MAX_STORED is one *)
  assert (Th6 : 0 <= ubsan_halts.Z.RefDeflStored5.t_have (ubsan_halts.Z.RefDeflStored5.hw_st
    (ubsan_halts.Z.RefDeflStored6.st_fillw s4 (ubsan_halts.Z.RefDeflStored5.fmin (snd (rt_t_slide (RtDeflate14.d_cfg t)
    t3))
                                                          (ubsan_halts.Z.DeflateState.cs_avail_in
                                                            (ubsan_halts.Z.DeflateState.ds_strm s4)))))).
  { unfold ubsan_halts.Z.RefDeflStored5.t_have, ubsan_halts.Z.DeflateBlk.MIN, ubsan_halts.Z.DeflateState.MAX_STORED.
    rewrite Epbs6.
    match goal with |- context [Z.shiftr (?b + 42) 3] => change (Z.shiftr (b + 42) 3) with (hb b) end.
    match goal with |- context [hb ?b] => destruct (Z.ltb_spec 65535 (2 ^ (m + 6) * 4 - hb b)); lia end. }
  pose proof (q5_final _ _ flush _ Q6 eq_refl Th6 Bs6 ltac:(lia)
                (fun j Hj => (s5_win_bytes_w w m) _ _ _ _ S6 j ltac:(lia))) as QF.
  destruct ((post5_final_w w m) _ _ _ _ flush S6) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & _).
  split; [exact (em_core_b0_of_g s _ He QF B1 B2 B3 B4 B5 B6 B7 B8)|].
  intros E. exfalso. exact (rt_final_nfd _ _ _ E).
Qed.
(* Corollary of the general lemma above. *)
Local Lemma em_core_b0_of_w : forall s, 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_b0_w s ->
  em_core_b0 s.
Proof.
  intros s L W. constructor; [exact (e0w_level _ W) | | exact (e0w_sym _ W) | exact (e0w_biv _ W)].
  constructor; [|exact (ebw_q _ (e0w_core _ W))].
  exact (em_inv_of_w (ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out
    (ubsan_halts.Z.DeflateState.set_level s 1) 0) 0) L (ebw_core _ (e0w_core _ W))).
Qed.

Theorem st_deflate_stored_l0g : forall s t pre_out pre_in flush,
  sti s t pre_out pre_in -> rp t -> em_core_b0 s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = fst (RtDeflate14.deflate_stored flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) (snd (RtDeflate14.deflate_stored flush t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ fr t (snd (RtDeflate14.deflate_stored flush t)) /\ rp (snd (RtDeflate14.deflate_stored flush t))
  /\ sti_rt (snd (RtDeflate14.deflate_stored flush t))
  /\ em_core_b0 (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ (fst (RtDeflate14.deflate_stored flush t) = RtDeflate14.FinishDone -> ubsan_halts.Z.DeflateState.ds_pending (fst
    (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = 0).
Proof.
  intros s t pre_out pre_in flush Si Hrp He.
  assert (W0 : em_core_b0_w s).
  { constructor; [exact (e0_level _ He) | | exact (e0_sym _ He) | exact (e0_biv _ He)].
    constructor; [exact (em_inv_w_of _ (IRelCall.eb_core _ (e0_core _ He))) | exact (IRelCall.eb_q _ (e0_core _ He))]. }
  destruct (st_deflate_stored_l0g_w 15 8 s t pre_out pre_in flush (sti_to_g _ _ _ _ Si) Hrp W0)
    as (E1 & D & P & F & R & Srt & W & Fd).
  assert (Ec : RtDeflate14.d_cfg (snd (RtDeflate14.deflate_stored flush t)) = RtDeflate14.d_cfg t) by exact
    (RtParamsFacts.cf_stored flush t).
  assert (L : 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s
    flush))).
  { pose proof D as (Gr & _). destruct Gr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
    rewrite Glb, Ec, (cf_lit_bufsize _ (si_cfg _ _ _ _ Si)). lia. }
  split; [exact E1|]. split; [exact D|]. split; [exact P|]. split; [exact F|]. split; [exact R|].
  split.
  { destruct Srt as (_ & Srt). split; [rewrite Ec; exact (si_cfg _ _ _ _ Si) | exact Srt]. }
  split; [|exact Fd].
  exact (em_core_b0_of_w _ L W).
Qed.

(** M4's statement (Z_NO_FLUSH / Z_FINISH), kept for its callers. *)
(** M4's statement (Z_NO_FLUSH / Z_FINISH), kept for its callers. *)
Theorem st_deflate_stored_l0_w : forall w m s t pre_out pre_in flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  (sti_g w m) s t pre_out pre_in -> rp t -> em_core_b0_w s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = fst (RtDeflate14.deflate_stored flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) (snd (RtDeflate14.deflate_stored flush t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ fr t (snd (RtDeflate14.deflate_stored flush t)) /\ rp (snd (RtDeflate14.deflate_stored flush t))
  /\ (sti_rt_w w m) (snd (RtDeflate14.deflate_stored flush t))
  /\ em_core_b0_w (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ (fst (RtDeflate14.deflate_stored flush t) = RtDeflate14.FinishDone -> ubsan_halts.Z.DeflateState.ds_pending (fst
    (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = 0).
Proof. intros w m s t pre_out pre_in flush _. exact ((st_deflate_stored_l0g_w w m) s t pre_out pre_in flush). Qed.
(* Corollary of the general lemma above. *)
Theorem st_deflate_stored_l0 : forall s t pre_out pre_in flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  sti s t pre_out pre_in -> rp t -> em_core_b0 s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = fst (RtDeflate14.deflate_stored flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) (snd (RtDeflate14.deflate_stored flush t)) pre_out
    pre_in
  /\ post_ok (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ fr t (snd (RtDeflate14.deflate_stored flush t)) /\ rp (snd (RtDeflate14.deflate_stored flush t))
  /\ sti_rt (snd (RtDeflate14.deflate_stored flush t))
  /\ em_core_b0 (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s flush))
  /\ (fst (RtDeflate14.deflate_stored flush t) = RtDeflate14.FinishDone -> ubsan_halts.Z.DeflateState.ds_pending (fst
    (ubsan_halts.Z.DeflateBlk.deflate_stored s flush)) = 0).
Proof.
  intros s t pre_out pre_in flush _. exact (st_deflate_stored_l0g s t pre_out pre_in flush).
Qed.
