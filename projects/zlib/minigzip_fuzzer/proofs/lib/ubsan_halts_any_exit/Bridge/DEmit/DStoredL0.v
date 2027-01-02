(** * Bridge.DEmit.DStoredL0 — J2-M4 at level 0, L5: deflate_stored's pair at Z_NO_FLUSH / Z_FINISH with what RT
    keeps besides the relation.

    [st_deflate_stored_l0] is [DStoredG.st_deflate_stored_g] plus, on RT's side: the fields a level-0 call never
    writes ([DStRt0.fr]), the progress facts ([DStRt0.rp]: chains against strstart by [matches], insert, high_water),
    and [sti]'s RT half at the end ([sti_rt]; [sti] itself does not hold after a last block that left bytes in the
    queue).  The proof walks DStoredG's / DStTailG's seams once more, with DStRt0's step lemmas beside the pair
    lemmas.

    pc-inflate, 2026-11-03 (J2-M4 level 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState Trees DeflateLz DeflateBlk
  RefDeflStored5 RefDeflStored6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits BrFlush.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelCallL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush DTrStored DZHeader
  DStKit DStTrip DStWin DStTail DStTripG DStTailG DStRt0 DSt5L0 DStEm0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module S6l := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflStored6.
Module S5l := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflStored5.

(* ------------------------------------------------------------------------- *)
(* 1.  sti's RT half                                                         *)
(* ------------------------------------------------------------------------- *)

Definition sti_rt (t : RD.DSt) : Prop :=
  cfg_facts (RD.d_cfg t) /\ rb_ok t /\ RD.ls_windowsize (RD.d_ls t) = 65536
  /\ 0 <= RD.ls_blockstart (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t) /\ RD.ls_strstart (RD.d_ls t) <= 65536
  /\ RD.ls_strstart (RD.d_ls t) <= RC.zlen (RD.zs_done (RD.d_strm t))
  /\ RC.zlen (RD.zs_done (RD.d_strm t)) + RC.zlen (RD.zs_in (RD.d_strm t)) < 2 ^ 32
  /\ (forall i, 0 <= i < 65536 -> 0 <= RD.ls_window (RD.d_ls t) i < 256)
  /\ 0 <= RD.ls_insert (RD.d_ls t) <= 32768.

Lemma sti_sti_rt : forall s t pre_out pre_in, sti s t pre_out pre_in -> sti_rt t.
Proof.
  intros s t pre_out pre_in [_ _ _ _ _ _ _ _ Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  unfold sti_rt. split; [exact Hc|]. split; [exact Hrb|]. split; [exact Hwsz|]. split; [exact Hbs|].
  split; [exact Hss|]. split; [exact Hdone|]. split; [exact Hinl|]. split; [exact Hwin | exact Hins].
Qed.

(** The last block from the window moves block_start by at most what the window holds. *)
Lemma rt_final_sti_rt : forall g flush t, sti_rt t -> 0 <= ZBitsOut.bw_valid (RT.ts_bw (RD.d_ts t)) <= 7 ->
  RC.dg_pending_buf_size g = 65536 -> sti_rt (snd (rt_tail_final_g g flush t)).
Proof.
  intros g flush t Hs Hbv Hpbs. pose proof Hs as (Hc & Hrb & Hwsz & Hbs & Hss & Hdone & Hinl & Hwin & Hins).
  unfold rt_tail_final_g. cbv zeta. rewrite Hpbs.
  pose proof (hb_range _ Hbv) as HB.
  change (Z.shiftr (ZBitsOut.bw_valid (RT.ts_bw (RD.d_ts t)) + 42) 3) with (hb (ZBitsOut.bw_valid (RT.ts_bw (RD.d_ts t)))).
  set (h := hb (ZBitsOut.bw_valid (RT.ts_bw (RD.d_ts t)))) in *.
  replace (RD.zmin (65536 - h) RD.MAX_STORED) with (65536 - h)
    by (unfold RD.zmin, RD.MAX_STORED; destruct (Z.ltb_spec 65535 (65536 - h)); lia).
  match goal with |- context [if ?c then _ else (RD.NeedMore, t)] => destruct c end.
  2: { cbn [snd]. exact Hs. }
  cbn [snd].
  match goal with |- context [RD.flush_pending ?x] =>
    destruct (rt_flush_pending_frame x) as (F1 & _ & _ & F4 & F5 & F6 & F7 & F8 & _) end.
  unfold sti_rt. rewrite F1, F5, F7, F6.
  cbn [RD.d_cfg RD.d_ls RD.d_strm RD.d_wrap RD.setD_ts RD.setD_ls RD.setL_blockstart RD.ls_windowsize
       RD.ls_blockstart RD.ls_strstart RD.ls_window RD.ls_insert].
  assert (Hlen : 0 <= RD.zmin (RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t)) (65536 - h)
                 <= RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t)).
  { unfold RD.zmin.
    destruct (Z.ltb_spec (65536 - h) (RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t))); lia. }
  split; [exact Hc|]. split.
  { apply (rb_ok_frame t); [rewrite F4; reflexivity | exact F6 | exact F8 | exact Hrb]. }
  split; [exact Hwsz|]. split; [lia|]. split; [exact Hss|]. split; [exact Hdone|]. split; [exact Hinl|].
  split; [exact Hwin | exact Hins].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The pair with RT's extra facts, any flush (J2-M6 piece C: deflateParams' internal Z_BLOCK call takes the
       block_done exit when the input is used up at a block boundary)                                          *)
(* ------------------------------------------------------------------------- *)

(** RT's tail at any flush: the block_done exit, else the slide / refill / last block (RT's own flush constants,
    so that the test matches [RD.dst_tail]'s text). *)
Definition rt_bd_cond (flush : Z) (t : RD.DSt) : bool :=
  negb (Z.eqb flush OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Base.Z_NO_FLUSH)
  && negb (Z.eqb flush OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Base.Z_FINISH)
  && (Z.eqb (RC.zlen (RD.zs_in (RD.d_strm t))) 0)
  && (Z.eqb (RD.ls_strstart (RD.d_ls t)) (RD.ls_blockstart (RD.d_ls t))).

Lemma rt_tail_bd : forall g s3 flush, rt_bd_cond flush s3 = true -> RD.dst_tail flush g s3 = (RD.BlockDone, s3).
Proof. intros g s3 flush E. unfold rt_bd_cond in E. unfold RD.dst_tail. rewrite E. reflexivity. Qed.

Lemma rt_tail_eq_g2 : forall g s3 flush, rt_bd_cond flush s3 = false ->
  RD.dst_tail flush g s3
  = rt_tail_final_g g flush (RD.dst_highwater (rt_t_fill g (fst (rt_t_slide g s3)) (snd (rt_t_slide g s3)))).
Proof.
  intros g s3 flush E. unfold rt_bd_cond in E.
  unfold RD.dst_tail. rewrite E. unfold rt_tail_final_g, rt_t_fill, rt_t_slide, RD.dst_highwater. reflexivity.
Qed.

(** S5's block_done test reads the same four values. *)
Lemma bd_cond_eq : forall s t pre_out pre_in flush, sti s t pre_out pre_in ->
  negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH)
  && (DS.cs_avail_in (DS.ds_strm s) =? 0) && (DS.ds_strstart s =? DS.ds_block_start s)
  = rt_bd_cond flush t.
Proof.
  intros s t pre_out pre_in flush H.
  destruct (rel_view _ _ _ _ (si_rel _ _ _ _ H) (si_cfg _ _ _ _ H))
    as (_ & _ & _ & _ & _ & Ess & Ebs & _ & Eai & _).
  unfold rt_bd_cond. rewrite Eai, Ess, Ebs. reflexivity.
Qed.

Theorem st_deflate_stored_l0g : forall s t pre_out pre_in flush,
  sti s t pre_out pre_in -> rp t -> em_core_b0 s ->
  bs_of (snd (DB.deflate_stored s flush)) = fst (RD.deflate_stored flush t)
  /\ dst_rel (fst (DB.deflate_stored s flush)) (snd (RD.deflate_stored flush t)) pre_out pre_in
  /\ post_ok (fst (DB.deflate_stored s flush))
  /\ fr t (snd (RD.deflate_stored flush t)) /\ rp (snd (RD.deflate_stored flush t))
  /\ sti_rt (snd (RD.deflate_stored flush t))
  /\ em_core_b0 (fst (DB.deflate_stored s flush))
  /\ (fst (RD.deflate_stored flush t) = RD.FinishDone -> DS.ds_pending (fst (DB.deflate_stored s flush)) = 0).
Proof.
  intros s t pre_out pre_in flush Si Hr He.
  assert (Q0 : q5 s s).
  { split; [reflexivity|]. destruct He as [_ [[C0 _] _] _ _].
    split; [exact (ec_pbb _ C0) | exact (ec_bib _ C0)]. }
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct (rel_view _ _ _ _ Hrel Hc) as (Ews & Epbs & _ & _ & _ & _ & _ & _ & Eai & Eao & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel) as D0.
  pose proof Hrel as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
  destruct Hst as (Hni & Hai & _).
  pose proof (cf_w_size _ Hc) as Cws. pose proof (cf_pbs _ Hc) as Cpbs.
  rewrite S6l.deflate_stored_eq1.
  unfold RD.deflate_stored. cbv zeta.
  replace (wrap32 (DB.MIN (DS.ds_pending_buf_size s - 5) (DS.ds_w_size s))) with 32768
    by (rewrite Epbs, Ews; reflexivity).
  rewrite Cpbs, Cws. change (RD.zmin (65536 - 5) 32768) with 32768.
  pose proof (st_loop_g (Z.to_nat (DS.cs_avail_out (DS.ds_strm s) + 1))
                (Z.to_nat (RD.zs_availout (RD.d_strm t) / 5) + 3) s t pre_out pre_in 32768 flush Si
                ltac:(lia) ltac:(rewrite <- Eao; lia)) as L.
  pose proof (rt_loop_same (Z.to_nat (RD.zs_availout (RD.d_strm t) / 5) + 3) flush 32768 t) as LS.
  pose proof (q5_loop (Z.to_nat (DS.cs_avail_out (DS.ds_strm s) + 1)) s s flush 32768 Q0) as QL.
  cbv zeta in L. revert L LS QL.
  destruct (DB.deflate_stored_loop (Z.to_nat (DS.cs_avail_out (DS.ds_strm s) + 1)) s flush 32768)
    as [s1 last].
  destruct (RD.dst_loop (Z.to_nat (RD.zs_availout (RD.d_strm t) / 5) + 3) flush 32768 t) as [last0 t1].
  cbn [fst snd]. intros (L1 & L2 & L3 & L4 & L5 & L6) LS QL. subst last0.
  rewrite S6l.post_loop_eq.
  pose proof (si_rel _ _ _ _ L2) as Hrel1.
  destruct (rel_view _ _ _ _ Hrel1 (si_cfg _ _ _ _ L2)) as (_ & _ & _ & _ & _ & _ & _ & _ & Eai1 & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel1) as D1.
  assert (Z1 : 0 <= RC.zlen (RD.zs_done (RD.d_strm t))) by (unfold RC.zlen; lia).
  assert (Z2 : 0 <= RC.zlen (RD.zs_in (RD.d_strm t1))) by (unfold RC.zlen; lia).
  assert (Z3 : 0 <= RC.zlen pre_in) by (unfold RC.zlen; lia).
  rewrite (wrap32_id (DS.cs_avail_in (DS.ds_strm s) - DS.cs_avail_in (DS.ds_strm s1))) by lia.
  rewrite Eai, Eai1.
  pose proof (pair_wupd s1 t1 pre_out pre_in
                (RC.zlen (RD.zs_in (RD.d_strm t)) - RC.zlen (RD.zs_in (RD.d_strm t1))) (RD.d_cfg t)
                L2 Cws ltac:(lia) ltac:(lia)) as W.
  pose proof (pair_hw _ _ _ _ W) as H.
  (* RT: the loop, the window update, high_water *)
  pose proof (same_rp _ _ LS Hr) as R1. pose proof (same_fr _ _ LS) as F1.
  assert (Ec1 : RD.d_cfg t1 = RD.d_cfg t) by (destruct F1 as (E & _); exact E).
  destruct (rt_wupd_rp (RD.d_cfg t) (RC.zlen (RD.zs_in (RD.d_strm t)) - RC.zlen (RD.zs_in (RD.d_strm t1))) t1
              Ec1 R1 Cws (si_wsz _ _ _ _ L2) ltac:(lia)) as (FW & RW).
  destruct (rt_hw_rp _ RW) as (FH & RH).
  pose proof (fr_trans _ _ _ F1 (fr_trans _ _ _ FW FH)) as F3.
  pose proof (q5_hw _ _ (q5_wupd _ _ (RC.zlen (RD.zs_in (RD.d_strm t)) - RC.zlen (RD.zs_in (RD.d_strm t1))) QL))
    as Q3.
  revert H FH RH F3 Q3.
  generalize (RD.dst_highwater
                (RD.dst_win_update (RD.d_cfg t) (RC.zlen (RD.zs_in (RD.d_strm t)) - RC.zlen (RD.zs_in (RD.d_strm t1)))
                   t1)) as t3.
  generalize (S5l.hw_st (S6l.st_wupd s1 (RC.zlen (RD.zs_in (RD.d_strm t)) - RC.zlen (RD.zs_in (RD.d_strm t1)))))
    as s3.
  intros s3 t3 H FH RH F3 Q3.
  assert (Ec3 : RD.d_cfg t3 = RD.d_cfg t) by (destruct F3 as (E & _); exact E).
  destruct (Z.eqb_spec last 0) as [E0|E0].
  2:{ rewrite S6l.post_hw_eq.
      replace (negb (last =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact E0).
      cbn [fst snd bs_of].
      split; [reflexivity|]. split; [exact (si_rel _ _ _ _ H)|]. split; [exact (sti_post_ok _ _ _ _ H)|].
      split; [exact F3|]. split; [exact RH|]. split; [exact (sti_sti_rt _ _ _ _ H)|].
      destruct (rel_view _ _ _ _ (si_rel _ _ _ _ H) (si_cfg _ _ _ _ H)) as (_ & _ & Epl3 & _).
      split; [| intros _; exact (si_pend _ _ _ _ H)].
      apply (em_core_b0_of s s3 He Q3 (si_biv _ _ _ _ H)).
      all: pose proof (si_pend _ _ _ _ H); pose proof (si_pout _ _ _ _ H); pose proof (si_tout _ _ _ _ H);
           pose proof (si_aout _ _ _ _ H); pose proof (si_room _ _ _ _ H); lia. }
  subst last. cbn [negb Z.eqb].
  (* the tail, at DStTailG's seams; first the block_done exit (a flush other than Z_NO_FLUSH / Z_FINISH, the input
     used up, strstart = block_start) *)
  rewrite S6l.post_hw_eq. cbn [negb Z.eqb].
  rewrite (bd_cond_eq s3 t3 pre_out pre_in flush H).
  destruct (rt_bd_cond flush t3) eqn:Ebd.
  { rewrite (rt_tail_bd (RD.d_cfg t) t3 flush Ebd).
    cbn [fst snd bs_of].
    split; [reflexivity|]. split; [exact (si_rel _ _ _ _ H)|]. split; [exact (sti_post_ok _ _ _ _ H)|].
    split; [exact F3|]. split; [exact RH|]. split; [exact (sti_sti_rt _ _ _ _ H)|].
    destruct (rel_view _ _ _ _ (si_rel _ _ _ _ H) (si_cfg _ _ _ _ H)) as (_ & _ & Epl3 & _).
    split; [| intros E; discriminate E].
    apply (em_core_b0_of s s3 He Q3 (si_biv _ _ _ _ H)).
    all: pose proof (si_pend _ _ _ _ H); pose proof (si_pout _ _ _ _ H); pose proof (si_tout _ _ _ _ H);
         pose proof (si_aout _ _ _ _ H); pose proof (si_room _ _ _ _ H); lia. }
  rewrite (rt_tail_eq_g2 (RD.d_cfg t) t3 flush Ebd).
  destruct (pair_t_slide s3 t3 pre_out pre_in (RD.d_cfg t) H Hc) as (S4 & H4e & H4s).
  destruct (rt_slide_rp (RD.d_cfg t) t3 Ec3 RH Cws (si_wsz _ _ _ _ H) (proj2 (si_bs _ _ _ _ H))) as (FS & RS).
  pose proof (q5_slide3 _ _ (wrap32 (DS.ds_window_size s3 - DS.ds_strstart s3)) Q3) as Q4.
  revert S4 H4e FS RS Q4.
  destruct (S6l.st_slide3 s3 (wrap32 (DS.ds_window_size s3 - DS.ds_strstart s3))) as [s4 h4].
  cbn [fst snd]. intros S4 H4e FS RS Q4.
  rewrite S6l.post_slide_eq. subst h4.
  pose proof (si_ss _ _ _ _ S4) as Hss4.
  pose proof (pair_t_fill s4 (fst (rt_t_slide (RD.d_cfg t) t3)) pre_out pre_in (RD.d_cfg t)
                (snd (rt_t_slide (RD.d_cfg t) t3)) S4 Hc ltac:(lia) ltac:(lia)) as S5'.
  pose proof (fr_trans _ _ _ F3 FS) as F4.
  assert (Ec4 : RD.d_cfg (fst (rt_t_slide (RD.d_cfg t) t3)) = RD.d_cfg t) by (destruct F4 as (E & _); exact E).
  destruct (rt_fill_rp (RD.d_cfg t) (fst (rt_t_slide (RD.d_cfg t) t3)) (snd (rt_t_slide (RD.d_cfg t) t3))
              Ec4 RS Cws ltac:(lia) ltac:(rewrite (si_wsz _ _ _ _ S4); lia)) as (FF & RF).
  pose proof (pair_hw _ _ _ _ S5') as S6.
  destruct (rt_hw_rp _ RF) as (FH2 & RH2).
  pose proof (fr_trans _ _ _ F4 (fr_trans _ _ _ FF FH2)) as F6.
  destruct (pair_final_g _ _ _ _ (RD.d_cfg t) flush S6 Hc) as (P1 & P2 & P3).
  pose proof (rt_final_same (RD.d_cfg t) flush
                (RD.dst_highwater (rt_t_fill (RD.d_cfg t) (fst (rt_t_slide (RD.d_cfg t) t3))
                                    (snd (rt_t_slide (RD.d_cfg t) t3))))) as FS7.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split; [exact (fr_trans _ _ _ F6 (same_fr _ _ FS7))|].
  split; [exact (same_rp _ _ FS7 RH2)|].
  destruct (rel_view _ _ _ _ (si_rel _ _ _ _ S6) (si_cfg _ _ _ _ S6))
    as (Ews6 & Epbs6 & _ & _ & _ & Ess6 & Ebs6 & _ & _ & _ & _ & _ & _ & _ & Ebv6).
  split.
  { apply rt_final_sti_rt; [exact (sti_sti_rt _ _ _ _ S6) | | exact (cf_pbs _ Hc)].
    rewrite <- Ebv6. exact (si_biv _ _ _ _ S6). }
  (* S5: q5 through the slide, the refill, high_water and the last block, then em_core_b0 *)
  pose proof (q5_hw _ _ (q5_fillw _ _ (S5l.fmin (snd (rt_t_slide (RD.d_cfg t) t3))
                                         (DS.cs_avail_in (DS.ds_strm s4))) Q4)) as Q6.
  pose proof (si_bs _ _ _ _ S6) as Bs6. pose proof (si_ss _ _ _ _ S6) as Ss6.
  rewrite <- Ebs6, <- Ess6 in Bs6. rewrite <- Ess6 in Ss6.
  pose proof (si_biv _ _ _ _ S6) as Bv6. pose proof (hb_range _ Bv6) as HB6.
  assert (Eth6 : S5l.t_have (S5l.hw_st (S6l.st_fillw s4 (S5l.fmin (snd (rt_t_slide (RD.d_cfg t) t3))
                                                          (DS.cs_avail_in (DS.ds_strm s4)))))
                 = 65536 - hb (DS.ds_bi_valid (S5l.hw_st (S6l.st_fillw s4 (S5l.fmin (snd (rt_t_slide (RD.d_cfg t) t3))
                                                          (DS.cs_avail_in (DS.ds_strm s4))))))).
  { unfold S5l.t_have, DB.MIN, DS.MAX_STORED. rewrite Epbs6.
    match goal with |- context [Z.shiftr (?b + 42) 3] => change (Z.shiftr (b + 42) 3) with (hb b) end.
    match goal with |- context [hb ?b] => destruct (Z.ltb_spec 65535 (65536 - hb b)); lia end. }
  pose proof (q5_final _ _ flush _ Q6 Eth6 ltac:(lia) Bs6 ltac:(lia)
                (fun j Hj => s5_win_bytes _ _ _ _ S6 j ltac:(lia))) as QF.
  destruct (post5_final _ _ _ _ flush S6) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & _).
  split; [exact (em_core_b0_of s _ He QF B1 B2 B3 B4 B5 B6 B7 B8)|].
  intros E. exfalso. exact (rt_final_nfd _ _ _ E).
Qed.

(** M4's statement (Z_NO_FLUSH / Z_FINISH), kept for its callers. *)
Theorem st_deflate_stored_l0 : forall s t pre_out pre_in flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  sti s t pre_out pre_in -> rp t -> em_core_b0 s ->
  bs_of (snd (DB.deflate_stored s flush)) = fst (RD.deflate_stored flush t)
  /\ dst_rel (fst (DB.deflate_stored s flush)) (snd (RD.deflate_stored flush t)) pre_out pre_in
  /\ post_ok (fst (DB.deflate_stored s flush))
  /\ fr t (snd (RD.deflate_stored flush t)) /\ rp (snd (RD.deflate_stored flush t))
  /\ sti_rt (snd (RD.deflate_stored flush t))
  /\ em_core_b0 (fst (DB.deflate_stored s flush))
  /\ (fst (RD.deflate_stored flush t) = RD.FinishDone -> DS.ds_pending (fst (DB.deflate_stored s flush)) = 0).
Proof. intros s t pre_out pre_in flush _. exact (st_deflate_stored_l0g s t pre_out pre_in flush). Qed.
