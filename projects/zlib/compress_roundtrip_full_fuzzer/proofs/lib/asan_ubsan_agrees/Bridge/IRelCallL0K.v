(** * Bridge.IRelCallL0K — J2-M4 at level 0, L5: the kit between [mt0_inv] / [em_core_b0] and deflate_stored's pair.

    - [mt0_rp]: [mt0_inv t] gives DStRt0's progress facts [rp t];
    - [sti_entry0]: the stored pair's invariant [DStKit.sti] at a level-0 dispatch (queue drained);
    - [mt0_of]: [mt0_inv] back after the call, from the fields the call never writes ([DStRt0.fr]), the progress facts
      and [sti]'s RT half ([DStoredL0.sti_rt]).

    pc-inflate,            (J2-M4 level 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require Import DMatchDefsG MChainW MFill1 MFill2 MFill3 MFill4 MLm2 MLm3 MFast1 MFast2 MFast3 MFast4 MFast5 MFast6 MFast7 MLazy1 MLazy2 MLazy3 MLazy4 MLazy5 MLazy6 MHuff MRle DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG BrTopDefs DStTrip DStTripG DStWin DStTail DStTailG DStored DStoredIface DStEm0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge Require Import IRelCallCF IRelCallE IRelCallCH IRelCallCS IRelCallH IRelCallB IRelCallF IRelCallD IRelCallHG IRelCallT IRelCallR2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge Require Import B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge Require Import IRelArr IRelDefl IRelCall IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DEmit Require Import DEmitDefs DStKit DStRt0 DStoredL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require Import DMatchDefs MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Ltac idle_cbn :=
  unfold rt_idle; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_ts RD.d_strm RD.setD_ls RD.setL_head RD.setL_prev
                       RD.setL_matchstart RD.setL_matchavail RD.setL_prevmatch RD.setL_matchlen RD.setL_prevlen
                       RD.ls_head RD.ls_prev RD.ls_matchstart RD.ls_matchavail RD.ls_prevmatch RD.ls_matchlen
                       RD.ls_prevlen RD.ls_window RD.ls_insh RD.ls_blockstart RD.ls_strstart RD.ls_lookahead
                       RD.ls_insert RD.ls_highwater RD.ls_windowsize].

(** What [mt_inv (rt_idle t)] says about [t]'s own fields. *)
(** What [mt_inv_g w m (rt_idle t)] says about [t]'s own fields. *)
Lemma idle_facts_g : forall w m t, mt0_inv_g w m t ->
  cfg_facts_g w m (RD.d_cfg t) /\ 0 <= RD.d_wrap t <= 2 /\ rb_ok t /\ RD.ls_windowsize (RD.d_ls t) = (2 * 2 ^ w)
  /\ 0 <= RD.ls_insert (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t)
  /\ RD.ls_strstart (RD.d_ls t) <= (2 * 2 ^ w)
  /\ RD.ls_blockstart (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t)
  /\ 0 <= RD.ls_highwater (RD.d_ls t) <= (2 * 2 ^ w)
  /\ RD.ls_strstart (RD.d_ls t) <= RC.zlen (RD.zs_done (RD.d_strm t))
  /\ RC.zlen (RD.zs_in (RD.d_strm t)) + 2 ^ 16 < 2 ^ 32
  /\ (forall i, 0 <= i < (2 * 2 ^ w) -> 0 <= RD.ls_window (RD.d_ls t) i < 256).
Proof.
  intros w m t [L A I C B N].
  pose proof ((m_cfg_facts_g w m) _ I) as Hc. change (cfg_facts_g w m (RD.d_cfg t)) in Hc.
  destruct I as [Geo Lv Cfg Wr Rb Ms Fa Sw Win Ma Ml Bs Hw Slid Inl Pend].
  destruct Ms as [Hch Hws Hmd Hwz Hstr Hlk Hrm Hins Hwm Hhm].
  revert Wr Rb Win Bs Hw Slid Inl Hwz Hstr Hlk Hrm Hins. idle_cbn. intros Wr Rb Win Bs Hw Slid Inl Hwz Hstr Hlk Hrm Hins.
  pose proof ((cfg_w_size _ _) _ Hc) as Cws. change (RC.dg_w_size (RD.d_cfg t) = (2 ^ w)) in Cws.
  destruct Slid as (slid & S0 & Sd & _ & _ & _).
  split; [exact Hc|]. split; [exact Wr|]. split; [exact Rb|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact Bs|]. split; [exact Hw|]. split; [lia|]. split; [exact (proj2 Inl) | exact Win].
Qed.
(* Corollary of the general lemma above. *)
Lemma idle_facts : forall t, mt0_inv t ->
  cfg_facts (RD.d_cfg t) /\ (RD.d_wrap t = 1 \/ RD.d_wrap t = 2) /\ rb_ok t /\ RD.ls_windowsize (RD.d_ls t) = 65536
  /\ 0 <= RD.ls_insert (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t)
  /\ RD.ls_strstart (RD.d_ls t) <= 65536
  /\ RD.ls_blockstart (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t)
  /\ 0 <= RD.ls_highwater (RD.d_ls t) <= 65536
  /\ RD.ls_strstart (RD.d_ls t) <= RC.zlen (RD.zs_done (RD.d_strm t))
  /\ RC.zlen (RD.zs_in (RD.d_strm t)) + 2 ^ 16 < 2 ^ 32
  /\ (forall i, 0 <= i < 65536 -> 0 <= RD.ls_window (RD.d_ls t) i < 256).
Proof.
  intros t H.
  destruct (k3_cfg_of_mt _ (m0_idle _ H)) as (Hc & _).
  change (RD.d_cfg (rt_idle t)) with (RD.d_cfg t) in Hc.
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
  change (RD.d_wrap (rt_idle t)) with (RD.d_wrap t) in W.
  destruct (idle_facts_g 15 8 t (mt0_inv_to_g t H)) as (_ & _ & R).
  split; [exact Hc|]. split; [exact W|]. exact R.
Qed.

Lemma mt0_rp_g : forall w m t, mt0_inv_g w m t -> rp t.
Proof.
  intros w m t H. pose proof H as [L A I C B N].
  destruct ((idle_facts_g w m) t H) as (_ & _ & _ & Hwz & Hins & Hss & _ & Hhw & _).
  split; [exact C|]. split; [exact Hins|]. split; lia.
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

Lemma mt0_rp : forall t, mt0_inv t -> rp t.
Proof.
  intros. first [ eapply (mt0_rp_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (mt0_rp_g 15 8); via_g_close ].
Qed.

Theorem sti_entry0_g : forall w m s t pre_out pre_in, dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s ->
  DS.ds_pending s = 0 -> (sti_g w m) s t pre_out pre_in.
Proof.
  intros w m s t pre_out pre_in Hrel H0 He Hp.
  pose proof H0 as [L A I C B N].
  destruct ((idle_facts_g w m) t H0) as (Hc & _ & Hrb & Hwz & Hins & Hss & Hbs & _ & Hdone & Hinl & Hwin).
  pose proof ((cfg_w_size _ _) _ Hc) as Cws. rewrite Cws in N.
  destruct He as [_ [[C0 _] (Q1 & Q2 & Q3 & Q4)] Sy0 Bv0].
  constructor; try assumption; try lia.
  - exact (Q4 Hp).
  - exact (ecw_aout _ C0).
  - exact (ecw_tout _ C0).
  - exact (ecw_room _ C0).
Qed.
(* Corollary of the general lemma above. *)
Theorem sti_entry0 : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s ->
  DS.ds_pending s = 0 -> sti s t pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel H0 He Hp.
  destruct (k3_cfg_of_mt _ (m0_idle _ H0)) as (Hc & _).
  change (RD.d_cfg (rt_idle t)) with (RD.d_cfg t) in Hc.
  destruct (sti_entry0_g 15 8 s t pre_out pre_in Hrel (mt0_inv_to_g t H0) (em_core_b0_to_w s He) Hp).
  constructor; assumption.
Qed.

Theorem mt0_of_g : forall w m t t', mt0_inv_g w m t -> fr t t' -> rp t' -> (sti_rt_w w m) t' -> mt0_inv_g w m t'.
Proof.
  intros w m t t' H0 (Fc & Fw & Fh & Fp & Fl & Fz & Fma & Fml & Fpl) (Ch & I' & Hw' & S')
    (Hc' & Hrb' & Hwz' & Hbs' & Hss' & Hd' & Hin' & Hwin' & Hins' & Hsym').
  pose proof H0 as [L A I C B N Ma0 Ml0 Pl0].
  pose proof ((cfg_w_size _ _) _ Hc') as Cws'.
  destruct I as [Geo Lv Cfg Wr Rb Ms Fa Sw Win Ma Ml Bs Hw Slid Inl Pend Stg].
  destruct Ms as [Hch Hws Hmd Hwz Hstr Hlk Hrm Hins Hwm Hhm Hwp].
  revert Lv Cfg Wr Hws Hmd Hwz Hlk Hwm Hhm Stg Hwp. idle_cbn. intros Lv Cfg Wr Hws Hmd Hwz Hlk Hwm Hhm Stg Hwp.
  constructor.
  - rewrite Fc. exact L.
  - rewrite Fl. exact A.
  - constructor; idle_cbn.
    + exact Geo.
    + rewrite Fc. exact Lv.
    + rewrite Fc, Fw. exact Cfg.
    + rewrite Fw. exact Wr.
    + exact Hrb'.
    + constructor; idle_cbn; rewrite ?Fc, ?Fz, ?Fl.
      * (* option A's chain form: head all NIL, the empty slot set *)
        unfold RMs.ms_chain_ok. idle_cbn. split.
        -- intros i _. split; [unfold RD.NIL; lia | left; reflexivity].
        -- exists (fun _ => False). split; [intros i _; left; reflexivity | intros q []].
      * exact Hws.
      * exact Hmd.
      * exact Hwz.
      * lia.
      * exact Hlk.
      * lia.
      * exact I'.
      * exact Hwm.
      * exact Hhm.
      * exact Hwp.
    + intros _. unfold RMs.ms_fast_inv. idle_cbn. unfold RC.MIN_MATCH. lia.
    + intros E. rewrite Fc in E. lia.
    + exact Hwin'.
    + left. reflexivity.
    + unfold RC.MIN_MATCH. lia.
    + exact (proj2 Hbs').
    + rewrite Hwz' in Hw'. exact Hw'.
    + exists (RC.zlen (RD.zs_done (RD.d_strm t')) - RD.ls_strstart (RD.d_ls t')).
      rewrite Fl, A. repeat split; lia.
    + (* B4: level 0 tallies nothing (sti_rt_w's symbol count 0) and keeps its block inside the window *)
      split; [| exact Hin'].
      unfold blk_ok. idle_cbn. cbn [RD.d_ts RD.setD_ls]. change (2 ^ 15) with 32768 in *. lia.
    + intros E. unfold RC.MIN_MATCH in E. lia.
    + rewrite Fc. exact Stg.
  - exact Ch.
  - exact (proj1 Hbs').
  - rewrite Cws'. exact (proj2 Hins').
  - rewrite Fma. exact Ma0.
  - rewrite Fml. exact Ml0.
  - rewrite Fpl. exact Pl0.
Qed.
(* Corollary of the general lemma above. *)
Theorem mt0_of : forall t t', mt0_inv t -> fr t t' -> rp t' -> sti_rt t' -> mt0_inv t'.
Proof.
  intros t t' H0 Hfr Hrp S.
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H0))) as W.
  change (RD.d_wrap (rt_idle t)) with (RD.d_wrap t) in W.
  assert (Sw : sti_rt_w 15 8 t').
  { destruct S as (Hc & R). split; [apply cfg_facts_to_g; exact Hc | exact R]. }
  apply (mt0_inv_of_g _ (mt0_of_g 15 8 t t' (mt0_inv_to_g t H0) Hfr Hrp Sw)).
  destruct Hfr as (_ & Fw & _). rewrite Fw. lia.
Qed.
