(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallL0K — J2-M4 at level 0, L5: the kit between [mt0_inv] / [em_core_b0] and deflate_stored's pair.

    - [mt0_rp]: [mt0_inv t] gives DStRt0's progress facts [rp t];
    - [sti_entry0]: the stored pair's invariant [DStKit.sti] at a level-0 dispatch (queue drained);
    - [mt0_of]: [mt0_inv] back after the call, from the fields the call never writes ([DStRt0.fr]), the progress facts
      and [sti]'s RT half ([DStoredL0.sti_rt]).

    pc-inflate,            (J2-M4 level 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3
  Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5
  Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2
  Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5 Core.Bridge.DMatch.MLazy6
  Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.BrTopDefs Core.Bridge.DEmit.DStTrip
  Core.Bridge.DEmit.DStTripG Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStTailG
  Core.Bridge.DEmit.DStored Core.Bridge.DEmit.DStoredIface Core.Bridge.DEmit.DStEm0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallE Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallH Core.Bridge.IRelCallB
  Core.Bridge.IRelCallF Core.Bridge.IRelCallD Core.Bridge.IRelCallHG Core.Bridge.IRelCallT Core.Bridge.IRelCallR2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.DStKit Core.Bridge.DEmit.DStRt0 Core.Bridge.DEmit.DStoredL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Ltac idle_cbn :=
  unfold rt_idle; cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.d_strm
    RtDeflate14.setD_ls RtDeflate14.setL_head RtDeflate14.setL_prev
                       RtDeflate14.setL_matchstart RtDeflate14.setL_matchavail RtDeflate14.setL_prevmatch
                         RtDeflate14.setL_matchlen RtDeflate14.setL_prevlen
                       RtDeflate14.ls_head RtDeflate14.ls_prev RtDeflate14.ls_matchstart RtDeflate14.ls_matchavail
                         RtDeflate14.ls_prevmatch RtDeflate14.ls_matchlen
                       RtDeflate14.ls_prevlen RtDeflate14.ls_window RtDeflate14.ls_insh RtDeflate14.ls_blockstart
                         RtDeflate14.ls_strstart RtDeflate14.ls_lookahead
                       RtDeflate14.ls_insert RtDeflate14.ls_highwater RtDeflate14.ls_windowsize].

(** What [mt_inv (rt_idle t)] says about [t]'s own fields. *)
(** What [mt_inv_g w m (rt_idle t)] says about [t]'s own fields. *)
Lemma idle_facts_g : forall w m t, mt0_inv_g w m t ->
  cfg_facts_g w m (RtDeflate14.d_cfg t) /\ 0 <= RtDeflate14.d_wrap t <= 2 /\ rb_ok t /\ RtDeflate14.ls_windowsize
    (RtDeflate14.d_ls t) = (2 * 2 ^ w)
  /\ 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= (2 * 2 ^ w)
  /\ RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ 0 <= RtDeflate14.ls_highwater (RtDeflate14.d_ls t) <= (2 * 2 ^ w)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32
  /\ (forall i, 0 <= i < (2 * 2 ^ w) -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256).
Proof.
  intros w m t [L A I C B N].
  pose proof ((m_cfg_facts_g w m) _ I) as Hc. change (cfg_facts_g w m (RtDeflate14.d_cfg t)) in Hc.
  destruct I as [Geo Lv Cfg Wr Rb Ms Fa Sw Win Ma Ml Bs Hw Slid Inl Pend].
  destruct Ms as [Hch Hws Hmd Hwz Hstr Hlk Hrm Hins Hwm Hhm].
  revert Wr Rb Win Bs Hw Slid Inl Hwz Hstr Hlk Hrm Hins. idle_cbn. intros Wr Rb Win Bs Hw Slid Inl Hwz Hstr Hlk Hrm Hins.
  pose proof ((cfg_w_size _ _) _ Hc) as Cws. change (Chunk.dg_w_size (RtDeflate14.d_cfg t) = (2 ^ w)) in Cws.
  destruct Slid as (slid & S0 & Sd & _ & _ & _).
  split; [exact Hc|]. split; [exact Wr|]. split; [exact Rb|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact Bs|]. split; [exact Hw|]. split; [lia|]. split; [exact (proj2 Inl) | exact Win].
Qed.
(* Corollary of the general lemma above. *)
Lemma idle_facts : forall t, mt0_inv t ->
  cfg_facts (RtDeflate14.d_cfg t) /\ (RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2) /\ rb_ok t /\
    RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536
  /\ 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= 65536
  /\ RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ 0 <= RtDeflate14.ls_highwater (RtDeflate14.d_ls t) <= 65536
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32
  /\ (forall i, 0 <= i < 65536 -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256).
Proof.
  intros t H.
  destruct (k3_cfg_of_mt _ (m0_idle _ H)) as (Hc & _).
  change (RtDeflate14.d_cfg (rt_idle t)) with (RtDeflate14.d_cfg t) in Hc.
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W.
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
  ubsan_halts.Z.DeflateState.ds_pending s = 0 -> (sti_g w m) s t pre_out pre_in.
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
  ubsan_halts.Z.DeflateState.ds_pending s = 0 -> sti s t pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel H0 He Hp.
  destruct (k3_cfg_of_mt _ (m0_idle _ H0)) as (Hc & _).
  change (RtDeflate14.d_cfg (rt_idle t)) with (RtDeflate14.d_cfg t) in Hc.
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
        unfold MsDefs.ms_chain_ok. idle_cbn. split.
        -- intros i _. split; [unfold RtDeflate14.NIL; lia | left; reflexivity].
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
    + intros _. unfold MsDefs.ms_fast_inv. idle_cbn. unfold Chunk.MIN_MATCH. lia.
    + intros E. rewrite Fc in E. lia.
    + exact Hwin'.
    + left. reflexivity.
    + unfold Chunk.MIN_MATCH. lia.
    + exact (proj2 Hbs').
    + rewrite Hwz' in Hw'. exact Hw'.
    + exists (Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t')) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t')).
      rewrite Fl, A. repeat split; lia.
    + (* B4: level 0 tallies nothing (sti_rt_w's symbol count 0) and keeps its block inside the window *)
      split; [| exact Hin'].
      unfold blk_ok. idle_cbn. cbn [RtDeflate14.d_ts RtDeflate14.setD_ls]. change (2 ^ 15) with 32768 in *. lia.
    + intros E. unfold Chunk.MIN_MATCH in E. lia.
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
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W.
  assert (Sw : sti_rt_w 15 8 t').
  { destruct S as (Hc & R). split; [apply cfg_facts_to_g; exact Hc | exact R]. }
  apply (mt0_inv_of_g _ (mt0_of_g 15 8 t t' (mt0_inv_to_g t H0) Hfr Hrp Sw)).
  destruct Hfr as (_ & Fw & _). rewrite Fw. lia.
Qed.
