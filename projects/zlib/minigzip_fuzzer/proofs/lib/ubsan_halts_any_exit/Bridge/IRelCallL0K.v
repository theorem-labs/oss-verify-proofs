(** * Bridge.IRelCallL0K — J2-M4 at level 0, L5: the kit between [mt0_inv] / [em_core_b0] and deflate_stored's pair.

    - [mt0_rp]: [mt0_inv t] gives DStRt0's progress facts [rp t];
    - [sti_entry0]: the stored pair's invariant [DStKit.sti] at a level-0 dispatch (queue drained);
    - [mt0_of]: [mt0_inv] back after the call, from the fields the call never writes ([DStRt0.fr]), the progress facts
      and [sti]'s RT half ([DStoredL0.sti_rt]).

    pc-inflate, 2026-11-03 (J2-M4 level 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelCall IRelCallL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DStKit DStRt0 DStoredL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MLz.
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
Lemma idle_facts : forall t, mt0_inv t ->
  cfg_facts (RD.d_cfg t) /\ (RD.d_wrap t = 1 \/ RD.d_wrap t = 2) /\ rb_ok t /\ RD.ls_windowsize (RD.d_ls t) = 65536
  /\ 0 <= RD.ls_insert (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t)
  /\ RD.ls_strstart (RD.d_ls t) <= 65536
  /\ RD.ls_blockstart (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t)
  /\ 0 <= RD.ls_highwater (RD.d_ls t) <= 65536
  /\ RD.ls_strstart (RD.d_ls t) <= RC.zlen (RD.zs_done (RD.d_strm t))
  /\ RC.zlen (RD.zs_done (RD.d_strm t)) + RC.zlen (RD.zs_in (RD.d_strm t)) < 2 ^ 32
  /\ (forall i, 0 <= i < 65536 -> 0 <= RD.ls_window (RD.d_ls t) i < 256).
Proof.
  intros t [L A I C B N].
  pose proof (m_cfg_facts _ I) as Hc. change (cfg_facts (RD.d_cfg t)) in Hc.
  destruct I as [Lv Cfg Wr Rb Ms Fa Sw Win Ma Ml Bs Hw Slid Inl Pend].
  destruct Ms as [Hch Hws Hmd Hwz Hstr Hlk Hrm Hins Hwm Hhm].
  revert Wr Rb Win Bs Hw Slid Inl Hwz Hstr Hlk Hrm Hins. idle_cbn. intros Wr Rb Win Bs Hw Slid Inl Hwz Hstr Hlk Hrm Hins.
  pose proof (cf_w_size _ Hc) as Cws. change (RC.dg_w_size (RD.d_cfg t) = 32768) in Cws.
  destruct Slid as (slid & S0 & Sd & _ & _ & _).
  split; [exact Hc|]. split; [exact Wr|]. split; [exact Rb|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact Bs|]. split; [exact Hw|]. split; [lia|]. split; [exact Inl | exact Win].
Qed.

Lemma mt0_rp : forall t, mt0_inv t -> rp t.
Proof.
  intros t H. pose proof H as [L A I C B N].
  destruct (idle_facts t H) as (_ & _ & _ & Hwz & Hins & Hss & _ & Hhw & _).
  split; [exact C|]. split; [exact Hins|]. split; lia.
Qed.

Theorem sti_entry0 : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s ->
  DS.ds_pending s = 0 -> sti s t pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel H0 He Hp.
  pose proof H0 as [L A I C B N].
  destruct (idle_facts t H0) as (Hc & _ & Hrb & Hwz & Hins & Hss & Hbs & _ & Hdone & Hinl & Hwin).
  pose proof (cf_w_size _ Hc) as Cws. rewrite Cws in N.
  destruct He as [_ [[C0 _] (Q1 & Q2 & Q3 & Q4)] Sy0 Bv0].
  constructor; try assumption; try lia.
  - exact (Q4 Hp).
  - exact (ec_aout _ C0).
  - exact (ec_tout _ C0).
  - exact (ec_room _ C0).
Qed.

Theorem mt0_of : forall t t', mt0_inv t -> fr t t' -> rp t' -> sti_rt t' -> mt0_inv t'.
Proof.
  intros t t' H0 (Fc & Fw & Fh & Fp & Fl & Fz & Fma & Fml & Fpl) (Ch & I' & Hw' & S')
    (Hc' & Hrb' & Hwz' & Hbs' & Hss' & Hd' & Hin' & Hwin' & Hins').
  pose proof H0 as [L A I C B N Ma0 Ml0 Pl0].
  pose proof (cf_w_size _ Hc') as Cws'.
  destruct I as [Lv Cfg Wr Rb Ms Fa Sw Win Ma Ml Bs Hw Slid Inl Pend Stg].
  destruct Ms as [Hch Hws Hmd Hwz Hstr Hlk Hrm Hins Hwm Hhm Hwp].
  revert Lv Cfg Wr Hws Hmd Hwz Hlk Hwm Hhm Stg Hwp. idle_cbn. intros Lv Cfg Wr Hws Hmd Hwz Hlk Hwm Hhm Stg Hwp.
  constructor.
  - rewrite Fc. exact L.
  - rewrite Fl. exact A.
  - constructor; idle_cbn.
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
    + exact Hin'.
    + intros E. unfold RC.MIN_MATCH in E. lia.
    + rewrite Fc. exact Stg.
  - exact Ch.
  - exact (proj1 Hbs').
  - rewrite Cws'. exact (proj2 Hins').
  - rewrite Fma. exact Ma0.
  - rewrite Fml. exact Ml0.
  - rewrite Fpl. exact Pl0.
Qed.
