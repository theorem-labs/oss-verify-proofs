(** * Bridge.IRelCallCS — J2-M4 (c), the slow (lazy) loop: [em_core_b] on every exit (            , 2026-11-02;
      WIP)

    [DMatch.MLazy4.m_slow_B] / [MLazy5.m_slow_step] / [MLazy6]'s loop, tail and [m_deflate_slow] with one more fact:
    the state at each [LRet] / [Some bs] exit is in [IRelCall.em_core_b], whatever room is left.  The originals are
    untouched; these lemmas restate only what is new. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields IRelCall IRelCallC
  IRelCallCF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DEmitIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2
  MFast4 MFast6 MFast7 MLazy1 MLazy3 MLazy4 MLazy5 MLazy6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require MFill2 MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** A strstart / lookahead store keeps [em_core_b] (neither is a field em_core reads). *)
Lemma em_core_b_ss_la : forall u a b, em_core_b u -> em_core_b (DS.set_lookahead (DS.set_strstart u a) b).
Proof.
  intros u a b [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.

Lemma m_slow_B_b : forall s2 p0 po pi,
  dst_rel s2 (RD.setD_ls (RK.ds_l2 p0) p0) po pi -> em_inv s2 -> mt_inv p0 ->
  RD.ls_matchavail (RK.ds_l2 p0) <> 0 ->
  em_core_b (s5_slow_B_state s2).
Proof.
  intros s2 p0 po pi Hd1 He1 Hm Hma2.
  pose proof (mt_ma p0 Hm) as Hma0. pose proof (mt_ws p0 Hm) as Hws.
  destruct (rt_ds_l2_facts p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  set (l2 := RK.ds_l2 p0) in *.
  assert (Hss1 : 1 <= RD.ls_strstart l2) by (rewrite Fss; destruct Hma0 as [M|[M1 M2]]; [rewrite Fma in Hma2; lia | exact M2]).
  pose proof (RK.mi_room _ (mt_ms p0 Hm)) as Hrm. pose proof (RK.mi_look _ (mt_ms p0 Hm)) as Hlk.
  rewrite Hws in Hrm.
  pose proof Hd1 as (_ & Hl1 & _).
  pose proof (lzr_ss _ _ Hl1) as Ess. pose proof (lzr_win _ _ Hl1) as Hrw.
  cbn [RD.d_ls RD.setD_ls] in Ess, Hrw. rewrite Fws, Hws in Hrw.
  assert (Ew : arr_get (DS.ds_window s2) (DS.ds_strstart s2 - 1) = RD.ls_window l2 (RD.ls_strstart l2 - 1))
    by (rewrite Ess; apply Hrw; rewrite Fss in *; lia).
  unfold s5_slow_B_state. cbv zeta.
  rewrite Ew.
  destruct (pair_tr_tally_lit s2 (RD.setD_ls l2 p0) po pi (RD.ls_window l2 (RD.ls_strstart l2 - 1)) Hd1 He1)
    as (T1 & T2 & T3 & T4).
  cbn [RD.d_cfg RD.d_ts RD.setD_ls] in T1, T2, T3, T4.
  destruct (STr.tr_tally_lit s2 (RD.ls_window l2 (RD.ls_strstart l2 - 1))) as [st bf] eqn:ET.
  destruct (RT.tr_tally_lit (RD.ls_window l2 (RD.ls_strstart l2 - 1)) (RC.dg_sym_end (RD.d_cfg p0)) (RD.d_ts p0))
    as [bf' ts'] eqn:ER.
  cbn [fst snd] in T1, T2, T3, T4 |- *. subst bf'.
  destruct bf.
  - assert (Hfb : fb_lz (RD.setD_ts ts' (RD.setD_ls l2 p0))).
    { apply (fb_lz_frame p0); [exact (m_fb_lz p0 Hm) | reflexivity | | | | |]; cbn [RD.d_ls RD.setD_ls RD.setD_ts];
        assumption. }
    exact (em_core_b_ss_la _ _ _ (br_flush_block_only_b st _ po pi 0 T1 T3 Hfb ltac:(lia))).
  - exact (em_core_b_ss_la _ _ _ (em_core_b_of st (T4 eq_refl))).
Qed.

Theorem m_slow_step_b : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  match SBlk.deflate_slow_body s flush with (s', SBlk.LRet _) => em_core_b s' | _ => True end.
Proof.
  intros s t po pi flush Hd Hm He Hlev.
  destruct (m_early s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E4 & E5 & E6).
  cbv zeta in E1, E2, E3, E4, E5, E6.
  pose proof (RK.ms_ds_step flush t (mt_ms t Hm) (mt_slow t Hm ltac:(lia))) as [Rs1 Rs2].
  rewrite m_s5_slow_body_shape. unfold RD.ds_step in *. change Base.Z_NO_FLUSH with 0 in *.
  set (p0 := RD.ds_fill t) in *.
  assert (Ecfg : RD.d_cfg p0 = RD.d_cfg t) by (subst p0; apply ds_fill_cfg).
  destruct (s5_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [exact I | exact I |].
    exact (em_core_b_of s' E3).
  - destruct E6 as (C1 & C2 & Hla1). rewrite C1, C2 in *. rewrite m_rt_ds_body_shape in *.
    assert (Hlev' : 4 <= RC.dg_level (RD.d_cfg p0) <= 9) by (rewrite Ecfg; exact Hlev).
    destruct (m_slow_l2 s' p0 po pi E1 E2 E4 ltac:(lia)) as [L1 L2].
    pose proof (m_lz_step s' (s5_slow_l2 s') p0 (RK.ds_l2 p0) po pi E1 L2 L1) as Hd1.
    assert (He1 : em_inv (s5_slow_l2 s')) by (exact (em_inv_frame s' _ (MFill2.m_em_of_nonlz _ _ L2) E3)).
    set (s2 := s5_slow_l2 s') in *.
    pose proof Hd1 as (_ & Hl1 & _).
    pose proof (lzr_pl _ _ Hl1) as Epl. pose proof (lzr_ml _ _ Hl1) as Eml. pose proof (lzr_ma _ _ Hl1) as Ema.
    cbn [RD.d_ls RD.setD_ls] in Epl, Eml, Ema.
    unfold s5_slow_emit in *. cbv zeta in *. cbn [RD.d_ls RD.setD_ls] in *.
    rewrite Epl, Eml, Ema. change DS.MIN_MATCH with RC.MIN_MATCH.
    destruct ((RC.MIN_MATCH <=? RD.ls_prevlen (RK.ds_l2 p0))
              && (RD.ls_matchlen (RK.ds_l2 p0) <=? RD.ls_prevlen (RK.ds_l2 p0))) eqn:EA.
    + (* branch A: a flush leaves the flush pair's state *)
      apply andb_prop in EA as [EA1 EA2]. apply Z.leb_le in EA1, EA2.
      destruct (m_slow_A s2 p0 po pi Hd1 He1 E2 Hlev' Hla1 EA1 EA2) as (X1 & X2 & X3 & X4).
      pose proof (rt_slow_A_facts p0 E2 ltac:(lia) Hla1 EA1 EA2) as Tf.
      destruct (s5_slow_A s2) as [s3 bf] eqn:ES.
      destruct (rt_slow_A (RD.setD_ls (RK.ds_l2 p0) p0)) as [bf' t3] eqn:ER.
      cbn [fst snd] in X1, X2, X3, X4, Tf |- *. subst bf'.
      unfold s5_flush_step.
      destruct bf; [|exact I].
      pose proof (pair_flush_block_b s3 t3 po pi 0 X2 X3 (fb_lz_of_tf p0 t3 E2 Tf) ltac:(lia)) as B.
      destruct (SBlk.flush_block s3 0) as [s4 r5] eqn:EF5. cbn [fst] in B.
      destruct r5 as [bs|]; [exact B | exact I].
    + destruct (Z.eqb_spec (RD.ls_matchavail (RK.ds_l2 p0)) 0) as [E0|Hma2]; cbn [negb] in *.
      * exact I.
      * unfold s5_slow_B. cbv zeta.
        destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm (s5_slow_B_state s2))) 0); [|exact I].
        exact (m_slow_B_b s2 p0 po pi Hd1 He1 E2 Hma2).
Qed.

Theorem m_slow_loop_b : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match SBlk.deflate_slow_loop n s flush with (s', Some _) => em_core_b s' | _ => True end.
Proof.
  induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hlev Hn Hmm;
    pose proof (msr_nonneg t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof (m_slow_step s t po pi flush Hd Hm He Hlev) as Hs.
  pose proof (m_slow_step_b s t po pi flush Hd Hm He Hlev) as Hb.
  cbn [SBlk.deflate_slow_loop].
  destruct (SBlk.deflate_slow_body s flush) as [s' [| |bs]];
    destruct (RD.ds_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply (IH m s' t' po pi flush); try assumption; [rewrite H5; exact Hlev | lia | lia].
  - exact I.
  - exact Hb.
Qed.

Theorem m_deflate_slow_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  em_core_b (fst (SBlk.deflate_slow s flush)).
Proof.
  intros s t po pi flush Hd Hm He Hlev.
  pose proof (msr_nonneg t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (SBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold SBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RD.ds_fuel t)) by (unfold RD.ds_fuel, msr; lia).
  pose proof (m_slow_loop _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HL.
  pose proof (m_slow_loop_b _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HB.
  unfold SBlk.deflate_slow.
  destruct (SBlk.deflate_slow_loop (SBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RD.ds_loop (RD.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel] in HL; try contradiction.
  - exact HB.
  - destruct HL as (H1 & H2 & H3).
    destruct (m_tail_lit s1 t1 po pi H1 H2 H3) as (J1 & J2 & J3).
    pose proof J1 as (_ & Hl & _).
    pose proof (RK.mi_str _ (mt_ms _ J2)) as Hst.
    assert (Hr : 0 <= (if Z.ltb (RD.ls_strstart (RD.d_ls (rt_tail_lit t1))) (RC.MIN_MATCH - 1)
                       then RD.ls_strstart (RD.d_ls (rt_tail_lit t1)) else RC.MIN_MATCH - 1)
                 <= RD.ls_strstart (RD.d_ls (rt_tail_lit t1))).
    { unfold RC.MIN_MATCH. destruct (Z.ltb_spec (RD.ls_strstart (RD.d_ls (rt_tail_lit t1))) (3 - 1)); lia. }
    assert (Hv : (if Z.ltb (DS.ds_strstart (s5_tail_lit s1)) (DS.MIN_MATCH - 1)
                  then DS.ds_strstart (s5_tail_lit s1) else DS.MIN_MATCH - 1)
                 = (if Z.ltb (RD.ls_strstart (RD.d_ls (rt_tail_lit t1))) (RC.MIN_MATCH - 1)
                    then RD.ls_strstart (RD.d_ls (rt_tail_lit t1)) else RC.MIN_MATCH - 1))
      by (rewrite (lzr_ss _ _ Hl); reflexivity).
    destruct (m_tail_insert_core _ _ po pi _ _ J1 J2 J3 Hv Hr) as (K1 & K2 & K3).
    exact (m_tail_core_b _ _ po pi flush K1 K2 K3).
Qed.
