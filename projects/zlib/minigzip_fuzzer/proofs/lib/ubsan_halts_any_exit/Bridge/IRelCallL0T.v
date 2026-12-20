(** * Bridge.IRelCallL0T — J2-M4 at level 0, L6 part 2: deflate()'s top function at level 0, and r3's (b)
      (pc-inflate, 2026-11-03)

    The level-0 siblings of IRelCallD.br_blocks_g and IRelCallT's m4b_body / m4b_call_l19 / m4b_body_fin /
    m4b_call_fin, on [mt0_inv] / [fin0_inv] and [em_core_b0]:
    - [br_dispatch0]: the dispatch at level 0 is deflate_stored on both sides (DStoredL0, IRelCallL0K);
    - [br_blocks_l0]: the block driver after the header states, with the trailer arms (IRelCallL0H.m4_trailer0);
    - [m4b_body_l0], [m4b_call_mt0], [m4b_call_fin0]: the body and the call from either level-0 form;
    - [m4b_call_l0 : M4b_call_l0], hence [m4b_call_r3 : M4b_call_r3] with             's r2 at levels 1-9. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrFlush IRelCall IRelCallC
  IRelCallE IRelCallH IRelCallB IRelCallF IRelCallT IRelCallR2 IRelCallL0 IRelCallL0K IRelCallL0H.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush BrTopDefs DZHeader DStKit
  DStRt0 DStoredL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require BrDeflate BrDeflateGz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The dispatch at level 0                                               *)
(* ------------------------------------------------------------------------- *)

Theorem br_dispatch0 : forall s t pre_out pre_in flush, (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s -> DS.ds_pending s = 0 ->
  bs_of (snd (SDfl.run_compress_func s flush)) = fst (RD.dispatch flush t)
  /\ dst_rel (fst (SDfl.run_compress_func s flush)) (snd (RD.dispatch flush t)) pre_out pre_in
  /\ mt0_inv (snd (RD.dispatch flush t))
  /\ em_core_b0 (fst (SDfl.run_compress_func s flush))
  /\ (fst (RD.dispatch flush t) = RD.FinishDone -> DS.ds_pending (fst (SDfl.run_compress_func s flush)) = 0).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel H0 He Hp.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
  pose proof (m0_level _ H0) as L0.
  unfold SDfl.run_compress_func, RD.dispatch. rewrite Hlev, L0. change (Z.eqb 0 0) with true. cbv iota.
  pose proof (sti_entry0 s t pre_out pre_in Hrel H0 He Hp) as Si.
  destruct (st_deflate_stored_l0 s t pre_out pre_in flush Hfl Si (mt0_rp t H0) He)
    as (A & B & C & D & E & F & G & K).
  split; [exact A|]. split; [exact B|]. split; [exact (mt0_of t _ H0 D E F)|]. split; [exact G | exact K].
Qed.

Lemma rt_dispatch_bs0 : forall t, mt0_inv t ->
  fst (RD.dispatch Base.Z_NO_FLUSH t) = RD.NeedMore /\ fst (RD.dispatch Base.Z_FINISH t) <> RD.BlockDone.
Proof.
  intros t H0. unfold RD.dispatch. rewrite (m0_level _ H0). change (Z.eqb 0 0) with true. cbv iota.
  split; [apply rt_stored_bs0 | apply rt_stored_bs4].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The block driver at level 0                                           *)
(* ------------------------------------------------------------------------- *)

Theorem br_blocks_l0 : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s -> DS.ds_pending s = 0 ->
  exists code t', RD.deflate_run flush t = RD.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (s5_tail s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel H0 He Hp.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  pose proof (mt_wrap _ (m0_idle _ H0)) as Hw1. change (RD.d_wrap t = 1 \/ RD.d_wrap t = 2) in Hw1.
  (* wrap 2 (env81): the trailer test reads `wrap <= 0`, false for wrap 1 or 2 *)
  assert (Hwl : (RD.d_wrap t <=? 0) = false) by (destruct Hw1 as [E|E]; rewrite E; reflexivity).
  assert (Hwl5 : (DS.ds_wrap s <=? 0) = false) by (rewrite Hwrap; exact Hwl).
  unfold s5_tail, SDfl.deflate_blocks, RD.deflate_run.
  destruct Hfl as [-> | ->].
  - (* Z_NO_FLUSH *)
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Hao Hai].
    assert (Hla : DS.ds_lookahead s = RD.ls_lookahead (RD.d_ls t)).
    { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
      destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
    rewrite <- Hai, Hla.
    change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true. change (Z.eqb Z_NO_FLUSH Base.Z_NO_FLUSH) with true.
    cbn [negb andb]. rewrite !orb_false_r.
    destruct (negb (Chunk.zlen (RD.zs_in (RD.d_strm t)) =? 0) || negb (RD.ls_lookahead (RD.d_ls t) =? 0)) eqn:Ec.
    + cbv beta iota.
      pose proof (br_dispatch0 s t pre_out pre_in Z_NO_FLUSH (or_introl eq_refl) Hrel H0 He Hp)
        as (Hbs & Hrel1 & Hmt1 & Hb1 & _).
      destruct (rt_dispatch_bs0 t H0) as [D0 _]. change Base.Z_NO_FLUSH with Z_NO_FLUSH in D0.
      destruct (SDfl.run_compress_func s Z_NO_FLUSH) as [s1 bst] eqn:Er.
      destruct (RD.dispatch Z_NO_FLUSH t) as [bs sa] eqn:Ed.
      cbn [fst snd] in Hbs, Hrel1, Hmt1, Hb1, D0. rewrite D0 in Hbs |- *.
      destruct bst; cbn [bs_of] in Hbs; try discriminate Hbs.
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
      rewrite Ha1.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm s1)) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [left; exact (mt0_set_lastflush sa (-1) Hmt1) | exact (e0_set_last_flush s1 (-1) Hb1)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel1|]. split; [left; exact Hmt1 | exact Hb1].
    + cbv beta iota. change (negb (Z.eqb Z_NO_FLUSH Z_FINISH)) with true.
      change (negb (Z.eqb Z_NO_FLUSH Base.Z_FINISH)) with true.
      cbv iota. exists Z_OK, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
      split; [left; exact H0 | exact He].
  - (* Z_FINISH *)
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Hao Hai].
    assert (Hla : DS.ds_lookahead s = RD.ls_lookahead (RD.d_ls t)).
    { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
      destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
    rewrite <- Hai, Hla, <- Hstat.
    change (Z.eqb Z_FINISH Z_NO_FLUSH) with false. change (Z.eqb Z_FINISH Base.Z_NO_FLUSH) with false.
    change (DS.ds_status s =? RD.FINISH_STATE) with (DS.ds_status s =? DS.FINISH_STATE).
    cbn [negb andb].
    destruct (negb (Chunk.zlen (RD.zs_in (RD.d_strm t)) =? 0) || negb (RD.ls_lookahead (RD.d_ls t) =? 0)
              || negb (DS.ds_status s =? DS.FINISH_STATE)) eqn:Ec.
    2:{ cbv beta iota.
      apply orb_false_iff in Ec. destruct Ec as [Ec Est]. apply orb_false_iff in Ec. destruct Ec as [_ Ela].
      apply negb_false_iff, Z.eqb_eq in Ela. apply negb_false_iff, Z.eqb_eq in Est.
      change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. change (negb (Z.eqb Z_FINISH Base.Z_FINISH)) with false.
      cbv iota. rewrite Hwl5, Hwl. cbv iota.
      destruct (m4_trailer0 s t pre_out pre_in Hrel H0 He Hp ltac:(rewrite <- Hstat; exact Est))
        as (c & t' & E1 & E2 & E3 & E4 & E5).
      exists c, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [right; exact E4 | exact E5]. }
    cbv beta iota.
    pose proof (br_dispatch0 s t pre_out pre_in Z_FINISH (or_intror eq_refl) Hrel H0 He Hp)
      as (Hbs & Hrel1 & Hmt1 & Hb1 & Hfd).
    destruct (rt_dispatch_bs0 t H0) as [_ D4]. change (RD.dispatch Base.Z_FINISH t) with (RD.dispatch Z_FINISH t) in D4.
    destruct (SDfl.run_compress_func s Z_FINISH) as [s1 bst] eqn:Er.
    destruct (RD.dispatch Z_FINISH t) as [bs sa] eqn:Ed.
    cbn [fst snd] in Hbs, Hrel1, Hmt1, Hb1, Hfd, D4.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    destruct bst; cbn [bs_of] in Hbs; rewrite <- Hbs in D4, Ed, Hfd |- *.
    + (* need_more *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      rewrite Ha1.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm s1)) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [left; exact (mt0_set_lastflush sa (-1) Hmt1) | exact (e0_set_last_flush s1 (-1) Hb1)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel1|]. split; [left; exact Hmt1 | exact Hb1].
    + exfalso. exact (D4 eq_refl).
    + (* finish_started *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      pose proof (dst_rel_set_status s1 sa pre_out pre_in DS.FINISH_STATE RD.FINISH_STATE eq_refl Hrel1) as Hrel2.
      pose proof (mt0_set_status sa RD.FINISH_STATE Hmt1) as Hmt2.
      pose proof (e0_set_status s1 DS.FINISH_STATE Hb1) as Hb2.
      assert (Ea : RD.zs_availout (RD.d_strm (RD.setD_status RD.FINISH_STATE sa))
                   = DS.cs_avail_out (DS.ds_strm (DS.set_status s1 DS.FINISH_STATE))) by exact Ha1.
      rewrite Ea.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm (DS.set_status s1 DS.FINISH_STATE))) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel2)|].
        split; [left; exact (mt0_set_lastflush _ (-1) Hmt2) | exact (e0_set_last_flush _ (-1) Hb2)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel2|]. split; [left; exact Hmt2 | exact Hb2].
    + (* finish_done: FINISH_STATE, then the trailer *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      pose proof (Hfd eq_refl) as Hp1.
      pose proof (dst_rel_set_status s1 sa pre_out pre_in DS.FINISH_STATE RD.FINISH_STATE eq_refl Hrel1) as Hrel2.
      pose proof (mt0_set_status sa RD.FINISH_STATE Hmt1) as Hmt2.
      pose proof (e0_set_status s1 DS.FINISH_STATE Hb1) as Hb2.
      pose proof (mt_wrap _ (m0_idle _ Hmt1)) as Hw1a. change (RD.d_wrap sa = 1 \/ RD.d_wrap sa = 2) in Hw1a.
      destruct (dst_rel_geom _ _ _ _ Hrel1) as (_ & _ & Hwrap1 & _).
      assert (Ewr : (RD.d_wrap (RD.setD_status RD.FINISH_STATE sa) <=? 0) = false)
        by (change (RD.d_wrap sa <=? 0 = false); destruct Hw1a as [E|E]; rewrite E; reflexivity).
      assert (Ew5 : (DS.ds_wrap (DS.set_status s1 DS.FINISH_STATE) <=? 0) = false)
        by (change (DS.ds_wrap s1 <=? 0 = false); rewrite Hwrap1; exact Ewr).
      change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. change (negb (Z.eqb Z_FINISH Base.Z_FINISH)) with false.
      cbv iota.
      rewrite Ew5, Ewr. cbv iota.
      destruct (m4_trailer0 _ _ pre_out pre_in Hrel2 Hmt2 Hb2 Hp1 eq_refl) as (c & t' & E1 & E2 & E3 & E4 & E5).
      exists c, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [right; exact E4 | exact E5].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The body at level 0                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma rt_hdr_matches : forall t,
  RT.ts_matches (RD.d_ts (RD.flush_pending (RD.zlib_header t))) = RT.ts_matches (RD.d_ts t).
Proof.
  intros t.
  destruct (rt_flush_pending_frame (RD.zlib_header t))
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F22).
  rewrite F22. unfold RD.zlib_header. cbv zeta.
  destruct (negb (RD.ls_strstart (RD.d_ls t) =? 0)); reflexivity.
Qed.

Lemma rt_gzhdr_matches : forall t,
  RT.ts_matches (RD.d_ts (RD.flush_pending (RD.gzip_header t))) = RT.ts_matches (RD.d_ts t).
Proof.
  intros t.
  destruct (rt_flush_pending_frame (RD.gzip_header t))
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F22).
  rewrite F22. unfold RD.gzip_header. cbv zeta. reflexivity.
Qed.

Lemma m4b_body_l0 : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s -> DS.ds_pending s = 0 ->
  (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
  exists code t', RD.deflate_body flush t = RD.DfRet code t'
    /\ snd (s5_body s flush) = code
    /\ dst_rel (fst (s5_body s flush)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (s5_body s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel H0 He Hp Hst.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  pose proof (mt_wrap _ (m0_idle _ H0)) as Hw1. change (RD.d_wrap t = 1 \/ RD.d_wrap t = 2) in Hw1.
  (* wrap 2 (env81): the INIT_STATE test reads `wrap = 0`, false for wrap 1 or 2 *)
  assert (Hwe : (RD.d_wrap t =? 0) = false) by (destruct Hw1 as [E|E]; rewrite E; reflexivity).
  assert (Hwe5 : (DS.ds_wrap s =? 0) = false) by (rewrite Hwrap; exact Hwe).
  unfold s5_body, RD.deflate_body.
  rewrite Hai, <- Hstat, Hwe5, Hwe.
  change RD.FINISH_STATE with DS.FINISH_STATE. change RD.INIT_STATE with DS.INIT_STATE.
  change RD.GZIP_STATE with DS.GZIP_STATE.
  rewrite !andb_false_r.
  destruct (Z.eqb (DS.ds_status s) DS.FINISH_STATE && negb (Z.eqb (DS.cs_avail_in (DS.ds_strm s)) 0)) eqn:Ef.
  { exists Z_BUF_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact H0 | exact (e0_msg _ _ He)]. }
  cbv beta iota zeta.
  rewrite <- Hstat.
  destruct Hst as [Ei|[Eb|[Efs|Egz]]].
  4:{ (* GZIP_STATE (statement r3, wrap 2; the gzhead = Z_NULL arm, the only one either model has): the gzip header,
         then the block driver if it all went out *)
    rewrite Egz. change (Z.eqb DS.GZIP_STATE DS.INIT_STATE) with false. cbv beta iota zeta.
    rewrite Egz. change (Z.eqb DS.GZIP_STATE DS.GZIP_STATE) with true. cbv beta iota zeta.
    pose proof (pair_gzip_header_l0 s t pre_out pre_in Hrel He Hp) as Hh. cbv zeta in Hh.
    destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflateGz.rt_gzhdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof (mt0_inv_frame t (RD.flush_pending (RD.gzip_header t)) F1 F2 F3 F4 F5 F6 (rt_gzhdr_matches t) H0)
      as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (RC.zlen (ZBitsOut.bw_out (RT.ts_bw (RD.d_ts (RD.flush_pending (RD.gzip_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (SDfl.deflate_gzip_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact (mt0_set_lastflush _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RD.flush_pending (RD.gzip_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      exact (br_blocks_l0 s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 Hb2 Enz). }
  - (* INIT_STATE: the zlib header, then the block driver if it all went out *)
    rewrite Ei. change (Z.eqb DS.INIT_STATE DS.INIT_STATE) with true. cbv beta iota zeta.
    pose proof (pair_zlib_header_l0 s t pre_out pre_in Hrel He Hp) as Hh. cbv zeta in Hh.
    destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflate.rt_hdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof (mt0_inv_frame t (RD.flush_pending (RD.zlib_header t)) F1 F2 F3 F4 F5 F6 (rt_hdr_matches t) H0)
      as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (RC.zlen (ZBitsOut.bw_out (RT.ts_bw (RD.d_ts (RD.flush_pending (RD.zlib_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (SDfl.deflate_zlib_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact (mt0_set_lastflush _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RD.flush_pending (RD.zlib_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      assert (Hbusy : DS.ds_status s2 = DS.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E. apply rt_hdr_status. }
      rewrite Hbusy. change (Z.eqb DS.BUSY_STATE DS.GZIP_STATE) with false. cbv beta iota.
      exact (br_blocks_l0 s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 Hb2 Enz).
  - rewrite Eb. change (Z.eqb DS.BUSY_STATE DS.INIT_STATE) with false. cbv beta iota zeta.
    rewrite Eb. change (Z.eqb DS.BUSY_STATE DS.GZIP_STATE) with false. cbv beta iota.
    exact (br_blocks_l0 s t pre_out pre_in flush Hfl Hrel H0 He Hp).
  - rewrite Efs. change (Z.eqb DS.FINISH_STATE DS.INIT_STATE) with false. cbv beta iota zeta.
    rewrite Efs. change (Z.eqb DS.FINISH_STATE DS.GZIP_STATE) with false. cbv beta iota.
    exact (br_blocks_l0 s t pre_out pre_in flush Hfl Hrel H0 He Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The call from mt0_inv                                                 *)
(* ------------------------------------------------------------------------- *)

Theorem m4b_call_mt0 : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s ->
  (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
  0 < DS.cs_avail_out (DS.ds_strm s) ->
  exists code t', RD.deflate flush t = RD.DfRet code t'
    /\ snd (SDfl.deflate_core s flush) = code
    /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (SDfl.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel H0 Hb Hst Hao.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hck : SDfl.deflateStateCheck s = false).
  { unfold SDfl.deflateStateCheck. destruct Hst as [E|[E|[E|E]]]; rewrite E; reflexivity. }
  rewrite (s5_core_eq s flush Hck Hfl ltac:(lia)).
  assert (Ea0 : (RD.zs_availout (RD.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (destruct Hfl as [-> | ->]; reflexivity).
  assert (E3 : Z.ltb flush 0 = false) by (destruct Hfl as [-> | ->]; reflexivity).
  unfold RD.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RD.FINISH_STATE with DS.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  destruct (Z.eqb (DS.ds_status s) DS.FINISH_STATE && negb (Z.eqb flush Z_FINISH)) eqn:Efin.
  { exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact H0 | exact (e0_msg _ _ Hb)]. }
  cbv zeta.
  pose proof (dst_rel_set_last_flush s t pre_out pre_in flush flush eq_refl Hrel) as Hrel0.
  pose proof (mt0_set_lastflush t flush H0) as Hmt0.
  pose proof (e0_set_last_flush s flush Hb) as Hb0.
  set (s0 := DS.set_last_flush s flush) in *. set (t0 := RD.setD_lastflush flush t) in *.
  rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
  destruct (negb (DS.ds_pending s0 =? 0)) eqn:Ep.
  - destruct (em_core_b0_facts s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
    pose proof (em_core_b0_fp s0 Hb0) as Hb1.
    pose proof (mt0_fp t0 Hmt0) as Hmt1.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    rewrite Ha1.
    destruct (DS.cs_avail_out (DS.ds_strm (DL.flush_pending s0)) =? 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact (mt0_set_lastflush _ (-1) Hmt1) | exact (e0_set_last_flush _ (-1) Hb1)].
    + destruct F2 as (G1 & _ & G3 & _).
      destruct (fp_facts7 s0 F3 F4 F5 F6 G1 G3 F7) as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _).
      assert (Hp1 : DS.ds_pending (DL.flush_pending s0) = 0) by exact (proj1 (P9 (proj1 (Z.eqb_neq _ _) Ez))).
      assert (Est1 : DS.ds_status (DL.flush_pending s0) = DS.ds_status s).
      { rewrite flush_pending_shape. bw6_fields. unfold s0. autorewrite with s5f_last_flush. reflexivity. }
      assert (Hst1 : DS.ds_status (DL.flush_pending s0) = DS.INIT_STATE
                     \/ DS.ds_status (DL.flush_pending s0) = DS.BUSY_STATE
                     \/ DS.ds_status (DL.flush_pending s0) = DS.FINISH_STATE
                     \/ DS.ds_status (DL.flush_pending s0) = DS.GZIP_STATE) by (rewrite Est1; exact Hst).
      exact (m4b_body_l0 _ _ pre_out pre_in flush Hfl Hrel1 Hmt1 Hb1 Hp1 Hst1).
  - apply negb_false_iff, Z.eqb_eq in Ep.
    destruct (dst_rel_avail _ _ _ _ Hrel0) as [_ Hai0].
    rewrite Hai0.
    change RD.RANK with SDfl.RANK.
    destruct ((DS.cs_avail_in (DS.ds_strm s0) =? 0) && (SDfl.RANK flush <=? SDfl.RANK (DS.ds_last_flush s))
              && negb (flush =? Z_FINISH)) eqn:Er.
    + exists Z_BUF_ERROR, t0. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (dst_rel_msg _ _ _ _ _ Hrel0)|]. split; [left; exact Hmt0 | exact (e0_msg _ _ Hb0)].
    + assert (Est0 : DS.ds_status s0 = DS.ds_status s) by (unfold s0; autorewrite with s5f_last_flush; reflexivity).
      assert (Hst0 : DS.ds_status s0 = DS.INIT_STATE \/ DS.ds_status s0 = DS.BUSY_STATE
                     \/ DS.ds_status s0 = DS.FINISH_STATE \/ DS.ds_status s0 = DS.GZIP_STATE)
        by (rewrite Est0; exact Hst).
      exact (m4b_body_l0 _ _ pre_out pre_in flush Hfl Hrel0 Hmt0 Hb0 Ep Hst0).
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  The call from fin0_inv (after the trailer)                            *)
(* ------------------------------------------------------------------------- *)

Lemma m4b_body_fin0 : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> fin0_inv t -> em_core_b0 s ->
  exists code t', RD.deflate_body Z_FINISH t = RD.DfRet code t'
    /\ snd (s5_body s Z_FINISH) = code
    /\ dst_rel (fst (s5_body s Z_FINISH)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (s5_body s Z_FINISH)).
Proof.
  intros s t pre_out pre_in Hrel Hfin He.
  pose proof Hfin as (Fw & Fst & Fla & _).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  assert (Hla : DS.ds_lookahead s = RD.ls_lookahead (RD.d_ls t)).
  { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
    destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
  assert (Hs0 : DS.ds_status s = DS.FINISH_STATE) by (rewrite Hstat; exact Fst).
  (* wrap -1 or -2 after the trailer (env81): `wrap = 0` false, `wrap <= 0` true *)
  assert (Hwe : (RD.d_wrap t =? 0) = false) by (destruct Fw as [E|E]; rewrite E; reflexivity).
  assert (Hwe5 : (DS.ds_wrap s =? 0) = false) by (rewrite Hwrap; exact Hwe).
  assert (Hwl : (RD.d_wrap t <=? 0) = true) by (destruct Fw as [E|E]; rewrite E; reflexivity).
  assert (Hwl5 : (DS.ds_wrap s <=? 0) = true) by (rewrite Hwrap; exact Hwl).
  assert (Hl0 : DS.ds_lookahead s = 0) by (rewrite Hla; exact Fla).
  assert (C1 : (DS.FINISH_STATE =? DS.FINISH_STATE) = true) by reflexivity.
  assert (C2 : (RD.FINISH_STATE =? RD.FINISH_STATE) = true) by reflexivity.
  assert (C3 : (DS.FINISH_STATE =? DS.INIT_STATE) = false) by reflexivity.
  assert (C4 : (RD.FINISH_STATE =? RD.INIT_STATE) = false) by reflexivity.
  assert (C5 : (DS.FINISH_STATE =? DS.GZIP_STATE) = false) by reflexivity.
  assert (C6 : (RD.FINISH_STATE =? RD.GZIP_STATE) = false) by reflexivity.
  assert (C7 : (-1 =? 0) = false) by reflexivity.
  assert (C8 : (0 =? 0) = true) by reflexivity.
  assert (C9 : (Z_FINISH =? Z_NO_FLUSH) = false) by reflexivity.
  assert (C10 : (Z_FINISH =? Base.Z_NO_FLUSH) = false) by reflexivity.
  assert (C11 : (Z_FINISH =? Z_FINISH) = true) by reflexivity.
  assert (C12 : (-1 <=? 0) = true) by reflexivity.
  assert (C13 : (Z_FINISH =? Base.Z_FINISH) = true) by reflexivity.
  unfold s5_body, RD.deflate_body. rewrite Hai.
  destruct (DS.cs_avail_in (DS.ds_strm s) =? 0) eqn:Ein.
  2:{ rewrite Hs0, Fst, C1, C2. cbn [andb negb]. cbv iota.
    exists Z_BUF_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|].
    split; [right; exact Hfin | exact (e0_msg _ _ He)]. }
  do 5 (rewrite ?Hs0, ?Fst, ?Hwe5, ?Hwe, ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7; cbn [andb orb negb]; cbv beta iota zeta).
  unfold s5_tail, SDfl.deflate_blocks, RD.deflate_run.
  do 5 (rewrite ?Hai, ?Ein, ?Hl0, ?Fla, ?Hs0, ?Fst, ?Hwl5, ?Hwl, ?C1, ?C2, ?C8, ?C9, ?C10, ?C11, ?C12, ?C13;
        cbn [andb orb negb]; cbv beta iota zeta).
  exists Z_STREAM_END, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
  split; [right; exact Hfin | exact He].
Qed.

Theorem m4b_call_fin0 : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> fin0_inv t -> em_core_b0 s -> 0 < DS.cs_avail_out (DS.ds_strm s) ->
  exists code t', RD.deflate flush t = RD.DfRet code t'
    /\ snd (SDfl.deflate_core s flush) = code
    /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
    /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (SDfl.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hfin Hb Hao.
  pose proof Hfin as (Fw & Fst & Fla & Fmt).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hs0 : DS.ds_status s = DS.FINISH_STATE) by (rewrite Hstat; exact Fst).
  assert (Hck : SDfl.deflateStateCheck s = false) by (unfold SDfl.deflateStateCheck; rewrite Hs0; reflexivity).
  rewrite (s5_core_eq s flush Hck Hfl ltac:(lia)).
  assert (Ea0 : (RD.zs_availout (RD.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (destruct Hfl as [-> | ->]; reflexivity).
  assert (E3 : Z.ltb flush 0 = false) by (destruct Hfl as [-> | ->]; reflexivity).
  unfold RD.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RD.FINISH_STATE with DS.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  rewrite Hs0. change (DS.FINISH_STATE =? DS.FINISH_STATE) with true.
  destruct Hfl as [-> | ->].
  - change (Z_NO_FLUSH =? Z_FINISH) with false. cbn [andb negb]. cbv iota.
    exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [right; exact Hfin | exact (e0_msg _ _ Hb)].
  - change (Z_FINISH =? Z_FINISH) with true. cbn [andb negb]. cbv iota zeta.
    pose proof (dst_rel_set_last_flush s t pre_out pre_in Z_FINISH Z_FINISH eq_refl Hrel) as Hrel0.
    pose proof (fin0_set_lastflush t Z_FINISH Hfin) as Hfin0.
    pose proof (e0_set_last_flush s Z_FINISH Hb) as Hb0.
    set (s0 := DS.set_last_flush s Z_FINISH) in *. set (t0 := RD.setD_lastflush Z_FINISH t) in *.
    rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
    destruct (negb (DS.ds_pending s0 =? 0)) eqn:Ep.
    + destruct (em_core_b0_facts s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
      pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
      pose proof (em_core_b0_fp s0 Hb0) as Hb1.
      pose proof (fin0_fp t0 Hfin0) as Hfin1.
      destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
      rewrite Ha1.
      destruct (DS.cs_avail_out (DS.ds_strm (DL.flush_pending s0)) =? 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [right; exact (fin0_set_lastflush _ (-1) Hfin1) | exact (e0_set_last_flush _ (-1) Hb1)].
      * exact (m4b_body_fin0 _ _ pre_out pre_in Hrel1 Hfin1 Hb1).
    + rewrite !andb_false_r. cbv iota.
      exact (m4b_body_fin0 _ _ pre_out pre_in Hrel0 Hfin0 Hb0).
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  M4b at level 0, and r3's (b)                                          *)
(* ------------------------------------------------------------------------- *)

Theorem m4b_call_l0 : M4b_call_l0.
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hm Hb Hst Hao Hroom.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
  pose proof (e0_level s Hb) as L0.
  destruct (rt_bi_l0 t Hm ltac:(rewrite <- Hlev; exact L0)) as [H0|Hf].
  - exact (m4b_call_mt0 s t pre_out pre_in flush Hfl Hrel H0 Hb Hst Hao).
  - exact (m4b_call_fin0 s t pre_out pre_in flush Hfl Hrel Hf Hb Hao).
Qed.

Theorem m4b_call_r3 : M4b_call_r3.
Proof. exact (m4b_call_r3_of_l0 m4b_call_l0). Qed.
