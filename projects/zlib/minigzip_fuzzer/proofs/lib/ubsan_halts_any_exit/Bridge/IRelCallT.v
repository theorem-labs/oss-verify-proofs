(** * Bridge.IRelCallT — J2-M4 (b): deflate()'s top function between calls, levels 1-9 (            , 2026-11-03; WIP)

    [m4b_call_l19] is [IRelCall.M4b_call] with the step premise [1 <= level] (TL 22:51Z: levels 1-9 first; level 0
    at Z_NO_FLUSH stays in M4) and [mt_inv t' \/ fin_inv t'] in place of [mt_inv t'] (the trailer).  S5's [deflate_core] is unfolded once over an abstract state ([s5_core_eq]) into the
    shape of RT's [deflate]: the two guards, [last_flush := flush], the entry drain or the RANK / Z_BUF_ERROR arm, then
    the body ([s5_body] against RT's [deflate_body]: the zlib header at INIT_STATE, IRelCallH; the block driver,
    IRelCallD.br_blocks_g, whose trailer arms end in the PROPOSED [fin_inv], IRelCallF).  Section 5: a call from the
    after-trailer state ([m4b_call_fin]) and the r2 form [m4b_call_r2_l19] (statement issue (3); IRelCallR2). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrFlush IRelCall IRelCallC
  IRelCallE IRelCallH IRelCallB IRelCallF IRelCallD IRelCallHG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush BrTopDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require DZHeader BrDeflate BrDeflateGz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  S5's deflate(), unfolded once                                         *)
(* ------------------------------------------------------------------------- *)

(** What [deflate_core] runs after the entry (Z/Deflate.v:355-371, verbatim but for the names). *)
Definition s5_body (s : DS.deflate_state) (flush : Z) : DS.deflate_state * Z :=
  if Z.eqb (DS.ds_status s) DS.FINISH_STATE && negb (Z.eqb (DS.cs_avail_in (DS.ds_strm s)) 0)
  then SDfl.err_return s Z_BUF_ERROR
  else
  let s := if Z.eqb (DS.ds_status s) DS.INIT_STATE && Z.eqb (DS.ds_wrap s) 0 then DS.set_status s DS.BUSY_STATE else s in
  let '(s, r) := if Z.eqb (DS.ds_status s) DS.INIT_STATE then SDfl.deflate_zlib_header s else (s, None) in
  match r with Some rc => (s, rc) | None =>
  let '(s, r) := if Z.eqb (DS.ds_status s) DS.GZIP_STATE then SDfl.deflate_gzip_header s else (s, None) in
  match r with Some rc => (s, rc) | None =>
  s5_tail s flush
  end end.

Lemma s5_core_eq : forall s flush,
  SDfl.deflateStateCheck s = false -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  DS.cs_avail_out (DS.ds_strm s) <> 0 ->
  SDfl.deflate_core s flush
  = if Z.eqb (DS.ds_status s) DS.FINISH_STATE && negb (Z.eqb flush Z_FINISH) then SDfl.err_return s Z_STREAM_ERROR
    else
    let s0 := DS.set_last_flush s flush in
    if negb (Z.eqb (DS.ds_pending s0) 0) then
      let s1 := DL.flush_pending s0 in
      if Z.eqb (DS.cs_avail_out (DS.ds_strm s1)) 0 then (DS.set_last_flush s1 (-1), Z_OK) else s5_body s1 flush
    else if Z.eqb (DS.cs_avail_in (DS.ds_strm s0)) 0 && Z.leb (SDfl.RANK flush) (SDfl.RANK (DS.ds_last_flush s))
            && negb (Z.eqb flush Z_FINISH)
    then SDfl.err_return s0 Z_BUF_ERROR
    else s5_body s0 flush.
Proof.
  intros s flush Hc Hf Ha.
  assert (E1 : (DS.cs_avail_out (DS.ds_strm s) =? 0) = false) by (apply Z.eqb_neq; exact Ha).
  assert (E2 : Z.ltb Z_BLOCK flush = false) by (destruct Hf as [-> | ->]; reflexivity).
  assert (E3 : Z.ltb flush 0 = false) by (destruct Hf as [-> | ->]; reflexivity).
  unfold SDfl.deflate_core. rewrite Hc, E1, E2, E3. cbn [orb].
  destruct (Z.eqb (DS.ds_status s) DS.FINISH_STATE && negb (Z.eqb flush Z_FINISH)); [reflexivity|].
  cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  - match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Frames                                                                *)
(* ------------------------------------------------------------------------- *)

(** [err_return] writes only [msg], which neither the relation nor em_core reads. *)
Lemma dst_rel_msg : forall s t pre_out pre_in m, dst_rel s t pre_out pre_in ->
  dst_rel (DS.set_strm s (DS.cset_msg (DS.ds_strm s) m)) t pre_out pre_in.
Proof.
  intros s t pre_out pre_in m H. rel_unfold. unfold DS.cs_output in *. autorewrite with s5f_strm s5c_msg. rel_close.
Qed.

Lemma em_core_b_msg : forall u m, em_core_b u -> em_core_b (DS.set_strm u (DS.cset_msg (DS.ds_strm u) m)).
Proof.
  intros u m [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.

Lemma rt_hdr_status : forall t, RD.d_status (RD.flush_pending (RD.zlib_header t)) = DS.BUSY_STATE.
Proof.
  intros t. destruct (rt_flush_pending_frame (RD.zlib_header t)) as (_ & F2 & _). rewrite F2. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The body                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma m4b_body : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
  1 <= RC.dg_level (RD.d_cfg t) ->
  exists code t', RD.deflate_body flush t = RD.DfRet code t'
    /\ snd (s5_body s flush) = code
    /\ dst_rel (fst (s5_body s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (s5_body s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hmt He Hst Hl1.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  pose proof (mt_wrap _ Hmt) as Hw1.
  assert (Hw0 : Z.eqb (DS.ds_wrap s) 0 = false) by (rewrite Hwrap; destruct Hw1 as [E|E]; rewrite E; reflexivity).  assert (Hw1' : Z.eqb (RD.d_wrap t) 0 = false) by (destruct Hw1 as [E|E]; rewrite E; reflexivity).
  unfold s5_body, RD.deflate_body.
  rewrite Hai, <- Hstat, Hw0, Hw1'.
  change RD.FINISH_STATE with DS.FINISH_STATE. change RD.INIT_STATE with DS.INIT_STATE.
  change RD.GZIP_STATE with DS.GZIP_STATE.
  rewrite !andb_false_r.
  destruct (Z.eqb (DS.ds_status s) DS.FINISH_STATE && negb (Z.eqb (DS.cs_avail_in (DS.ds_strm s)) 0)) eqn:Ef.
  { exists Z_BUF_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact Hmt | exact (em_core_b_msg _ _ (em_core_b_of s He))]. }
  cbv beta iota zeta.
  rewrite <- Hstat.
  destruct Hst as [Ei|[Eb|[Efs|Egz]]].
  - (* INIT_STATE: the zlib header, then the block driver if it all went out *)
    rewrite Ei. change (Z.eqb DS.INIT_STATE DS.INIT_STATE) with true. cbv beta iota zeta.
    pose proof (pair_zlib_header_g s t pre_out pre_in Hrel He) as Hh. cbv zeta in Hh. destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflate.rt_hdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof (mt_inv_frame t (RD.flush_pending (RD.zlib_header t)) F1 F2 F3 F4 F5 F6 Hmt) as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (RC.zlen (ZBitsOut.bw_out (RT.ts_bw (RD.d_ts (RD.flush_pending (RD.zlib_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (SDfl.deflate_zlib_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + (* the header bytes did not all fit: Z_OK *)
      eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact (mt_inv_set_lastflush _ (-1) Hmt2) | exact Hb2].
    + (* the header is out: BUSY_STATE, the block driver *)
      change (dst_rel s2 (RD.flush_pending (RD.zlib_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      pose proof (em_inv_of_b_drained _ Hb2 Enz) as He2.
      assert (Hbusy : DS.ds_status s2 = DS.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E. apply rt_hdr_status. }
      rewrite Hbusy. change (Z.eqb DS.BUSY_STATE DS.GZIP_STATE) with false. cbv beta iota.
      exact (br_blocks_g s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 He2 ltac:(rewrite F1; exact Hl1)).
  - (* BUSY_STATE: the block driver *)
    rewrite Eb. change (Z.eqb DS.BUSY_STATE DS.INIT_STATE) with false. cbv beta iota zeta.
    rewrite Eb. change (Z.eqb DS.BUSY_STATE DS.GZIP_STATE) with false. cbv beta iota.
    exact (br_blocks_g s t pre_out pre_in flush Hfl Hrel Hmt He Hl1).
  - (* FINISH_STATE (no input left): the block driver *)
    rewrite Efs. change (Z.eqb DS.FINISH_STATE DS.INIT_STATE) with false. cbv beta iota zeta.
    rewrite Efs. change (Z.eqb DS.FINISH_STATE DS.GZIP_STATE) with false. cbv beta iota.
    exact (br_blocks_g s t pre_out pre_in flush Hfl Hrel Hmt He Hl1).
  - (* GZIP_STATE (statement r3, wrap 2; the gzhead = Z_NULL arm, the only one either model has): the gzip header,
       then the block driver if it all went out *)
    rewrite Egz. change (Z.eqb DS.GZIP_STATE DS.INIT_STATE) with false. cbv beta iota zeta.
    rewrite Egz. change (Z.eqb DS.GZIP_STATE DS.GZIP_STATE) with true. cbv beta iota zeta.
    pose proof (pair_gzip_header_g s t pre_out pre_in Hrel He) as Hh. cbv zeta in Hh. destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflateGz.rt_gzhdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof (mt_inv_frame t (RD.flush_pending (RD.gzip_header t)) F1 F2 F3 F4 F5 F6 Hmt) as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (RC.zlen (ZBitsOut.bw_out (RT.ts_bw (RD.d_ts (RD.flush_pending (RD.gzip_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (SDfl.deflate_gzip_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + (* the header bytes did not all fit: Z_OK *)
      eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact (mt_inv_set_lastflush _ (-1) Hmt2) | exact Hb2].
    + (* the header is out: the block driver *)
      change (dst_rel s2 (RD.flush_pending (RD.gzip_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      pose proof (em_inv_of_b_drained _ Hb2 Enz) as He2.
      exact (br_blocks_g s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 He2 ltac:(rewrite F1; exact Hl1)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The call                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem m4b_call_l19 : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt_inv t -> em_core_b s ->
  (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
  0 < DS.cs_avail_out (DS.ds_strm s) ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  1 <= RC.dg_level (RD.d_cfg t) ->
  exists code t', RD.deflate flush t = RD.DfRet code t'
    /\ snd (SDfl.deflate_core s flush) = code
    /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (SDfl.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hmt Hb Hst Hao _ Hl1.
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
  { (* FINISH_STATE and not Z_FINISH: Z_STREAM_ERROR *)
    exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact Hmt | exact (em_core_b_msg _ _ Hb)]. }
  cbv zeta.
  pose proof (dst_rel_set_last_flush s t pre_out pre_in flush flush eq_refl Hrel) as Hrel0.
  pose proof (mt_inv_set_lastflush t flush Hmt) as Hmt0.
  pose proof (em_core_b_set_last_flush s flush Hb) as Hb0.
  set (s0 := DS.set_last_flush s flush) in *. set (t0 := RD.setD_lastflush flush t) in *.
  rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
  destruct (negb (DS.ds_pending s0 =? 0)) eqn:Ep.
  - (* the queue holds bytes from the last call: drain it *)
    destruct (em_core_b_facts s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
    pose proof (em_core_b_fp s0 Hb0) as Hb1.
    destruct (rt_flush_pending_frame t0) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _).
    pose proof (mt_inv_frame t0 (RD.flush_pending t0) R1 R4 R5 R6 R7 R8 Hmt0) as Hmt1.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    rewrite Ha1.
    destruct (DS.cs_avail_out (DS.ds_strm (DL.flush_pending s0)) =? 0) eqn:Ez.
    + (* the room is full again: Z_OK *)
      eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact (mt_inv_set_lastflush _ (-1) Hmt1) | exact (em_core_b_set_last_flush _ (-1) Hb1)].
    + (* the queue is empty now: the body *)
      destruct F2 as (G1 & _ & G3 & _).
      destruct (fp_facts7 s0 F3 F4 F5 F6 G1 G3 F7) as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _).
      assert (Hp1 : DS.ds_pending (DL.flush_pending s0) = 0) by exact (proj1 (P9 (proj1 (Z.eqb_neq _ _) Ez))).
      assert (Est1 : DS.ds_status (DL.flush_pending s0) = DS.ds_status s).
      { rewrite flush_pending_shape. bw6_fields. unfold s0. autorewrite with s5f_last_flush. reflexivity. }
      assert (Hst1 : DS.ds_status (DL.flush_pending s0) = DS.INIT_STATE
                     \/ DS.ds_status (DL.flush_pending s0) = DS.BUSY_STATE
                     \/ DS.ds_status (DL.flush_pending s0) = DS.FINISH_STATE \/ DS.ds_status (DL.flush_pending s0) = DS.GZIP_STATE) by (rewrite Est1; exact Hst).
      assert (Hl1' : 1 <= RC.dg_level (RD.d_cfg (RD.flush_pending t0))) by (rewrite R1; exact Hl1).
      exact (m4b_body _ _ pre_out pre_in flush Hfl Hrel1 Hmt1 (em_inv_of_b_drained _ Hb1 Hp1) Hst1 Hl1').
  - (* the queue is empty *)
    apply negb_false_iff, Z.eqb_eq in Ep.
    pose proof (em_inv_of_b_drained _ Hb0 Ep) as He0.
    destruct (dst_rel_avail _ _ _ _ Hrel0) as [_ Hai0].
    rewrite Hai0.
    change RD.RANK with SDfl.RANK.
    destruct ((DS.cs_avail_in (DS.ds_strm s0) =? 0) && (SDfl.RANK flush <=? SDfl.RANK (DS.ds_last_flush s))
              && negb (flush =? Z_FINISH)) eqn:Er.
    + (* no new input and no stronger flush: Z_BUF_ERROR *)
      exists Z_BUF_ERROR, t0. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (dst_rel_msg _ _ _ _ _ Hrel0)|]. split; [left; exact Hmt0 | exact (em_core_b_msg _ _ Hb0)].
    + assert (Est0 : DS.ds_status s0 = DS.ds_status s) by (unfold s0; autorewrite with s5f_last_flush; reflexivity).
      assert (Hst0 : DS.ds_status s0 = DS.INIT_STATE \/ DS.ds_status s0 = DS.BUSY_STATE
                     \/ DS.ds_status s0 = DS.FINISH_STATE \/ DS.ds_status s0 = DS.GZIP_STATE) by (rewrite Est0; exact Hst).
      exact (m4b_body _ _ pre_out pre_in flush Hfl Hrel0 Hmt0 He0 Hst0 Hl1).
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  After the trailer (PROPOSED r2, fin_inv): a further call only drains   *)
(* ------------------------------------------------------------------------- *)

Lemma fin_inv_set_lastflush : forall t v, fin_inv t -> fin_inv (RD.setD_lastflush v t).
Proof.
  intros t v (W & S & L & M). split; [exact W|]. split; [exact S|]. split; [exact L|].
  exact (mt_inv_frame (RD.setD_wrap (- RD.d_wrap t) t) (RD.setD_wrap (- RD.d_wrap t) (RD.setD_lastflush v t))
           eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl M).
Qed.

Lemma fin_inv_fp : forall t, fin_inv t -> fin_inv (RD.flush_pending t).
Proof.
  intros t (W & S & L & M).
  destruct (rt_flush_pending_frame t) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _).
  split; [rewrite R4; exact W|]. split; [rewrite R2; exact S|]. split; [rewrite R5; exact L|].
  rewrite R4.
  exact (mt_inv_frame (RD.setD_wrap (- RD.d_wrap t) t) (RD.setD_wrap (- RD.d_wrap t) (RD.flush_pending t))
           R1 eq_refl R5 R6 R7 R8 M).
Qed.

(** At FINISH_STATE with wrap -1 and no lookahead, both bodies return Z_STREAM_END (or Z_BUF_ERROR on new input). *)
Lemma m4b_body_fin : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> fin_inv t -> em_inv s ->
  exists code t', RD.deflate_body Z_FINISH t = RD.DfRet code t'
    /\ snd (s5_body s Z_FINISH) = code
    /\ dst_rel (fst (s5_body s Z_FINISH)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (s5_body s Z_FINISH)).
Proof.
  intros s t pre_out pre_in Hrel Hfin He.
  pose proof Hfin as (Fw & Fst & Fla & _).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  assert (Hla : DS.ds_lookahead s = RD.ls_lookahead (RD.d_ls t)).
  { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
    destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
  assert (Hs0 : DS.ds_status s = DS.FINISH_STATE) by (rewrite Hstat; exact Fst).
  assert (W1 : (DS.ds_wrap s =? 0) = false) by (rewrite Hwrap; destruct Fw as [E|E]; rewrite E; reflexivity).  assert (W2 : (RD.d_wrap t =? 0) = false) by (destruct Fw as [E|E]; rewrite E; reflexivity).  assert (W3 : (DS.ds_wrap s <=? 0) = true) by (rewrite Hwrap; destruct Fw as [E|E]; rewrite E; reflexivity).  assert (W4 : (RD.d_wrap t <=? 0) = true) by (destruct Fw as [E|E]; rewrite E; reflexivity).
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
  2:{ (* new input at FINISH_STATE: Z_BUF_ERROR *)
    rewrite Hs0, Fst, C1, C2. cbn [andb negb]. cbv iota.
    exists Z_BUF_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|].
    split; [right; exact Hfin | exact (em_core_b_msg _ _ (em_core_b_of s He))]. }
  do 5 (rewrite ?Hs0, ?Fst, ?W1, ?W2, ?W3, ?W4, ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7; cbn [andb orb negb]; cbv beta iota zeta).
  unfold s5_tail, SDfl.deflate_blocks, RD.deflate_run.
  do 5 (rewrite ?Hai, ?Ein, ?Hl0, ?Fla, ?Hs0, ?Fst, ?W1, ?W2, ?W3, ?W4, ?C1, ?C2, ?C8, ?C9, ?C10, ?C11, ?C12, ?C13;
        cbn [andb orb negb]; cbv beta iota zeta).
  exists Z_STREAM_END, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
  split; [right; exact Hfin | exact (em_core_b_of s He)].
Qed.

Theorem m4b_call_fin : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> fin_inv t -> em_core_b s -> 0 < DS.cs_avail_out (DS.ds_strm s) ->
  exists code t', RD.deflate flush t = RD.DfRet code t'
    /\ snd (SDfl.deflate_core s flush) = code
    /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (SDfl.deflate_core s flush)).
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
  - (* Z_NO_FLUSH at FINISH_STATE: Z_STREAM_ERROR *)
    change (Z_NO_FLUSH =? Z_FINISH) with false. cbn [andb negb]. cbv iota.
    exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [right; exact Hfin | exact (em_core_b_msg _ _ Hb)].
  - change (Z_FINISH =? Z_FINISH) with true. cbn [andb negb]. cbv iota zeta.
    pose proof (dst_rel_set_last_flush s t pre_out pre_in Z_FINISH Z_FINISH eq_refl Hrel) as Hrel0.
    pose proof (fin_inv_set_lastflush t Z_FINISH Hfin) as Hfin0.
    pose proof (em_core_b_set_last_flush s Z_FINISH Hb) as Hb0.
    set (s0 := DS.set_last_flush s Z_FINISH) in *. set (t0 := RD.setD_lastflush Z_FINISH t) in *.
    rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
    destruct (negb (DS.ds_pending s0 =? 0)) eqn:Ep.
    + destruct (em_core_b_facts s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
      pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
      pose proof (em_core_b_fp s0 Hb0) as Hb1.
      pose proof (fin_inv_fp t0 Hfin0) as Hfin1.
      destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
      rewrite Ha1.
      destruct (DS.cs_avail_out (DS.ds_strm (DL.flush_pending s0)) =? 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [right; exact (fin_inv_set_lastflush _ (-1) Hfin1) | exact (em_core_b_set_last_flush _ (-1) Hb1)].
      * destruct F2 as (G1 & _ & G3 & _).
        destruct (fp_facts7 s0 F3 F4 F5 F6 G1 G3 F7) as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _).
        assert (Hp1 : DS.ds_pending (DL.flush_pending s0) = 0) by exact (proj1 (P9 (proj1 (Z.eqb_neq _ _) Ez))).
        exact (m4b_body_fin _ _ pre_out pre_in Hrel1 Hfin1 (em_inv_of_b_drained _ Hb1 Hp1)).
    + apply negb_false_iff, Z.eqb_eq in Ep.
      pose proof (em_inv_of_b_drained _ Hb0 Ep) as He0.
      rewrite !andb_false_r. cbv iota.
      exact (m4b_body_fin _ _ pre_out pre_in Hrel0 Hfin0 He0).
Qed.

(** The PROPOSED r2 form of [IRelCall.M4b_call] (statement issue (3)), with the step premise [1 <= level]. *)
Theorem m4b_call_r2_l19 : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) -> em_core_b s ->
  (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
  0 < DS.cs_avail_out (DS.ds_strm s) ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  1 <= RC.dg_level (RD.d_cfg t) ->
  exists code t', RD.deflate flush t = RD.DfRet code t'
    /\ snd (SDfl.deflate_core s flush) = code
    /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (SDfl.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel [Hmt|Hfin] Hb Hst Hao Hroom Hl1.
  - exact (m4b_call_l19 s t pre_out pre_in flush Hfl Hrel Hmt Hb Hst Hao Hroom Hl1).
  - exact (m4b_call_fin s t pre_out pre_in flush Hfl Hrel Hfin Hb Hao).
Qed.
