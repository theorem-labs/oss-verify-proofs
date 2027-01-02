(** * Bridge.DMatch.MLazy3 — group M: pair D15, the three exits of a
    [deflate_slow] trip, cut out of both models.

    After the search a trip either emits the previous match and inserts the
    strings it covers (branch A: [s5_slow_A] / [rt_slow_A], then the flush
    of a full symbol buffer, [s5_flush_step] / [rt_flush_step]), or emits
    the pending literal (branch B: [s5_slow_B] / [rt_slow_B], flushing in
    the middle and returning [need_more] on a full output buffer), or only
    makes the current string the pending one (branch C).  The shape lemmas
    cut each model's trip there.  [trip_facts] collects the RT facts the
    end of a trip needs for [mt_inv] ([mt_inv_of_tf]) and for the flush
    ([fb_lz_of_tf]); [rt_slow_A_facts], [rt_slow_B_facts] and
    [rt_slow_C_facts] give them per branch. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.Risk Require MsDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2
  MFast4 MLazy1 MLazy2.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_MLazy3 () := KReplay.lz_vm "#$%5I47Corelib7Numbers7BinNums1Z00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit6Bridge6DMatch6MBasic2RD3DSt00K!tK+4Init5Logic2eq01!tG|6DsStep00C:!t0rLazy3<rt_slow_emitC!u;{7setD_ls!u:k4Risk6MsDefs5ds_l2I!t$j8IRelDefl!xb+I!w>q:!s,%Defs6mt_inv00C56Stdlib6ZArith6BinInt1Z2leK!{V?2!sD=8positive03!xE|<ls_lookahead!t4|4d_lsC!}073notI!}I;0!t_|=ls_matchavail!wg@1C!yT|5mt_ml!uu83and!#37l!{y/;!uq'len!t-w!xZ$!{;G!{`H1!tqw:ls_prev!uxn!#4}-6mi_str!yN~mt_ms!|'k!u1/!y6&strstart!t1z!~m%!v=~t_ma!#3\8or!|dy!#3W0!}n{!w^+!#?/v1>rt_ds_l2_fact!wge4Spec8PngModel4Base4zarr!#7|{9ls_window!t1|!|+w!#:<7block!t5~!#>:%highwate!w[~ls_inse!vN~=!xf+size!t5|!#9,-!yv~!#=4+!xg~!u?$!t7$!#BB~!#BB$!{+%!#GG:3sub!tR{C9MIN_MATCH!#Ho=tI!#NVw:trip!#6I$!#Oaz?!#Oa&B_stateI!#=Fx3LSt00!#I678eq_ind_r!#S^19Datatypes4list02I4!wF&9micromega:ZM!s1';!w[%!u%$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol01!#L0?3!wbB1I!sFA!wV76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vbC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x<8!t|34K!t|L1!xb>5PExpr!{bF3Op2!y3/!uO8!sF=6option!t78!uQ36!t~E!v@G5!uJI3!sqF7!x^<8B!sJ&!sH6!}c-CZ!sT$Checker_sou!y;?bool!#b=3!sF31!t@A=!t@0!sR6!|'&4f!zn5!#76$5False!#LRwT<tr_tally_l!#bG|C:dg_sym_en!#\~|5d_cfg!t,|4d_ts!y@=prod!#bsl!wh/3T!#=?5!#:@,fs!#HS|>setL!#b&~!#b&%@flush!#M6$_only!t8|!#ii$ts!vn=s!zb~=!vn$!#Pz'!#Ge;add!#E3sFast1<rt_fbo_frameI!t1x8rt!t,%!#rU~!#F;$!t,{?!wm$!#T\+I!#Y+p5Chunk8DeflGeom!u?~6d_wrap!#6r|zs_in!u5~_strm!~k}zs_don!#V\}zs_totalinK!#QF~acts01K!~-~ame!#CrG3!#DaD!sIF4!#7E+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#6|;;le_preorder!#F8H5".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SLz := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.DeflateLz.
Module SBlk := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.DeflateBlk.
Module STr := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.Trees.

(* ------------------------------------------------------------------------- *)
(* 1.  S5's trip                                                             *)
(* ------------------------------------------------------------------------- *)

(** [deflate_slow_body] after the search, verbatim. *)
Definition s5_slow_emit0 (s : DS.deflate_state) : DS.deflate_state * SBlk.loop_out :=
  if Z.leb DS.MIN_MATCH (DS.ds_prev_length s) && Z.leb (DS.ds_match_length s) (DS.ds_prev_length s) then
    let max_insert := wrap32 (DS.ds_strstart s + DS.ds_lookahead s - DS.MIN_MATCH) in
    let '(s, bflush) := STr.tr_tally_dist s (wrap32 (DS.ds_strstart s - 1 - DS.ds_prev_match s))
                                          (DS.ds_prev_length s - DS.MIN_MATCH) in
    let s := DS.set_lookahead s (wrap32 (DS.ds_lookahead s - (DS.ds_prev_length s - 1))) in
    let s := DS.set_prev_length s (DS.ds_prev_length s - 2) in
    let s := SBlk.deflate_slow_insert (Z.to_nat (DS.ds_prev_length s)) s max_insert in
    let s := DS.set_match_available s 0 in
    let s := DS.set_match_length s (DS.MIN_MATCH - 1) in
    let s := DS.set_strstart s (DS.ds_strstart s + 1) in
    if bflush then
      let '(s, r) := SBlk.flush_block s 0 in
      match r with Some bs => (s, SBlk.LRet bs) | None => (s, SBlk.LCont) end
    else (s, SBlk.LCont)
  else if negb (Z.eqb (DS.ds_match_available s) 0) then
    let '(s, bflush) := STr.tr_tally_lit s (arr_get (DS.ds_window s) (DS.ds_strstart s - 1)) in
    let s := if bflush then SLz.flush_block_only s 0 else s in
    let s := DS.set_strstart s (DS.ds_strstart s + 1) in
    let s := DS.set_lookahead s (DS.ds_lookahead s - 1) in
    if Z.eqb (DS.cs_avail_out (DS.ds_strm s)) 0 then (s, SBlk.LRet SLz.need_more) else (s, SBlk.LCont)
  else
    let s := DS.set_match_available s 1 in
    let s := DS.set_strstart s (DS.ds_strstart s + 1) in
    let s := DS.set_lookahead s (DS.ds_lookahead s - 1) in
    (s, SBlk.LCont).

Definition s5_slow_A (s : DS.deflate_state) : DS.deflate_state * bool :=
  let max_insert := wrap32 (DS.ds_strstart s + DS.ds_lookahead s - DS.MIN_MATCH) in
  let '(s, bflush) := STr.tr_tally_dist s (wrap32 (DS.ds_strstart s - 1 - DS.ds_prev_match s))
                                        (DS.ds_prev_length s - DS.MIN_MATCH) in
  let s := DS.set_lookahead s (wrap32 (DS.ds_lookahead s - (DS.ds_prev_length s - 1))) in
  let s := DS.set_prev_length s (DS.ds_prev_length s - 2) in
  let s := SBlk.deflate_slow_insert (Z.to_nat (DS.ds_prev_length s)) s max_insert in
  let s := DS.set_match_available s 0 in
  let s := DS.set_match_length s (DS.MIN_MATCH - 1) in
  let s := DS.set_strstart s (DS.ds_strstart s + 1) in
  (s, bflush).

Definition s5_slow_B_state (s : DS.deflate_state) : DS.deflate_state :=
  let '(s, bflush) := STr.tr_tally_lit s (arr_get (DS.ds_window s) (DS.ds_strstart s - 1)) in
  let s := if bflush then SLz.flush_block_only s 0 else s in
  let s := DS.set_strstart s (DS.ds_strstart s + 1) in
  DS.set_lookahead s (DS.ds_lookahead s - 1).

Definition s5_slow_B (s : DS.deflate_state) : DS.deflate_state * SBlk.loop_out :=
  let s := s5_slow_B_state s in
  if Z.eqb (DS.cs_avail_out (DS.ds_strm s)) 0 then (s, SBlk.LRet SLz.need_more) else (s, SBlk.LCont).

Definition s5_slow_C (s : DS.deflate_state) : DS.deflate_state :=
  let s := DS.set_match_available s 1 in
  let s := DS.set_strstart s (DS.ds_strstart s + 1) in
  DS.set_lookahead s (DS.ds_lookahead s - 1).

Definition s5_slow_emit (s : DS.deflate_state) : DS.deflate_state * SBlk.loop_out :=
  if Z.leb DS.MIN_MATCH (DS.ds_prev_length s) && Z.leb (DS.ds_match_length s) (DS.ds_prev_length s)
  then s5_flush_step (fst (s5_slow_A s)) (snd (s5_slow_A s))
  else if negb (Z.eqb (DS.ds_match_available s) 0) then s5_slow_B s
  else (s5_slow_C s, SBlk.LCont).

Lemma m_s5_emit_split : forall s, s5_slow_emit0 s = s5_slow_emit s.
Proof.
  intros s. unfold s5_slow_emit0, s5_slow_emit, s5_slow_A, s5_slow_B, s5_slow_B_state, s5_slow_C. cbv zeta.
  destruct (Z.leb DS.MIN_MATCH (DS.ds_prev_length s) && Z.leb (DS.ds_match_length s) (DS.ds_prev_length s)).
  - destruct (STr.tr_tally_dist s (wrap32 (DS.ds_strstart s - 1 - DS.ds_prev_match s))
                (DS.ds_prev_length s - DS.MIN_MATCH)). reflexivity.
  - destruct (negb (Z.eqb (DS.ds_match_available s) 0)); [|reflexivity].
    destruct (STr.tr_tally_lit s (arr_get (DS.ds_window s) (DS.ds_strstart s - 1))). reflexivity.
Qed.

Lemma m_s5_slow_body_shape : forall s flush,
  SBlk.deflate_slow_body s flush
  = match s5_early s flush with
    | (s', Some o) => (s', o)
    | (s', None) => s5_slow_emit (s5_slow_l2 s')
    end.
Proof.
  intros s flush. unfold SBlk.deflate_slow_body. fold (s5_early s flush).
  destruct (s5_early s flush) as [s' [o|]]; [reflexivity|].
  rewrite <- m_s5_emit_split. unfold s5_slow_l2.
  destruct (if Z.leb DS.MIN_MATCH (DS.ds_lookahead s') then SLz.insert_string s' (DS.ds_strstart s')
            else (s', DS.NIL)) as [s0 hh].
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT's trip                                                             *)
(* ------------------------------------------------------------------------- *)

Definition rt_slow_A (s2 : RD.DSt) : bool * RD.DSt :=
  let g := RD.d_cfg s2 in
  let l2 := RD.d_ls s2 in
  let max_insert := RD.ls_strstart l2 + RD.ls_lookahead l2 - RC.MIN_MATCH in
  let tt := RT.tr_tally_dist (RD.ls_strstart l2 - 1 - RD.ls_prevmatch l2)
                             (RD.ls_prevlen l2 - RC.MIN_MATCH) (RC.dg_sym_end g) (RD.d_ts s2) in
  let l3 := RD.setL_prevlen (RD.ls_prevlen l2 - 2)
              (RD.setL_lookahead (RD.ls_lookahead l2 - (RD.ls_prevlen l2 - 1)) l2) in
  let l4 := RD.ds_insert (Z.to_nat (RD.ls_prevlen l3) + 1) g max_insert l3 in
  let l5 := RD.setL_strstart (RD.ls_strstart l4 + 1)
              (RD.setL_matchlen (RC.MIN_MATCH - 1) (RD.setL_matchavail 0 l4)) in
  (fst tt, RD.setD_ls l5 (RD.setD_ts (snd tt) s2)).

Definition rt_slow_B_state (s2 : RD.DSt) : RD.DSt :=
  let g := RD.d_cfg s2 in
  let l2 := RD.d_ls s2 in
  let tt := RT.tr_tally_lit (RD.ls_window l2 (RD.ls_strstart l2 - 1)) (RC.dg_sym_end g) (RD.d_ts s2) in
  let s3 := RD.setD_ts (snd tt) s2 in
  let s4 := if fst tt then RD.flush_block_only 0 s3 else s3 in
  RD.setD_ls (RD.setL_lookahead (RD.ls_lookahead (RD.d_ls s4) - 1)
               (RD.setL_strstart (RD.ls_strstart (RD.d_ls s4) + 1) (RD.d_ls s4))) s4.

Definition rt_slow_B (s2 : RD.DSt) : RD.DsStep :=
  let s5 := rt_slow_B_state s2 in
  if Z.eqb (RD.zs_availout (RD.d_strm s5)) 0 then RD.DsRet RD.NeedMore s5 else RD.DsCont s5.

Definition rt_slow_C (s2 : RD.DSt) : RD.DSt :=
  let l2 := RD.d_ls s2 in
  RD.setD_ls (RD.setL_lookahead (RD.ls_lookahead l2 - 1)
               (RD.setL_strstart (RD.ls_strstart l2 + 1) (RD.setL_matchavail 1 l2))) s2.

Definition rt_slow_emit (s2 : RD.DSt) : RD.DsStep :=
  let l2 := RD.d_ls s2 in
  if (Z.leb RC.MIN_MATCH (RD.ls_prevlen l2)) && (Z.leb (RD.ls_matchlen l2) (RD.ls_prevlen l2))
  then rt_flush_step (fst (rt_slow_A s2)) (snd (rt_slow_A s2))
  else if negb (Z.eqb (RD.ls_matchavail l2) 0) then rt_slow_B s2
  else RD.DsCont (rt_slow_C s2).

Lemma m_rt_ds_body_shape : forall flush p0,
  RD.ds_body flush p0 = rt_slow_emit (RD.setD_ls (RK.ds_l2 p0) p0).
Proof. ltac2:(KReplay.run1z (kr_t_MLazy3 ()) [] "###up'2g0000g000Ng001mg002Gg003ig005Lg006mf0O1f0O2O1O2i202p0pB0120i215flush!s5$1o").
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  RT's end of trip, per branch                                          *)
(* ------------------------------------------------------------------------- *)

Record trip_facts (p0 t3 : RD.DSt) : Prop := mkTripFacts {
  tf_frame : rt_frame p0 t3;
  tf_win : RD.ls_window (RD.d_ls t3) = RD.ls_window (RD.d_ls p0);
  tf_hw : RD.ls_highwater (RD.d_ls t3) = RD.ls_highwater (RD.d_ls p0);
  tf_ma : RD.ls_matchavail (RD.d_ls t3) = 0
          \/ (RD.ls_matchavail (RD.d_ls t3) = 1 /\ 1 <= RD.ls_strstart (RD.d_ls t3));
  tf_ml : 0 <= RD.ls_matchlen (RD.d_ls t3) <= 258;
  tf_pl : 0 <= RD.ls_prevlen (RD.d_ls t3) <= 258;
  tf_sum : RD.ls_strstart (RD.d_ls t3) + RD.ls_lookahead (RD.d_ls t3)
           = RD.ls_strstart (RD.d_ls p0) + RD.ls_lookahead (RD.d_ls p0);
  tf_adv : RD.ls_strstart (RD.d_ls p0) + 1 <= RD.ls_strstart (RD.d_ls t3);
  tf_la : 0 <= RD.ls_lookahead (RD.d_ls t3);
  tf_bs : RD.ls_blockstart (RD.d_ls t3) = RD.ls_blockstart (RD.d_ls p0)
          \/ RD.ls_strstart (RD.d_ls p0) <= RD.ls_blockstart (RD.d_ls t3) <= RD.ls_strstart (RD.d_ls t3);
  tf_ms : RD.ls_matchstart (RD.d_ls t3) = RD.ls_matchstart (RD.d_ls p0)
          \/ 0 <= RD.ls_matchstart (RD.d_ls t3) <= RD.ls_strstart (RD.d_ls t3);
  tf_pend : RC.MIN_MATCH <= RD.ls_matchlen (RD.d_ls t3) -> 1 <= RD.ls_strstart (RD.d_ls t3);
  tf_ws : RD.ls_windowsize (RD.d_ls t3) = RD.ls_windowsize (RD.d_ls p0)
}.

Lemma mt_inv_of_tf : forall p0 t3,
  mt_inv p0 -> RK.ms_inv t3 ->
  (RC.dg_level (RD.d_cfg t3) <= 3 -> RK.ms_fast_inv t3) ->
  (4 <= RC.dg_level (RD.d_cfg t3) -> RK.ms_slow_inv t3) ->
  trip_facts p0 t3 -> mt_inv t3.
Proof.
  intros p0 t3 Hm Hms Hf Hs [F W H MA ML PL S A LA B MS P WS].
  exact (mt_inv_trip p0 t3 Hm Hms Hf Hs F W H MA ML PL S ltac:(lia) B MS P).
Qed.

Lemma fb_lz_of_tf : forall p0 t3, mt_inv p0 -> trip_facts p0 t3 -> fb_lz t3.
Proof.
  intros p0 t3 Hm [[F1 F2 F3 F4 F5] Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Epend Ews].
  pose proof (m_cfg_facts p0 Hm) as Hc. pose proof (mt_ms p0 Hm) as Hms.
  destruct (mt_slid p0 Hm) as (slid & Z0 & Z1 & Z2 & Z3 & Z4).
  pose proof (mt_inlen p0 Hm) as Hinl. pose proof (mt_bs p0 Hm) as Hbs. pose proof (mt_win p0 Hm) as Hwin.
  pose proof (RK.mi_winsize _ Hms) as Hwz. pose proof (RK.mi_str _ Hms) as Hst. pose proof (RK.mi_room _ Hms) as Hrm.
  assert (0 <= Chunk.zlen (RD.zs_in (RD.d_strm p0))) by (unfold Chunk.zlen; lia).
  unfold fb_lz. rewrite F1, Ews. rewrite (cf_w_size _ Hc) in *.
  split; [lia|]. split; [exact Hwz|]. split; [lia|]. split; [lia|].
  split; [destruct Ebs as [E|E]; [rewrite E|]; mpow; lia|].
  split; [destruct Ebs as [E|E]; [rewrite E|]; mpow; lia|].
  intros i Hi. rewrite Ew. apply Hwin. lia.
Qed.

Lemma tf_flush : forall p0 t3 last, trip_facts p0 t3 -> trip_facts p0 (snd (RD.flush_block last t3)).
Proof.
  intros p0 t3 last [[F1 F2 F3 F4 F5] Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Epend Ews].
  destruct (rt_fb_frame last t3) as [[G1 G2 G3 G4 G5] FL].
  constructor; rewrite ?FL; rt_ls; try assumption.
  - constructor; congruence.
  - right. lia.
Qed.

Lemma rt_slow_A_facts : forall p0,
  mt_inv p0 -> 4 <= RC.dg_level (RD.d_cfg p0) -> 1 <= RD.ls_lookahead (RD.d_ls p0) ->
  RC.MIN_MATCH <= RD.ls_prevlen (RK.ds_l2 p0) -> RD.ls_matchlen (RK.ds_l2 p0) <= RD.ls_prevlen (RK.ds_l2 p0) ->
  trip_facts p0 (snd (rt_slow_A (RD.setD_ls (RK.ds_l2 p0) p0))).
Proof.
  intros p0 Hm Hlev Hla1 Hpl3 Hmlpl.
  pose proof (m_cfg_facts p0 Hm) as Hc.
  pose proof (mt_ml p0 Hm) as Hml0. pose proof (RK.mi_str _ (mt_ms p0 Hm)) as Hss0.
  destruct (mt_slow p0 Hm Hlev) as [S1 S2]. change RC.MIN_MATCH with 3 in *.
  destruct (rt_ds_l2_facts p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  change RC.MIN_MATCH with 3 in Fml.
  set (l2 := RK.ds_l2 p0) in *.
  assert (Hla2 : RD.ls_prevlen l2 - 1 <= RD.ls_lookahead (RD.d_ls p0)) by (rewrite Fpl in *; lia).
  unfold rt_slow_A. cbv zeta. cbn [RD.d_ls RD.d_cfg RD.setD_ls]. change RC.MIN_MATCH with 3.
  set (mi := RD.ls_strstart l2 + RD.ls_lookahead l2 - 3).
  set (l3 := RD.setL_prevlen (RD.ls_prevlen l2 - 2)
               (RD.setL_lookahead (RD.ls_lookahead l2 - (RD.ls_prevlen l2 - 1)) l2)).
  destruct (rt_dsi_frame (Z.to_nat (RD.ls_prevlen l3) + 1) (RD.d_cfg p0) mi l3
              (cf_hash_mask _ Hc) (cf_w_mask _ Hc) ltac:(subst l3; rt_ls; lia) ltac:(subst l3; rt_ls; lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  assert (E3 : RD.ls_window l3 = RD.ls_window l2 /\ RD.ls_strstart l3 = RD.ls_strstart l2
               /\ RD.ls_lookahead l3 = RD.ls_lookahead l2 - (RD.ls_prevlen l2 - 1)
               /\ RD.ls_matchlen l3 = RD.ls_matchlen l2 /\ RD.ls_prevlen l3 = RD.ls_prevlen l2 - 2
               /\ RD.ls_matchstart l3 = RD.ls_matchstart l2 /\ RD.ls_blockstart l3 = RD.ls_blockstart l2
               /\ RD.ls_insert l3 = RD.ls_insert l2 /\ RD.ls_highwater l3 = RD.ls_highwater l2
               /\ RD.ls_windowsize l3 = RD.ls_windowsize l2)
    by (subst l3; rt_ls; repeat split; reflexivity).
  destruct E3 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10).
  constructor; cbn [fst snd RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
    rewrite ?B1, ?B2, ?B3, ?B4, ?B5, ?B6, ?B7, ?B8, ?B9, ?B10, ?B11, ?B12;
    rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10;
    rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fws, ?Fpl; try reflexivity; try lia.
  all: first [ constructor; reflexivity | left; reflexivity
             | destruct Fms as [M|M]; [left; exact M | right; lia] ].
Qed.

Lemma rt_slow_B_facts : forall p0,
  mt_inv p0 -> 1 <= RD.ls_lookahead (RD.d_ls p0) ->
  RD.ls_matchavail (RK.ds_l2 p0) <> 0 ->
  trip_facts p0 (rt_slow_B_state (RD.setD_ls (RK.ds_l2 p0) p0)).
Proof.
  ltac2:(KReplay.run1z (kr_t_MLazy3 ()) [] "#&+fp%1p%2p%3p%4p%5p'2g008Gg009af0O1g00;DS10g00;`S11g00<>S12!s@$<cS13g00>IS14f1O1O1O2g00?gg00@@S15g0000S16g00@ZS17g006mS18f2O1!si$BAS19O3!s2%_f3f2!sh$D?S1:Q1:Q10Q19g00DZg00F:S1;f3O1O1S1<O2!sD$<Q!td$GSS1=g00H8S1>Q1=!s%4!t@$S1?O1S1@!ty$!s$&S1AO2O2!t</H]S1BQ!t:,C!t:&CQ!sR%!tr$J<f4g00KWf4f3!sh%!se&M7g00NZf4!v0+P6f5f4!s1$QVS1DQ15Q!v4$R0S1EQ1;f5!t8%FQ19O3!tZ$5Q16Q1FQ11!u3%3!t-$!s3%g00SRS1G!s`+!td+U2f6f5!uE&5g00VWS1Hg00X0S1IQ18f6O1O1Q1IQ14!s2%!t>-g00YSS1J!sN-J!sN+S1K!ti03!sL-3!sL-L!sw1[8S1M!sQ-M!tG:\_S1N!sN-N!sN7Q17!sI-7!sq:^ES1O!sN-O!sN:_hS1P!sN-P!sN:aOS1Q!sN+g00c3S1R!sS:dXS1S!sS/f>S1T!v>-U!sV&!xt&Q1R!sT+S1Vg00geS1Wg00hBS1X!xn+2S1Y!s`&!zh&Q1V!z4&VQ1L!zA+V!zd+!t2-T!t2-ZQ!tR+!yh+Q1Z!yV$ieS1[Q1ZQ1K!sj%!s$9!ug'H!y_$8f7O!yk,7!wz4J!sI-J!sI+S1\!yf5!sL&3!sL-]!sL0M!sL-M!t=9N!sI-N!sI97!sI-7!sI9O!sI-O!sI9P!sI-P!sI9Q!sI-R!sI9S!sI-T!un-^!y>8!sC&_Q!x|5_!xo&_Q1]!x|+_!x|<!sp&`Q!t8+!x|-`O2Q1[Q1`Q1\!xu=g00jAS1af8g00kdS1bg005LS1cQ18f8O1f8O!zz$f0!yE09O!yE,9O!yE8:O!yE,!s2$S1d!yE5!sL&3!sL-e!yE5!sL&M!sL+!yE5!sI&N!sI97!sI-7!sI9O!sI-O!sI9P!sI-P!sI9Q!sI-R!sI9S!sI-T!un-f!yE8!sC&g!yE6g!y8&gQ1e!yE+g!yE<!sp&hQ!t8+!yE-h!yE&hQ1d!yE=!xR3;O!xR,!s2$S1i!xR5!sL&3!sL-j!xR5!sL&M!sL+!xR5!sI&N!sI97!sI-7!sI9O!sI-O!sI9P!sI-P!sI9Q!sI-R!sI9S!sI-T!un-k!xR8!sC&l!xR6l!xE&lQ1j!xR+l!xR<!sp&mQ!t8+!xR-m!xR&mQ1i!xP=af<Q1bQ!~`%<O1f<!~`0!xi'=O!xi,=!uv4!xf$>O!xf,!s2$S1n!xf5!sL&M!sL+!xf5!sI&N!sI97!sI-7!sI9O!sI-O!sI9P!sI-P!sI9Q!sI-R!sI9S!sI-T!un-o!xf8!sC&p!xf6p!xY&pQ1n!xf+p!xf<!sp&qQ!t8+!xf-q!xf&q!wu&!u,%!xo<!x31?O!x3,!s2$S1r!x35!sL&M!sL+!x35!sI&N!sI97!sI-7!sI9O!sI-O!sI9P!sI-P!sI9Q!sI-R!sI9S!sI-T!un-s!x38!sC&t!x36t!w~&tQ1r!x3+t!x3<!sp&uQ!t8+!x3-u!x3&u!x3&!u,%!x1:af@!}z,@O1f@!}z3!xJ$AO!xJ,A!u}4!xG$BO!xG,BO!xG8!sI&N!sI97!sI-7!sI9O!sI-O!sI9P!sI-P!sI9Q!sI-R!sI9S!sI-T!sI+S1v!xG8!sC&w!xG6w!x:&w!v[&!t9%2!s<,!xP:!sy&xQ!tA+!xP-x!xP&x!xP&!s{+!xP7!wl1CO!wl,CO!wl8!sI&N!sI97!sI-7!sI9O!sI-O!sI9P!sI-P!sI9Q!sI-R!sI9S!sI-T!sI+S1y!wl8!sC&z!wl6z!wV&z!wl&CO!wl/z!wl<!sy&{Q!tA+!wl-{!wl&{!wl&!s{+!wj5afD!}<,DO1fD!}<3!x'$EO!x',EO!x'8FO!x',FO!x'8!sI&7!sI9O!sI-O!sI9P!sI-P!sI9Q!sI-R!sI9S!sI-T!sI+S1|!x'8!sC&}!x'6}!wm&}!x'&FO!x'/}!x'<!sy&~Q!tA+!x'-~!x'&~!x'&!s{+!x'5!wG1G!wG-G!wG9G!wG-G!wG9G!wG-G!wG9G!wG-G!wG9G!wG-G!wG9G!wG-!s2$S20!wG8!sC&1!wG521!w1%2!#8o&G!wG/21!wG<!sy&2Q!tA+!wG,2!sV$[Q22!wG&G!wG9Q1afH!|J,HO1fH!|J3!w^$I!w^-I!w^9J!w^-J!w^9J!w^-J!w^9J!w^-J!w^9J!w^-J!w^9J!w^-!s2$S23!w^8!sC&4!w^64!wH&4!w^&J!w^04!w^<!sy&5Q!tA+!w^-5!w^&5!w^&J!w^;!vz1K!vz-K!vz9K!vz-K!vz9K!vz-K!vz9K!vz-K!vz9K!vz-!s2$S26!vz8!sC&7!vz67!vd&7!vz&K!vz07!vz<!sy&8Q!tA+!vz-8!vz&8!vz&K!vz7Q1afL!{X,LO1fL!{X3!w9$M!w9-M!w99N!w9-N!w99N!w9-N!w99N!w9-N!w99N!w9-!s2$S29!w98!sC&:!w96:!v{&:!w9&N!w90:!w9<!sy&;Q!tA+!w9-;!w9&;!w9&N!w99!vU1O!vU-O!vU9O!vU-O!vU9O!vU-O!vU9O!vU-!s2$S2<!vU8!sC&=!vU6=!v?&=!vU&O!vU0=!vU<!sy&>Q!tA+!vU->!vU&>!vU&O!vU5Q1afP!zf,PO1fP!zf3!vl$Q!vl-Q!vl9R!vl-R!vl9R!vl-R!vl9R!vl-!s2$S2?!vl8!sC&@!vl6@!vV&@!vl&R!vl0@!vl<!sy&AQ!tA+!vl-A!vl&A!vl&R!vl7!v01S!v0-S!v09S!v0-S!v09S!v0-!s2$S2B!v08!sC&C!v06!#v0%2C!v0&S!v00C!v0<!sy&DQ!tA+!v0-D!v0&D!v0&S!v03Q1afT!yt,TO1fT!yt3!vG$U!vG-U!vG9V!vG-V!vG9V!vG-!s2$S2E!vG8!sC&F!vG6F!v1&F!vG&V!vG0F!vG<!sy&GQ!tA+!vG-G!vG&G!vG&V!vG5!uc1W!uc-W!uc9W!uc-!s2$S2H!uc8!sC&I!uc6I!uM&I!uc&W!uc0I!uc<!sy&JQ!tA+!uc-J!uc&J!uc&W!uc1Q1afX!y&,XO1fX!y&3!uz$Y!uz-Y!uz9Z!uz-!s2$S2K!uz8!sC&L!uz6L!ud&L!uz&Z!uz0L!uz<!sy&MQ!tA+!uz-M!uz&M!uz&Z!uz3!u>1[!u>-!s2$S2N!u>8!sC&O!u>6O!u$&O!u>&[!u>0O!u><!sy&PQ!tA+!u>-P!u>&P!u>&[!u>/Q1af\!x8,\O1f\!x83!uU$]!uU-]!x8-!uR1^!tW%Q!uR6Q!u<&Q!uR&^!uR0Q!uR<!sy&R!tJ&^!tJ-!u[-R!u[&R!u[&^!u[1!tw4_!s|%S!tw6S!ta&S!tw&_!tw0S!tw<!sy&T!tw&_!tw9T!tw&T!tw&!t++!wR%`!wR,`O1f`!wR,!u61a!t;%U!u66U!tx&U!u6&a!u60U!u6<b!sy%V!u6&b!u69V!u6&V!u6&b!u6/8fcO1g00mJg00ngS2W!t,$7Q14fdO!yW$6!|F+f!s|+O3S2X!t4/1Jf!s|&i201zpB0120Q!st&J!st8!t4&e!u;%Y!t%,!s~-f0O2S2ZO2!sw&16!s%%g00oES2[g00oeS2\g010QS2]g011=S2^!sI$11fS2_!s1%2OS2`Q!s%$g012nS2!wV&bO1S2cO2S2dQ!s^$Q!sY$Q2bO2S2e!s4'`Q!sW$2S2fO3O3g013MS2gO2S2hQ2[Q2\Q!s/,]Q!tP'49S2i!s1&b!s-%5C!u]%2S2jQ2dO3S2k!tH'i!s+$jQ2eO3Q!t8%Q!t3%l!t&'l!t32!s[-!tx+cO1S2mO2S2nO3S2o!sP'k!sz/!sn4k!sh'aO2S2p!sM&g015aS2qQ2\O1O3!s$,g016AS2r!s?$g016aS2s!sf$s!u_%7?S2tQ16f3O2f2g017]S2uQ16O1O4f1Q!s2+S2vg018;S2w!s8$g018YS2xg019=S2y!s;'9hS2zg01:GS2{Q2{g01:gS2|g01;GS2}Q!sQ&Q2zQ!sG$Q!sB%kS2~!ta%<VS3!y[%?O2S31g01=9S32Q!s<&2O2S33O4g01=`S34O7S35g01>@S36Q2{O1Q2x!t5:>bS37!sB7Q!th9Q!tc$Q33Q32g01?FS38!tS$9O2S39O4Q!tN%:g01?iS3;!t&ZQ!s}&!|l&2S3<!t&+=!sfB<g01@MS3>!v?'=!sk+?!sk&O7S3@O7Q!v>DA4S3A!u:V1!u:$!v-'O6S3B!t;+3@O8O8O8g01AX!sk,|O2S3Cg01B:f0f2g001mS3Dg01BlS3Eg01CLS3FO2Q15Q!s6%lf0f2O2Q3FO3dg01DX!wR%f1O3O4S3Gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x!#4t$5i264__x3!s4$!#5#%!s%$5Q16f2f0O3!#88'f1!$@Y0f1!#5~8!#;~'!sK$4!s[$g01E7S3HpB1000!si,3!#7l,3I!sl/4O2O2!sU%!s+2124!s+$5!s+$6f0Q17f1O!$$J&eO1O1Q2YfGf_fbO6i277__arith!v-$7Q1Jf0O1fVO6Q17!s1$FO!#8Z/f0O!uR9!sa&O2O2g01ETS3JQ1If1Q1W!#9m%!{C,!sI$G5S3Kg01HYS3L!ti%g01J8S3M!s4$3g01KV!xg%L6S3N!s\$MPS3OQ3EQ3N!wH$3EQ3EQ1afhQ1cg01MmS3P!tB$3Q14!sd$00NS3Qf0g01OUS3RQ19g01Q?S3Sg01R`S3T!sw&2O3Q1cf4fhO2O2S3UO2S3VQ3Un010!s#$20000S3WO1S3X!uI/g01S=S3Yg01TdS3ZQ1JQ!sH1Q3X!xj$3WO2O2!t]$UAQ19Q3SQ!tP+!vr$cf3fg!tP%[O2Q1:g01VdS3\Q3[Q!u6$Q3[O2S3]!ya$g01XES3^!uf$]!vd$YdS3_!xc%Q3[O1S3`O1S3aQ3`O2O3!#C@$3\Q3UQ3V!|o&!sf%VO1Q!sa,UO1S3bO1S3cQ3bO!v>$afiQ1cQ!w+0R!u>33!u>%5f!$0K%S3dO1S3e!v/1YQ!vG&!s>2!$7H$3d!vG%!tw$!t&-4!t&%6fj!t$%f!tN'f!s]%!sT15!sT%7fk!sT%g!sT'g!un0!u846!s^%8fl!s^%hO2!v90hO1S3iO1Q3i!v6'm!v6E7!s|%9fm!v6'jO1S3k!v6:!s>2!u9$Q3!un$!~R%f0!xo%[MS3lQ3L!tA6:!tA%<fp!t?%m!u?%LQ3m!}y%5!#<d$\mS3n!sf6;!sf%=fq!sf%o!sf%nQ3o!sf'2r!#>;&^MS3pg01_lS3q!ss6<!ss%>fr!ss%rO2O1O1Q3pQ3qQ3r!#GB&!sz/aLS3sQ!su8=!su%?fs!su%t!su'!sV%t!su,!uY$bmS3u!sp9>!sp%@ft!sp%v!sp'!sV%v!sp,!yG;?!sh%Afu!sh%w!yG2wO1S3xO1Q3xO2O3g01dQS3yfv!yLE@!t%%Bfv!yL'zO1S3{!yL:!s>2{!yL%zO2S3|Q2WQ3^!te%fBO1fBO2S3}!s:$\fw!tZ/!#89/!t-,!s=1f0!t_%~!u,6A!u,%Cfw!u,&4!sS$i281lpB0128!#KA/!w&$S41Q16!tZ5C!tC/S4!t]&!#LY,2S43Q3_f0fC!t<%Q!t<%!#LR03!t7-4!t74!su15!vq,14fw!s[%!#C%-47Q3_Q46!t@8g01f4S48!xN/44!vn44!uM09!sw$!w[$!w{+f5f4f3f2f1O7Q13!w{$dO6!x-'hO!u;$!y\13}!y1:!s>2}!w]%:!t7$O2eQ3{f0!sw'3|O2e!yF'!y8$1!$LD&3~O!$L@&!v6&;O3!xA-!$Li$!w0+<!s8$5Q1Hf0Q!sQ+0Q3DQ1HQ4<O2Q1I!uD$lO6!t4,4:O1Q4<O3!tf+!sA+14Q3|O1S4=!sI+!tw36Q1N!tw&N!tw->!tw0!#|J$!tw+?!#Cg+0Q!sQ+!tw%6Q4?O2Q1N!tw$\!t\&!sg$!tw%?!tw2!sA%=!sA+!to0!#Uy'7!tr$S4@!$^K14@!wo+!#BE1!sW&!#Vl%!uC0!|K%!t'-!|F%!$_L07!|[0!t'043O2S4B!|F57!vC+!t//f0!t&$S4CQ1:Q!#Vi047!tn-0p-0p-!#Uo+!#R|E`Q2mO1S4DO1O2O3S4E!#Sv%!#Rs54E!#Uk/4DO2S4F!#SM>!sX+4FQ2n!#Tp+4G!sP&4GQ!#ST1Q!#SK%Q2vQ!#Ra%!#M]9Q!#OlW!#MX$!#O\&g01gUS4H!sX7f5O6!#O2CQ35!sHD!#Rg83:!u7;3=Q!t`:6O6O7!tbE!uxA9Q3>Q!#Qi'!u4D!#Po,!u?V!#SYAQ3>g01h9S4I!s7$?Q3<O3!#ST'O7!#R1$O8O8Q3CQ3G!#Q$$!#Pt$!#Pk$!#Pc$!#P[$!#PS$i294__p!#P}$9i2:4__p!|0%:S4J!|33!#Oq'2!}d,S4Kf3!#PP'3!#JO$D!sN,!~I&4Kf6O!#by%19f4O2S4L!sL&6!sL%!#Q$&S4M!sh,5!#Q~15!#3-83Zf!#;O/N!~J'!#QJ5!#QV=!s+$9!s+$:S4Of0!#5?/GQ1;!#7\$!u>&!#5X'fC!tE%P!#4{&4!#4Q&!sU$fBfYfqfrftO:!#R6&7fBO1fX!#;~0!#7+-4:O1S4Q!#7+2Q!#7+;!sW%R!up%!#8G+!sy/=O1S4S!sy3S!sy=!sW$T!sy'!#9#/!#hU&1R!#8N%!#h]%4!#hG&!#8W$!yW&!#6^;fO3Q!#al'!#59+!#53+tQ16f!v|$V!#5=C!#_/]h\S4W!s7$!#^6'>!v3%1S4XO2!|}/!}|<;!#3k[!t%'S4Y!#5%:3O6S4ZO7!uFE>!u;'AO2!s~+[!#5f/!ty:4YQ4[O7S4\!#3MG9S4]!#3$&!#<q,WQ4!$pH,O!#nu/f0O2S4^f!|R%f0!ts$S4_!~{%!sK'!sD&!$@7&S4`!}i49S4a!}W&R!#?#$3!#B4,bO2!s>&fEO3!}''!zr-!|<%c!zr&c!t7&!|E,!sQ/!{l$d!sQ&d!sQ+!{u9Q!{u&e!sV&e!{u0!#@N&R!#@N0:Q4^Q4_O2S4f!#@/$S4g!|I'!{z%!{x+!{nF!xK:\Q!yV$!xr'!xSMh!xS':Q4f!wc$!wW9if0!v$-B!#6-'S4j!v+&j!v+&!ux&!#5u$s!wh,QfBO1fL!wH0Q!ws&k!sj&k!ws=Q!ws&!$eP%4l!ws95!|8$ZQ4AQ13!wv&mO2!s9$6Q4bO2S4n!#Hf1!#FI%!sa+3Q42O2Q!sN+!#Eq&!#O,$!sN,7Q45!sN1!#EH%!xE2!#ol%tQ16f2O2!#oP-!x^,!~X?!#>W$!#>]%3Q3<O3S4oQ!#5+%!#>n%3Q32!sJ-?!#5&,!#>sDS4p!u3&!u}/1Wf!#PB/q!vg$f0f!~Z$!#<S-S4rf0Q4bQ46O2!x`'!#PO7!t-,RQ13!xn&s!wh&1Q44O2S4t!#LN33ZQ4T!sW$!xt$uO2Q!sL%!xl00!w[$A!#Kq8!sC%3!#S<,i?S4v!sB%g01im!s1+jbO3S4wQ49O4!u300Q49Q4R!z`/!s9%T!zH4!zu$4m!tZ3!yZ%!sC%5!tZ'S4xQ!~nX!#E1D!#9w-y!#Fg+!#:WD!yt&3!#Ed/!#3\AS4z!u>$Z!uX'q!#C0,!sF${!y=$fu!y<8!sZ%s!v|119Q4u!v|4!#A2'M!~C&|!$ZI%!#4D%}!#::%0!~U$|!#3;%|Q!#R&Ef0Q!se0f0!#:o&!#Qj$~O!#Pz-!w~B!#@G94ZQ!#wfZ!x@-!sSG4o!#Jh,!#8bF!#>4'f1!uy%f0!ux$!un'!#8d+!$2}'46!vP%!~[/!#Fy6M!~M%50!wr&!#XY$51!w3,1Q5!w4%Q50Q!#Fp=M!~f%52Q!sd2!#KO%52Q!#F[9!$/W,!yO$53!$/S%!yO%54!su+19Q53!su&3!yOGQ1TfCO1Q!sj1!s;%!sn%!sG&43O2!y[4!s%/!#Gz:4FO3!#WB+S55!sP&!s/+!sY,o!#HO%!sN$!sx'56!#Vi<!$'1+!#:O/5O2f5!#:O+f2Q!$'9/!sP-4O2f3!sD,!#:{-!#Wbm!vJ%>!%>z+O2S57!#Ww/!#H5:7!#WrG!#K0Z!#VM+S58!#C/;y!spCg01kG!u]-!#<i$59!}|0!#XI]!vJ&!t-%@!#Jd'!v5DA!t9\!$'0+!#Y<B!vV>Y!#5BGI!tE$9!#Y7:!#Y5N;4__x!s:%;i2<4__x!sB%<!#5}$S5:!}o61:Q3I!%Cn$!$'6'f2O!$<11!#Ls$[f1!%Ew$O!#YZ&5f6O3Q!#Xs-4!#yK$:Q4LQ10f4Q!#XNE!#XH6;!s+$<!#ID%5;f0Q4PQ!%Fa$w!#Kr$!#X,'54!#4V%fBfDfY!#X%-!#7{6T!#7{%<!#6F%!#7{%=!#6F/!%J4%5<!#7{>T!#7{%>Q!sd2>!sd&>!#7{:0Q1XQ!#WM&!#X4,!#r2'1!#nc7!s=1f!$@R$1!v{,!#Dr61X!#Q4%!t;13Z!#GQ-O2S5?!sl-0!s`,B!s`%!#CsV4Y!#CFI<!#>70!#C;B5@!uX$^Q!u&,1!s>$Af0!#tA%x!#O4%!#=u%pB0000!#G@11XQ!#S|&!wI6!#xV%CO1fCO2S5B!wX8Q!s>25B!wZ1!#DG/XQ!#Ti&!t>-14!#{'240O1S5C!t>:!s>15CO!#v\'1!tE/!#rQ5P!#rQ%P!#>|,D!#rQ2P!{y-E!s8$!#E9%!sQ+!#rQ&5EO2Q1P!vp$P!#Lf'1P!#rQ$5E!#rQ4P!#rQ$!sA$O?i2=2FL!sy$=i2>2G!#4]$>i2?2G!#4w$?i2@2G!tE%@i2A2G!#?i$Ai2B2G!#gR$B!#xQ&f0O5i2C6rf_cfgi2D7rf_wrapi2E5rf_ini2F7rf_donei2G6rf_tinn20!$40$1015112C12D12E12F12Gi2H1H!t5$H!t/$2!sT/2!s/$00i2I1a!y~$IQ3yfg!#ye0`!x663a!s9/`!x1$3[O2S5FQ!#~5-g!wN%G!|3$\fh!#~5/4!t#/S5HQ3YQ43!$:`$Q3UO!#}w8!sy&I!sy2!#}h1h!sL%J!t//K!t%748!uf/5I!ua45G!sj/L!%X0%3[O2Q3DQ3lQ3L!tb$2!yl&3n!s5,!$-f%!$/$$!u0%!s?2s!s?216!$,l$!s:'!#~U$3O1fU!#U+$3O1fY!#}\$!wn0f3!#6o8!s=0!u3%S5M!u6$O2e!sm%5F!#8-%!#}r'!w'&N!#}r-!s@%!vw$!#}{15NO2Q1I!tj$]O!#}`,5MO1Q5NO3e!s:,14Q5FO1S5O!sB+!#}C-!tH&P!}p/!s@%!tH56Q5PO2Q1N!tH$M!}^,N!tH&P!tH'!s:%O!s:+!t@%!zV%!#lD,!zQ%!#|@2!zf/3Q!#|0;!u0$!sw&!#{{65!%VF%!z7'JQ!#o|8!u^%!#6d1f4!z>%Q!t_'5J!tE&!sU$f3fJfbfcfe!#o|-3O1fI!yM1!#o%-5MO1S5R!ug25R!uc-!#880!sW%S!u=%e!sr1OO1S5T!sr3T!sr=!sW$U!sr'4]Q!#hQ,!w8$3!}~-VO2!s>&f6!#hQ7!ti%W!#@E%W!#c1'!sJ0!tA$X!sJ&X!#cU-1!#gm&!x3%4gQ4hQ!#eY6!t^&Y!sk&Y!#eY0!wR%d!#eY-3O1f=O!#e-0!t{%Z!sj&Z!t{6Q!t{&[!sJ&[!t{2!zx&!w'$!#ap$5HO2Q3ZQ5JQ5VO2S5\!#dz1!#60$!sY+5K!#dz$!sN-4pQ4rf0Q5VQ5J!#[u-!#4,5!sn,SQ13!uH&]!tQ&GQ5IO2S5^!}5,3ZQ5U!sP$!uN$_O2Q!sE%!uF00!te$!#ag'Q!#ab&Q4wQ5L!#aP$!tP+0Q5LQ5S!vW$!s2%U!v?-IQ4xQ4zQ4{!uH$ff!uG8!#Fl$]!sj&19Q5_!w'4!#XQ+!zV%M!zV-`!#G\'5J!sG&!}p&!sS%!#Vv0!z$'M!#5?,a!t2/f0Q!sy0!#^G+!#3C0!#^D[!#S[F!#^&'!#oG$!#]VM!u;'f0O3f!#CQ$!#]Q/!vG'5`!{=&`!uN&!s8$!we'M!we$Q!#4f:M!z'&bQ5a!vI,GQ5b!s{&bQ!#4Q6M!z8&c!s]3!#Gg%5cQ!#4<+!xn9T!xn%T!xn-d!#\f1!xn,T!xn75:Q5;f0Q5Q!#Op%!sm$!#7y,5d!s`&f3f5fJ!#7u-!v&7T!v&&e!td&!yj&f!#O2/!#v;%5e!v68T!v6&gQ!s]2!%^S%5g!v6;!#Mv&!uj%!#N<:3!sD%@Q!#LJ,i!#5}%!#LJ3!~:-1XQ!#7u&!#9+,3PQ!#DV$!#@k$!#Dp/!#Cd$O!#Ja,!sm&XO!#KyA3b!#Ar53c!s9/bO!#Dh'!#Kl21!#K;&!wD&hQ1!#@I,P!#@I;hO2Q1P!uj$A!#K%-!#@I$h!#@I,P!#@I%h!#K=%J1bn0112J0102010!}P%Ji2K2t!$]S$KQ1afe!$J[3EQ3QQ!$Xq&Q3J!#Bn%1cf1feO2S5iO1S5j!sX$JQ5j!v5/O2Q3KQ3LQ5!x,$Q3M!s0%3S5kO3!$IX4Q!s=$5iO2S5lO2Q5l!$Xw15mO1S5nO!#P48!s>15!%ZZ$5mO2O2S5oeQ5oe!uZ&b!tV%2ei2L3Hm!#L7$Li2M2l!yw%Mi2N3Fms!wE$Ni2O3Fm!$K&$O!#M&&1!ti'!#M&'!sF$Hi2P3Fpm!s3$P!#MW'1!sS;Q3Fp!t$%Q!sSER3Fw!tb%R!sSES4Fin!sT%S!sTET3Fma!s3$T!sSEU3Fhw!s3$U!sSEV3Fb!tU%V!sSEW3Fl!tU%W!sSEX3Fs!t$%X!sSEY2F!u%%Y!sR?212Ii2Z4Hma!s4%Zi2[4Hss!s4%[i2\4Hml!s4%\i2]4Hma!#7R$]i2^4Hla!#TQ$^i2_2H!xu%_i2`2p!tX%`o").
Qed.

Lemma rt_slow_C_facts : forall p0,
  mt_inv p0 -> 1 <= RD.ls_lookahead (RD.d_ls p0) ->
  trip_facts p0 (rt_slow_C (RD.setD_ls (RK.ds_l2 p0) p0)).
Proof.
  intros p0 Hm Hla1.
  pose proof (mt_ml p0 Hm) as Hml0. pose proof (RK.mi_str _ (mt_ms p0 Hm)) as Hss0.
  destruct (rt_ds_l2_facts p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  change RC.MIN_MATCH with 3 in Fml.
  set (l2 := RK.ds_l2 p0) in *.
  unfold rt_slow_C. cbn [RD.d_ls RD.d_cfg RD.setD_ls].
  constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
    rewrite ?Fw, ?Fss, ?Fla, ?Fbs, ?Fhw, ?Fma, ?Fins, ?Fws, ?Fpl; try reflexivity; try lia.
  all: first [ constructor; reflexivity | destruct Fml as [M|M]; lia
             | destruct Fms as [M|M]; [left; exact M | right; lia] ].
Qed.
