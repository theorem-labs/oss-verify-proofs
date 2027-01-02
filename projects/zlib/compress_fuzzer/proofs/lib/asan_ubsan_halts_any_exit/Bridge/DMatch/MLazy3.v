(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MLazy3 — the three exits of a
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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.Risk Require MsDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2
  MFast4 MLazy1 MLazy2.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MLazy3 () := "I47Corelib7Numbers7BinNums1Z00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD3DSt00K47Corelib4Init5Logic2eq01I;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD6DsStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MLazy3<rt_slow_emitC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD7setD_lsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs5ds_l2I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD3DSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs6mt_inv00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD<ls_lookaheadC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD4d_lsC47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=ls_matchavailK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs5mt_mlI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD;ls_matchlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD4d_lsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD:ls_prevlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs6mi_strC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs5mt_msC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD;ls_strstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD4d_lsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs5mt_maI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD=ls_matchavailC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD;ls_strstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MLazy1>rt_ds_l2_factsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4zarrC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD9ls_windowC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD;ls_strstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=ls_blockstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD<ls_highwaterC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD9ls_insertC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=ls_windowsizeC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD:ls_prevlenC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD;ls_matchlenC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD<ls_prevmatchC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=ls_matchstartC56Stdlib6ZArith6BinInt1Z3subC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RC9MIN_MATCHC56Stdlib6ZArith6BinInt1Z2ltI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MLazy3:trip_facts00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MLazy3?rt_slow_B_stateI;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD3LSt00C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT<tr_tally_litC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RC:dg_sym_endC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD5d_cfgC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD4d_tsI47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT3TSt00C47Corelib4Init9Datatypes3fstC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD>setL_lookaheadC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD@flush_block_onlyC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD7setD_tsC47Corelib4Init9Datatypes3sndC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=setL_strstartC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MFast1<rt_fbo_frameI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MFast18rt_frame00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD3LSt00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD?setL_blockstartI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD6d_wrapC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD5zs_inC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD6d_strmC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD7zs_doneC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD:zs_totalinK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MLazy3:trip_facts01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MFast18rt_frame01K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04C47Corelib7Classes?RelationClasses;reflexivityC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC56Stdlib6ZArith6BinInt1Z;le_preorderK46Stdlib9micromega=RingMicromega3Op205".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SLz := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateLz.
Module SBlk := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateBlk.
Module STr := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Trees.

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
Proof. ltac2:(KReplay.run1 (kr_t_MLazy3 ()) [] "p'2g0000g000Ng0022g002Lg0043g005[g007Af0O1f0O2O1O2i202p0pB0120i215flushpB0121o").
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
  ltac2:(KReplay.run1 (kr_t_MLazy3 ()) [] "p%1p%2p%3p%4p%5p'2g008`g00:?f0O1g00;gS10g00<CS11g00<aS12O1g00=FS13g00?1S14f1O1O1O2g00@Tg00@mS15g0000S16g00AGS17g007AS18f2O1O1g00C3S19O3O1g00CQf3f2O2g00E6S1:Q1:Q10Q19g00EQg00G6S1;f3O1O1S1<O2Q10Q1<Q11g00HTS1=g00I9S1>Q1=Q1=Q1=Q1=Q1=Q1=Q12O1O1S1?O1S1@O1O1O1O1O1O1S1AO2O2Q1:Q10Q19g00I^S1BQ1;f3O1O1S1CO2Q10Q1CQ1AO2O2O2g00KBf4g00Lbf4f3O2O2Q10Q19g00NGg00Oof4O1O1O2g00QPf5f4O2g00S5S1DQ15Q16g00SOS1EQ1;f5O1O1S1FQ19O3Q1:Q15Q16Q1FQ11Q12O1O3Q10Q11Q12O1g00U6S1GQ1;f5O1O1O2O2O2g00V[f6f5O2Q1:Q15g00XES1Hg00YcS1IQ18f6O1O1Q1IQ14f6O1O1O3Q1:Q15Q16g00[KS1JQ18f6O1O1Q1JQ14f6O1O1S1KO3Q1:Q15Q16Q13Q18f6O1O1Q13Q14f6O1O1S1LO3Q1:Q15Q16g00]5S1MQ18f6O1O1Q1MQ14f6O1O1O3Q1:Q15Q16g00^aS1NQ18f6O1O1Q1NQ14f6O1O1O3Q1:Q15Q16Q17Q18f6O1O1Q17Q14f6O1O1O3Q1:Q15Q16g00`LS1OQ18f6O1O1Q1OQ14f6O1O1O3Q1:Q15Q16g00b4S1PQ18f6O1O1Q1PQ14f6O1O1O3Q1:Q15Q16g00c`S1QQ18f6O1O1g00eIS1RQ14f6O1O1O3Q1:Q15Q16g00g3S1SQ18f6O1O1g00h^S1TQ14f6O1O1S1UO3Q1:Q1DQ15Q16Q1RQ18f6O1O1S1Vg00jJS1Wg00jgS1XQ11Q12O1O2S1YO3Q1:Q1:Q10Q19Q1VO2Q10Q1VQ1LO2O2Q10Q1VQ1AO2O2O2Q1DQ15Q16Q1TQ18f6O1O1S1ZQ1UO3Q1:Q10Q11Q12O1Q1ZO2g00lOS1[Q1ZQ1KO2O2O2O2O2O2O2O2O2O2O2O2O2O2Q1:Q15Q1HQ1IQ18f7O1O1Q1IQ14f7O1O1O3Q1:Q15Q16Q1JQ18f7O1O1Q1JQ14f7O1O1S1\O3Q1:Q15Q16Q13Q18f7O1O1Q13Q14f7O1O1S1]O3Q1:Q15Q16Q1MQ18f7O1O1Q1MQ14f7O1O1O3Q1:Q15Q16Q1NQ18f7O1O1Q1NQ14f7O1O1O3Q1:Q15Q16Q17Q18f7O1O1Q17Q14f7O1O1O3Q1:Q15Q16Q1OQ18f7O1O1Q1OQ14f7O1O1O3Q1:Q15Q16Q1PQ18f7O1O1Q1PQ14f7O1O1O3Q1:Q15Q16Q1QQ18f7O1O1Q1RQ14f7O1O1O3Q1:Q15Q16Q1SQ18f7O1O1Q1TQ14f7O1O1S1^O3Q1:Q1DQ15Q16Q1RQ18f7O1O1S1_Q1YO3Q1:Q1:Q10Q19Q1_O2Q10Q1_Q1]O2O2Q10Q1_Q1AO2O2O2Q1DQ15Q16Q1TQ18f7O1O1S1`Q1^O3Q1:Q10Q11Q12O1Q1`O2Q1[Q1`Q1\O2O2O2O2O2O2O2O2O2O2O2O2O2g00lkS1af8g00nSS1bg005[S1cQ18f8O1f8O2O1O2f0Q15Q1HQ1IQ18f9O1O1Q1IQ14f9O1O1O3Q1:Q15Q16Q1JQ18f:O1O1Q1JQ14f:O1O1S1dO3Q1:Q15Q16Q13Q18f:O1O1Q13Q14f:O1O1S1eO3Q1:Q15Q16Q1MQ18f:O1O1Q1MQ14f:O1O1O3Q1:Q15Q16Q1NQ18f:O1O1Q1NQ14f:O1O1O3Q1:Q15Q16Q17Q18f:O1O1Q17Q14f:O1O1O3Q1:Q15Q16Q1OQ18f:O1O1Q1OQ14f:O1O1O3Q1:Q15Q16Q1PQ18f:O1O1Q1PQ14f:O1O1O3Q1:Q15Q16Q1QQ18f:O1O1Q1RQ14f:O1O1O3Q1:Q15Q16Q1SQ18f:O1O1Q1TQ14f:O1O1S1fO3Q1:Q1DQ15Q16Q1RQ18f:O1O1S1gQ1YO3Q1:Q1:Q10Q19Q1gO2Q10Q1gQ1eO2O2Q10Q1gQ1AO2O2O2Q1DQ15Q16Q1TQ18f:O1O1S1hQ1fO3Q1:Q10Q11Q12O1Q1hO2Q1[Q1hQ1dO2O2O2O2O2O2O2O2O2O2O2O2O2Q1:Q15Q16Q1JQ18f;O1O1Q1JQ14f;O1O1S1iO3Q1:Q15Q16Q13Q18f;O1O1Q13Q14f;O1O1S1jO3Q1:Q15Q16Q1MQ18f;O1O1Q1MQ14f;O1O1O3Q1:Q15Q16Q1NQ18f;O1O1Q1NQ14f;O1O1O3Q1:Q15Q16Q17Q18f;O1O1Q17Q14f;O1O1O3Q1:Q15Q16Q1OQ18f;O1O1Q1OQ14f;O1O1O3Q1:Q15Q16Q1PQ18f;O1O1Q1PQ14f;O1O1O3Q1:Q15Q16Q1QQ18f;O1O1Q1RQ14f;O1O1O3Q1:Q15Q16Q1SQ18f;O1O1Q1TQ14f;O1O1S1kO3Q1:Q1DQ15Q16Q1RQ18f;O1O1S1lQ1YO3Q1:Q1:Q10Q19Q1lO2Q10Q1lQ1jO2O2Q10Q1lQ1AO2O2O2Q1DQ15Q16Q1TQ18f;O1O1S1mQ1kO3Q1:Q10Q11Q12O1Q1mO2Q1[Q1mQ1iO2O2O2O2O2O2O2O2O2O2O2O2Q1af<Q1bQ1cQ18f<O1f<O2O1O2f0Q15Q16Q1JQ18f=O1O1Q1JQ14f=O1O1O3Q1:Q15Q16Q13Q18f>O1O1Q13Q14f>O1O1S1nO3Q1:Q15Q16Q1MQ18f>O1O1Q1MQ14f>O1O1O3Q1:Q15Q16Q1NQ18f>O1O1Q1NQ14f>O1O1O3Q1:Q15Q16Q17Q18f>O1O1Q17Q14f>O1O1O3Q1:Q15Q16Q1OQ18f>O1O1Q1OQ14f>O1O1O3Q1:Q15Q16Q1PQ18f>O1O1Q1PQ14f>O1O1O3Q1:Q15Q16Q1QQ18f>O1O1Q1RQ14f>O1O1O3Q1:Q15Q16Q1SQ18f>O1O1Q1TQ14f>O1O1S1oO3Q1:Q1DQ15Q16Q1RQ18f>O1O1S1pQ1YO3Q1:Q1:Q10Q19Q1pO2Q10Q1pQ1nO2O2Q10Q1pQ1AO2O2O2Q1DQ15Q16Q1TQ18f>O1O1S1qQ1oO3Q1:Q10Q11Q12O1Q1qO2Q1[Q1qQ1JQ14f>O1O1O2O2O2O2O2O2O2O2O2O2O2O2Q1:Q15Q16Q13Q18f?O1O1Q13Q14f?O1O1S1rO3Q1:Q15Q16Q1MQ18f?O1O1Q1MQ14f?O1O1O3Q1:Q15Q16Q1NQ18f?O1O1Q1NQ14f?O1O1O3Q1:Q15Q16Q17Q18f?O1O1Q17Q14f?O1O1O3Q1:Q15Q16Q1OQ18f?O1O1Q1OQ14f?O1O1O3Q1:Q15Q16Q1PQ18f?O1O1Q1PQ14f?O1O1O3Q1:Q15Q16Q1QQ18f?O1O1Q1RQ14f?O1O1O3Q1:Q15Q16Q1SQ18f?O1O1Q1TQ14f?O1O1S1sO3Q1:Q1DQ15Q16Q1RQ18f?O1O1S1tQ1YO3Q1:Q1:Q10Q19Q1tO2Q10Q1tQ1rO2O2Q10Q1tQ1AO2O2O2Q1DQ15Q16Q1TQ18f?O1O1S1uQ1sO3Q1:Q10Q11Q12O1Q1uO2Q1[Q1uQ1JQ14f?O1O1O2O2O2O2O2O2O2O2O2O2O2Q1af@Q1bQ1cQ18f@O1f@O2O1O2f0Q15Q16Q13Q18fAO1O1Q13Q14fAO1O1O3Q1:Q15Q16Q1MQ18fBO1O1Q1MQ14fBO1O1O3Q1:Q15Q16Q1NQ18fBO1O1Q1NQ14fBO1O1O3Q1:Q15Q16Q17Q18fBO1O1Q17Q14fBO1O1O3Q1:Q15Q16Q1OQ18fBO1O1Q1OQ14fBO1O1O3Q1:Q15Q16Q1PQ18fBO1O1Q1PQ14fBO1O1O3Q1:Q15Q16Q1QQ18fBO1O1Q1RQ14fBO1O1O3Q1:Q15Q16Q1SQ18fBO1O1Q1TQ14fBO1O1S1vO3Q1:Q1DQ15Q16Q1RQ18fBO1O1S1wQ1YO3Q1:Q1:Q10Q19Q1wO2Q10Q1wQ13Q14fBO1O1O2O2Q10Q1wQ1AO2O2O2Q1DQ15Q16Q1TQ18fBO1O1S1xQ1vO3Q1:Q10Q11Q12O1Q1xO2Q1[Q1xQ1JQ14fBO1O1O2O2O2O2O2O2O2O2O2O2O2Q1:Q15Q16Q1MQ18fCO1O1Q1MQ14fCO1O1O3Q1:Q15Q16Q1NQ18fCO1O1Q1NQ14fCO1O1O3Q1:Q15Q16Q17Q18fCO1O1Q17Q14fCO1O1O3Q1:Q15Q16Q1OQ18fCO1O1Q1OQ14fCO1O1O3Q1:Q15Q16Q1PQ18fCO1O1Q1PQ14fCO1O1O3Q1:Q15Q16Q1QQ18fCO1O1Q1RQ14fCO1O1O3Q1:Q15Q16Q1SQ18fCO1O1Q1TQ14fCO1O1S1yO3Q1:Q1DQ15Q16Q1RQ18fCO1O1S1zQ1YO3Q1:Q1:Q10Q19Q1zO2Q10Q1zQ13Q14fCO1O1O2O2Q10Q1zQ1AO2O2O2Q1DQ15Q16Q1TQ18fCO1O1S1{Q1yO3Q1:Q10Q11Q12O1Q1{O2Q1[Q1{Q1JQ14fCO1O1O2O2O2O2O2O2O2O2O2O2Q1afDQ1bQ1cQ18fDO1fDO2O1O2f0Q15Q16Q1MQ18fEO1O1Q1MQ14fEO1O1O3Q1:Q15Q16Q1NQ18fFO1O1Q1NQ14fFO1O1O3Q1:Q15Q16Q17Q18fFO1O1Q17Q14fFO1O1O3Q1:Q15Q16Q1OQ18fFO1O1Q1OQ14fFO1O1O3Q1:Q15Q16Q1PQ18fFO1O1Q1PQ14fFO1O1O3Q1:Q15Q16Q1QQ18fFO1O1Q1RQ14fFO1O1O3Q1:Q15Q16Q1SQ18fFO1O1Q1TQ14fFO1O1S1|O3Q1:Q1DQ15Q16Q1RQ18fFO1O1S1}Q1YO3Q1:Q1:Q10Q19Q1}O2Q10Q1}Q13Q14fFO1O1O2O2Q10Q1}Q1AO2O2O2Q1DQ15Q16Q1TQ18fFO1O1S1~Q1|O3Q1:Q10Q11Q12O1Q1~O2Q1[Q1~Q1JQ14fFO1O1O2O2O2O2O2O2O2O2O2O2Q1:Q15Q16Q1NQ18fGO1O1Q1NQ14fGO1O1O3Q1:Q15Q16Q17Q18fGO1O1Q17Q14fGO1O1O3Q1:Q15Q16Q1OQ18fGO1O1Q1OQ14fGO1O1O3Q1:Q15Q16Q1PQ18fGO1O1Q1PQ14fGO1O1O3Q1:Q15Q16Q1QQ18fGO1O1Q1RQ14fGO1O1O3Q1:Q15Q16Q1SQ18fGO1O1Q1TQ14fGO1O1S20O3Q1:Q1DQ15Q16Q1RQ18fGO1O1S21Q1YO3Q1:Q1:Q10Q19Q21O2Q10Q21Q13Q14fGO1O1O2O2Q10Q21Q1AO2O2O2Q1DQ15Q16Q1TQ18fGO1O1S22Q20O3Q1:Q10Q11Q12O1Q22O2Q1[Q22Q1JQ14fGO1O1O2O2O2O2O2O2O2O2O2Q1afHQ1bQ1cQ18fHO1fHO2O1O2f0Q15Q16Q1NQ18fIO1O1Q1NQ14fIO1O1O3Q1:Q15Q16Q17Q18fJO1O1Q17Q14fJO1O1O3Q1:Q15Q16Q1OQ18fJO1O1Q1OQ14fJO1O1O3Q1:Q15Q16Q1PQ18fJO1O1Q1PQ14fJO1O1O3Q1:Q15Q16Q1QQ18fJO1O1Q1RQ14fJO1O1O3Q1:Q15Q16Q1SQ18fJO1O1Q1TQ14fJO1O1S23O3Q1:Q1DQ15Q16Q1RQ18fJO1O1S24Q1YO3Q1:Q1:Q10Q19Q24O2Q10Q24Q13Q14fJO1O1O2O2Q10Q24Q1AO2O2O2Q1DQ15Q16Q1TQ18fJO1O1S25Q23O3Q1:Q10Q11Q12O1Q25O2Q1[Q25Q1JQ14fJO1O1O2O2O2O2O2O2O2O2O2Q1:Q15Q16Q17Q18fKO1O1Q17Q14fKO1O1O3Q1:Q15Q16Q1OQ18fKO1O1Q1OQ14fKO1O1O3Q1:Q15Q16Q1PQ18fKO1O1Q1PQ14fKO1O1O3Q1:Q15Q16Q1QQ18fKO1O1Q1RQ14fKO1O1O3Q1:Q15Q16Q1SQ18fKO1O1Q1TQ14fKO1O1S26O3Q1:Q1DQ15Q16Q1RQ18fKO1O1S27Q1YO3Q1:Q1:Q10Q19Q27O2Q10Q27Q13Q14fKO1O1O2O2Q10Q27Q1AO2O2O2Q1DQ15Q16Q1TQ18fKO1O1S28Q26O3Q1:Q10Q11Q12O1Q28O2Q1[Q28Q1JQ14fKO1O1O2O2O2O2O2O2O2O2Q1afLQ1bQ1cQ18fLO1fLO2O1O2f0Q15Q16Q17Q18fMO1O1Q17Q14fMO1O1O3Q1:Q15Q16Q1OQ18fNO1O1Q1OQ14fNO1O1O3Q1:Q15Q16Q1PQ18fNO1O1Q1PQ14fNO1O1O3Q1:Q15Q16Q1QQ18fNO1O1Q1RQ14fNO1O1O3Q1:Q15Q16Q1SQ18fNO1O1Q1TQ14fNO1O1S29O3Q1:Q1DQ15Q16Q1RQ18fNO1O1S2:Q1YO3Q1:Q1:Q10Q19Q2:O2Q10Q2:Q13Q14fNO1O1O2O2Q10Q2:Q1AO2O2O2Q1DQ15Q16Q1TQ18fNO1O1S2;Q29O3Q1:Q10Q11Q12O1Q2;O2Q1[Q2;Q1JQ14fNO1O1O2O2O2O2O2O2O2O2Q1:Q15Q16Q1OQ18fOO1O1Q1OQ14fOO1O1O3Q1:Q15Q16Q1PQ18fOO1O1Q1PQ14fOO1O1O3Q1:Q15Q16Q1QQ18fOO1O1Q1RQ14fOO1O1O3Q1:Q15Q16Q1SQ18fOO1O1Q1TQ14fOO1O1S2<O3Q1:Q1DQ15Q16Q1RQ18fOO1O1S2=Q1YO3Q1:Q1:Q10Q19Q2=O2Q10Q2=Q13Q14fOO1O1O2O2Q10Q2=Q1AO2O2O2Q1DQ15Q16Q1TQ18fOO1O1S2>Q2<O3Q1:Q10Q11Q12O1Q2>O2Q1[Q2>Q1JQ14fOO1O1O2O2O2O2O2O2O2Q1afPQ1bQ1cQ18fPO1fPO2O1O2f0Q15Q16Q1OQ18fQO1O1Q1OQ14fQO1O1O3Q1:Q15Q16Q1PQ18fRO1O1Q1PQ14fRO1O1O3Q1:Q15Q16Q1QQ18fRO1O1Q1RQ14fRO1O1O3Q1:Q15Q16Q1SQ18fRO1O1Q1TQ14fRO1O1S2?O3Q1:Q1DQ15Q16Q1RQ18fRO1O1S2@Q1YO3Q1:Q1:Q10Q19Q2@O2Q10Q2@Q13Q14fRO1O1O2O2Q10Q2@Q1AO2O2O2Q1DQ15Q16Q1TQ18fRO1O1S2AQ2?O3Q1:Q10Q11Q12O1Q2AO2Q1[Q2AQ1JQ14fRO1O1O2O2O2O2O2O2O2Q1:Q15Q16Q1PQ18fSO1O1Q1PQ14fSO1O1O3Q1:Q15Q16Q1QQ18fSO1O1Q1RQ14fSO1O1O3Q1:Q15Q16Q1SQ18fSO1O1Q1TQ14fSO1O1S2BO3Q1:Q1DQ15Q16Q1RQ18fSO1O1S2CQ1YO3Q1:Q1:Q10Q19Q2CO2Q10Q2CQ13Q14fSO1O1O2O2Q10Q2CQ1AO2O2O2Q1DQ15Q16Q1TQ18fSO1O1S2DQ2BO3Q1:Q10Q11Q12O1Q2DO2Q1[Q2DQ1JQ14fSO1O1O2O2O2O2O2O2Q1afTQ1bQ1cQ18fTO1fTO2O1O2f0Q15Q16Q1PQ18fUO1O1Q1PQ14fUO1O1O3Q1:Q15Q16Q1QQ18fVO1O1Q1RQ14fVO1O1O3Q1:Q15Q16Q1SQ18fVO1O1Q1TQ14fVO1O1S2EO3Q1:Q1DQ15Q16Q1RQ18fVO1O1S2FQ1YO3Q1:Q1:Q10Q19Q2FO2Q10Q2FQ13Q14fVO1O1O2O2Q10Q2FQ1AO2O2O2Q1DQ15Q16Q1TQ18fVO1O1S2GQ2EO3Q1:Q10Q11Q12O1Q2GO2Q1[Q2GQ1JQ14fVO1O1O2O2O2O2O2O2Q1:Q15Q16Q1QQ18fWO1O1Q1RQ14fWO1O1O3Q1:Q15Q16Q1SQ18fWO1O1Q1TQ14fWO1O1S2HO3Q1:Q1DQ15Q16Q1RQ18fWO1O1S2IQ1YO3Q1:Q1:Q10Q19Q2IO2Q10Q2IQ13Q14fWO1O1O2O2Q10Q2IQ1AO2O2O2Q1DQ15Q16Q1TQ18fWO1O1S2JQ2HO3Q1:Q10Q11Q12O1Q2JO2Q1[Q2JQ1JQ14fWO1O1O2O2O2O2O2Q1afXQ1bQ1cQ18fXO1fXO2O1O2f0Q15Q16Q1QQ18fYO1O1Q1RQ14fYO1O1O3Q1:Q15Q16Q1SQ18fZO1O1Q1TQ14fZO1O1S2KO3Q1:Q1DQ15Q16Q1RQ18fZO1O1S2LQ1YO3Q1:Q1:Q10Q19Q2LO2Q10Q2LQ13Q14fZO1O1O2O2Q10Q2LQ1AO2O2O2Q1DQ15Q16Q1TQ18fZO1O1S2MQ2KO3Q1:Q10Q11Q12O1Q2MO2Q1[Q2MQ1JQ14fZO1O1O2O2O2O2O2Q1:Q15Q16Q1SQ18f[O1O1Q1TQ14f[O1O1S2NO3Q1:Q1DQ15Q16Q1RQ18f[O1O1S2OQ1YO3Q1:Q1:Q10Q19Q2OO2Q10Q2OQ13Q14f[O1O1O2O2Q10Q2OQ1AO2O2O2Q1DQ15Q16Q1TQ18f[O1O1S2PQ2NO3Q1:Q10Q11Q12O1Q2PO2Q1[Q2PQ1JQ14f[O1O1O2O2O2O2Q1af\Q1bQ1cQ18f\O1f\O2O1O2f0Q15Q16Q1SQ18f]O1O1Q1TQ14f]O1O1O3Q1:Q1DQ15Q16Q1RQ18f^O1O1S2QQ1YO3Q1:Q1:Q10Q19Q2QO2Q10Q2QQ13Q14f^O1O1O2O2Q10Q2QQ1AO2O2O2Q1DQ15Q16Q1TQ18f^O1O1S2RQ1TQ14f^O1O1O3Q1:Q10Q11Q12O1Q2RO2Q1[Q2RQ1JQ14f^O1O1O2O2O2O2Q1:Q1DQ15Q16Q1RQ18f_O1O1S2SQ1YO3Q1:Q1:Q10Q19Q2SO2Q10Q2SQ13Q14f_O1O1O2O2Q10Q2SQ1AO2O2O2Q1DQ15Q16Q1TQ18f_O1O1S2TQ1TQ14f_O1O1O3Q1:Q10Q11Q12O1Q2TO2Q1[Q2TQ1JQ14f_O1O1O2O2O2Q1af`Q1bQ1cQ18f`O1f`O2O1O2f0Q1DQ15Q16Q1RQ18faO1O1S2UQ1YO3Q1:Q1:Q10Q19Q2UO2Q10Q2UQ13Q14faO1O1O2O2Q10Q2UQ1AO2O2O2Q1DQ15Q16Q1TQ18fbO1O1S2VQ1TQ14fbO1O1O3Q1:Q10Q11Q12O1Q2VO2Q1[Q2VQ1JQ14fbO1O1O2O2O2Q18fcO1g010>g011`S2WQ16Q17Q14fdO1O1Q16Q1:Q15Q16f0Q11Q12O1O3S2XQ10Q11Q12O1Q1Jf1O1O2O2i201zpB0120Q2WQ16Q1JQ14fdO1O1Q16Q1:Q15Q16Q17Q14feO1O1S2YQ11Q12O1O3Q10Q11Q12O1f0O2S2ZO2pB0120Q16Q16Q16g012>S2[g012^S2\g013JS2]g0146S2^Q16g014_S2_Q16g015HS2`Q2`Q2`g015gS2aO1O1S2bO1S2cO2S2dQ2^Q16Q2_Q16Q2bO2S2eQ2_Q16Q2`Q2aO1O2S2fO3O3g016FS2gO2S2hQ2[Q2\Q2hQ2[Q2\Q2]Q2^Q16g0172S2iQ16g017[Q16g018<Q12O1O2S2jQ2dO3S2kQ2^Q16Q2iQ16Q2jQ2eO3Q2fO3O3Q2gO2S2lQ2[Q2\Q2lQ2[Q2\Q2]Q2^Q16Q2iQ16Q2jQ2_Q16Q2`Q2cO1S2mO2S2nO3S2oQ2^Q16Q2kQ2fO3O3Q2gO2Q2[Q2\Q2]Q2^Q16Q2kQ2_Q16Q2aO2S2pO3Q2gO2g018ZS2qQ2\O1O3O3O3O3O3O3g019:S2rQ2\O1g019ZS2sQ16Q2sQ16g01:8S2tQ16f3O2f2g01:VS2uQ16O1O4f1Q2uQ16O1O4S2vg01;4S2wQ16O1g01;RS2xg01<6S2yQ16O1g01<aS2zg01=@S2{Q2{g01=`S2|g01>@S2}Q2yQ16O1Q2zQ2{Q2{Q2|g01>dS2~Q16g01?OS30Q16Q1?O2S31g01@2S32Q30Q16Q12O2S33O4g01@YS34O7S35g01A9S36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|g01A[S37Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q32g01B?S38Q16Q19O2S39O4Q34O7S3:g01BbS3;Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q32Q38Q16Q11Q12O1O2S3<O4Q34O7S3=Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q3<g01CFS3>Q30Q16Q1=Q12O1O2S3?O4Q34O7O7S3@O7Q36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|g01CmS3AQ2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q31Q32Q39O4Q34O7O6S3BQ36Q2{O1Q3@O8O8O8g01DQQ2yQ16O1Q2|O2S3Cg01E3f0f2g0022S3Dg01EeS3Eg01FES3FO2Q15Q3Eg01Fef0f2O2Q3FO3dg01GQQ16Q19f1O3O4S3Gi214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126Q16Q16Q16Q15Q16f2f0O3Q1DQ15Q16f1Q19O3Q1:Q15Q16f1Q11Q12O1O3Q10Q11Q12O1f2O2O2O2Q15Q16f4Q19O3g01H0S3HpB1000Q1:Q15Q16f3Q11Q12O1O3S3IQ10Q11Q12O1f4O2O2pB1000pB1000pB1000pB1124pB1125pB1126f0Q17f1O1Q1JQ14feO1O1Q2YfGf_fbO6i277__arithpB2127Q1Jf0O1fVO6Q17f0O1fFO6Q1:Q15Q16Q17f0O1Q11Q12O1O3Q10Q11Q12O1Q1Jf0O1O2O2g01HMS3JQ1If1Q1WQ1Jf1O1Q11Q12O1O2O2g01J3S3Kg01K\S3LfeO1O1g01M@S3MfeO1O3g01NcQ3Eg01OCS3NO2g01PbS3OQ3EQ3Nf0O3Q3EQ3EQ1afhQ1cg01Q?S3PQ1WQ13Q14Q3Eg000NS3Qf0g01RlS3RQ19g01T[S3Sg01VAS3TQ3EQ3Nf2O3Q1cf4fhO2O2S3UO2S3VQ3Un0100000020000S3WO1S3XO1Q11Q12O1O2g01V^S3Yg01XJS3ZQ1JQ3XO1Q11Q12O1O2Q3XO2O2Q3WO2O2f0g01XgQ19Q3SQ3TQ3EQ3Nf1O3Q1cf3fgO2O2S3[O2Q1:g01ZOS3\Q3[Q3RQ19Q3[O2S3]O2Q15g01\5S3^Q14Q3]O1g01]YS3_Q1JQ14Q3[O1S3`O1S3aQ3`O2O3O2Q1:Q3\Q3UQ3VO2Q15Q3^Q14Q3VO1Q3_Q1JQ14Q3UO1S3bO1S3cQ3bO2O3Q1afiQ1cQ3PQ1WQ13Q14Q3RQ19Q3SQ3TQ3EQ3Nf3O3Q1cf5fiO2O2O2S3dO1S3eO1Q11Q12O1O2Q3YQ3ZQ1JQ3eO1Q11Q12O1O2Q3eO2O2Q3dO2O2f0Q3\Q3SQ3TQ3EQ3Nf4O3Q1cf6fjO2O2S3fQ3RQ19Q3fO2O2Q3\Q3SQ3TQ3EQ3Nf5O3Q1cf7fkO2O2S3gQ3RQ19Q3gO2Q15Q3^Q14Q3RQ19Q3SQ3TQ3EQ3Nf6O3Q1cf8flO2O2S3hO2O1Q3_Q1JQ14Q3hO1S3iO1Q3iO2O3Q1afmQ1cQ3PQ1WQ13Q14Q3RQ19Q3SQ3TQ3EQ3Nf7O3Q1cf9fmO2O2O2S3jO1S3kO1Q11Q12O1O2Q3YQ3ZQ1JQ3kO1Q11Q12O1O2Q3kO2O2Q3jO2O2pB1000f0Q15g01_GS3lQ3LQ3RQ19Q3SQ3TQ3EQ3Nf:O3Q1cf<fpO2O2S3mO2O1Q3LQ3mO1O3Q15Q16g01`lS3nQ3RQ19Q3SQ3TQ3EQ3Nf;O3Q1cf=fqO2O2S3oO2O1Q3nQ3oO1O3Q15Q2rQ16O1g01bQS3pg01d5S3qQ3RQ19Q3SQ3TQ3EQ3Nf<O3Q1cf>frO2O2S3rO2O1O1Q3pQ3qQ3rO1O1O3Q15Q2rQ16O1g01eZS3sQ3qQ3RQ19Q3SQ3TQ3EQ3Nf=O3Q1cf?fsO2O2S3tO2O1O1Q3sQ3qQ3tO1O1O3Q15Q16g01g@S3uQ3qQ3RQ19Q3SQ3TQ3EQ3Nf>O3Q1cf@ftO2O2S3vO2O1O1Q3uQ3qQ3vO1O1O3Q15Q3^Q14Q3RQ19Q3SQ3TQ3EQ3Nf?O3Q1cfAfuO2O2S3wO2O1Q3_Q1JQ14Q3wO1S3xO1Q3xO2O3g01hiS3yfvQ1cQ3PQ1WQ13Q14Q3RQ19Q3SQ3TQ3EQ3Nf@O3Q1cfBfvO2O2O2S3zO1S3{O1Q11Q12O1O2Q3YQ3ZQ1JQ3{O1Q11Q12O1O2Q3{O2O2Q3zO2S3|Q2WQ3^Q3_Q1JfBO1fBO2S3}Q3^Q3\fwQ1cQ3PQ1WQ13f0O1Q11Q12O1O2Q3YQ3ZQ1Jf0O1Q11Q12O1O2f0O2O2S3~Q3RQ19Q3SQ3TQ3EQ3NfAO3Q1cfCfwO2O2O2S40O2O2i281lpB0128Q2WQ16Q1JQ14fvO1O1S41Q16Q3\fwQ1cQ3PQ1WQ13fCO1Q11Q12O1O2S42Q3YQ3Zf0Q11Q12O1O2S43Q3_f0fCO2O2O2Q40O2O2pB0120Q2WQ16Q13Q14fvO1O1S44Q16Q3\fwQ1cQ3PQ1Wf0Q11Q12O1O2S45Q3YQ3ZQ1JQ14fwO1O1S46Q11Q12O1O2S47Q3_Q46fCO2O2O2Q40O2O2pB0120g01jQS48fvQ1cQ3PQ1WQ44Q11Q12O1O2Q3YQ3ZQ41Q11Q12O1O2S49Q3_Q41fBO2O2O2Q3zO2f5f4f3f2f1O7Q13fBO1fdO6Q1JfBO1fhO6Q3\fvQ1cQ3PQ1WQ13Q3}O1Q11Q12O1O2Q3YQ3ZQ1JQ3}O1Q11Q12O1O2Q3}O2O2S4:Q3zO2O2eQ3{f0O6Q3\fvQ3|O2eQ2WQ3^Q3}Q3^Q15Q1HQ1IQ3~O1Q1IQ14fwO1O1S4;O3pB0128Q2WQ1HQ1IQ14fvO1O1S4<Q1HQ15Q1Hf0Q4;O3pB0120Q3DQ1HQ4<O2Q1IfBO1flO6Q15Q1HQ1IQ4:O1Q4<O3eQ3{f0O6Q15Q1HQ1IQ14Q3|O1S4=O1Q4<O3eQ2WQ3^Q3}Q3^Q15Q16Q1NQ3~O1Q1NQ14fwO1O1S4>O3pB0128Q2WQ16Q1NQ14fvO1O1S4?Q16Q15Q16f0Q4>O3pB0120Q3DQ16Q4?O2Q1NfBO1f\O6Q15Q16Q1NQ4:O1Q4?O3eQ3{f0O6Q15Q16Q1NQ4=O1Q4?O3eQ2WQ3^Q3}Q3^Q1DQ15Q16Q17Q3~O1S4@Q19O3Q1:Q15Q16Q4@Q11Q12O1O3Q10Q11Q12O1Q1JQ3~O1S4AO2O2O2pB0128Q2WQ16Q41Q16Q1DQ15Q16Q17fCO1Q19O3Q1:Q15Q16Q17fCO1Q11Q12O1O3Q10Q11Q12O1Q43O2S4BO2O2pB0120Q2WQ16Q17Q14fvO1O1Q16Q1DQ15Q16f0Q19O3S4CQ1:Q2XQ10Q11Q12O1Q47O2O2O2pB0120p-0p-0Q16Q16Q16Q2[Q2\Q2]Q2^Q16Q2iQ16Q2jQ2_Q16Q2`Q2`Q2mO1S4DO1O2O3S4EQ2eO3Q2gO2Q2[Q2\Q2]Q2^Q16Q4EQ2^Q16Q2_Q16Q4DO2S4FQ2fO3O3Q2gO2Q2[Q2\Q2]Q2^Q16Q4EQ2^Q16Q4FQ2nO3O3Q2gO2S4GQ2[Q2\Q4GQ2qQ2\O1O3O3O3O3Q2rQ2\O1Q2vQ2wQ16O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q31Q32Q3<O4Q34O7g01l7S4HQ2yQ16O1Q2zQ2{Q2{Q2|f5O6O7Q36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q35Q36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q37Q2yQ16O1Q2zQ2{Q2{Q2|Q3:Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q3=Q4HQ2yQ16O1Q2zQ2{Q2{Q2|f6O6O7O7Q36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q39Q3>Q3?O4Q34O7Q36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q3BQ36Q2{O1Q37Q2yQ16O1Q2zQ2{Q2{Q2|Q3:Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q3=Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q3<Q3>g01l[S4IQ16Q3?Q3<O3O4Q34O7O7O7O8O8O8O8O8Q3CQ3GpB2121pB2122pB2123pB0124pB0125pB0126i294__p1pB0129i2:4__p2pB012:S4Jp-0p-0Q16Q16Q16Q1:Q15Q16f2Q11Q12O1O3S4Kf3O2Q15Q16f3f1O3Q1DQ15Q16f2Q19O3Q1:Q4Kf6O2O2Q10Q19f4O2S4LQ15Q16f6Q19O3Q3HpB1000S4MQ1DQ15Q16f5Q19O3Q1:Q15Q16f5Q11Q12O1O3Q10Q11Q12O1Q3Zf6Q11Q12O1O2S4NO2O2O2pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1129pB112:S4Of0Q10Q11Q12O1Q1GQ1;fwO1O1O2Q10Q11Q12O1Q1JfCO1O2S4PQ17fCO1Q46Q17Q14fwO1O1fBfYfqfrftO:pB2127Q17fBO1fXO6Q1JfBO1fhO6Q1DQ15Q16Q17Q4:O1S4QQ19O3Q1:Q15Q16Q4QQ11Q12O1O3Q10Q11Q12O1Q1JQ4:O1S4RO2O2O2eQ3{f0O6Q1DQ15Q16Q17Q4=O1S4SQ19O3Q1:Q15Q16Q4SQ11Q12O1O3Q10Q11Q12O1Q1JQ4=O1S4TO2O2O2eQ2WQ3^Q3}Q3^Q1:Q10Q19Q1RQ3~O1S4UO2Q10Q4UQ1AO2O2pB0128p-0Q16Q2[Q2\Q2]Q2^Q16Q2iQ16Q2jQ2fO3Q2pO3Q2gO2Q2qQ2\O1O3Q2rQ2\O1Q2tQ16f1O2S4VQ2wQ16O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q37Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q32g01m>S4WQ16Q38Q16Q11Q1>Q12O1O1S4XO2Q3<O3O4Q34O7Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q39Q3>Q33O4Q34O7S4YQ4HQ2yQ16O1Q2zQ2{Q2{Q2|f3O6S4ZO7Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q3>Q38Q16Q1AO2O4Q34O7S4[O7O7Q36Q2{O1Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q4YQ4[O7S4\O8Q3CQ3GpB2121pB2122pB2123pB0124pB0129S4]p-0Q16Q1DQ15Q16f0Q1WQ4XQ11Q12O1O2O3Q1:Q1:Q10Q19f0O2S4^f1O2Q10f0Q1AO2S4_O2O2Q1:Q10Q19f1O2Q10f1Q1AO2O2S4`pB1000pB1124pB1129S4af0Q10Q1RfCO1Q13Q14fwO1O1S4bO2Q1RfCO1fEO3pB2127Q1:Q10Q19Q1RQ4:O1S4cO2Q10Q4cQ1AO2O2eQ3{f0O6Q1:Q10Q19Q1RQ4=O1S4dO2Q10Q4dQ1AO2O2eQ2WQ3^Q3}Q3^Q1:Q10Q19Q1QQ3~O1S4eO2Q10Q4eQ1AO2O2pB0128Q2WQ16Q1RQ14fvO1O1Q16Q1:Q4^Q4_O2S4fpB0120S4gp-0Q16Q2qQ2\O1Q2rQ2\O1Q4VQ2wQ16O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q4\Q4ZO7Q36Q2{O1Q4\O8Q3CQ3GpB2121pB2122pB2123pB0124pB0129S4hp-0Q16Q1:Q4ff1O2Q4`pB1000pB1124pB1129S4if0Q1:Q10Q19Q1BQ1;fwO1O1S4jO2Q10Q4jQ1AO2O2Q1RQ14fwO1O1fsO3pB2127Q1QfBO1fLO6Q1:Q10Q19Q1QQ4:O1S4kO2Q10Q4kQ1AO2O2eQ3{f0O6Q1:Q10Q19Q1QQ4=O1S4lO2Q10Q4lQ1AO2O2eQ2WQ3^Q3}Q3^Q15Q16Q3ZQ4AQ13Q3~O1S4mO2Q3ZQ46Q4bO2S4nO3pB0128Q2WQ16Q41Q16Q15Q16Q3ZQ43Q42O2Q4nO3pB0120Q2WQ16Q44Q16Q15Q16Q3ZQ47Q45O2Q4nO3pB0120Q16Q16Q2qQ2\O1Q2rQ2\O1Q2sQ16Q2tQ16f2O2f1Q2uQ16O1O4Q2wQ16O1Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q4IQ16Q4IQ16Q33Q3<O3S4oQ4WQ16Q3?Q3<O3O3Q32Q4IQ16Q33Q3?O3O4Q34O7Q3CQ3GpB2121pB2122pB2123pB0124pB0125S4pQ16Q16Q15Q16Q3ZQ43Q1Wf1Q11Q12O1O2S4qO2Q3Zf0f1O2O3pB1124pB1125S4rf0Q4bQ46O2pB2127Q13fBO1fdO6Q1JfBO1fhO6Q15Q16Q3ZQ4RQ13Q4:O1S4sO2Q3ZQ41Q44O2S4tO3eQ3{f0O6Q15Q16Q3ZQ4TQ13Q4=O1S4uO2Q4tO3eQ2WQ3^Q3}Q3^Q10Q47Q4AO2pB0128Q2WQ16Q41Q16Q10Q47Q43O2pB0120g01maS4vQ16Q10g01nOQ16Q10g01oDO3S4wQ49O4Q1JfBO1fhO6Q10Q49Q4RO2eQ3{f0O6Q10Q49Q4TO2eQ2WQ3^Q3}Q3^Q10Q19Q4mO2pB0128Q2WQ16Q44Q16Q10Q19Q45O2pB0120S4xQ16Q2qQ2\O1Q2rQ2\O1Q4VQ2wQ16O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q3<Q3>Q33O4Q34O7S4yQ36Q2{O1Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q39Q3>Q4WQ16Q33Q3<O3O4Q34O7O8Q3CQ3GpB2121pB2122pB2123pB0124S4zQ16Q2ZQ10Q19Q4qO2pB1000pB1124S4{f0Q4bfuO2pB2127Q13fBO1fdO6Q10Q19Q4sO2eQ3{f0O6Q10Q19Q4uO2eQ2WQ3^Q3}Q3^Q1DQ15Q16Q1MQ3~O1S4|Q1MQ14fwO1O1S4}O3Q1:Q10Q46Q4|O2Q10Q4|Q4AO2O2O2pB0128Q2WQ16Q41Q16Q1DQ15Q16f0Q4}O3Q1:Q10Q46f0O2Q10f0Q43O2S4~O2O2pB0120p-0Q16Q2qQ2\O1Q2rQ2\O1Q4VQ2wQ16O1Q37Q2yQ16O1Q2zQ2{Q2{Q2|Q4ZQ3;Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q3>Q33O4Q34O7Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q3>Q4oO4Q34O7O7O7Q3CQ3GpB2121pB2122pB2123pB0124pB0129p-0Q16Q1Df1Q1:Q10f0f0O2Q4~O2O2pB1124pB1129f0Q15Q16Q46Q4}O3Q46O2pB2127Q1JfBO1fhO6Q1DQ15Q16Q1MQ4:O1S50Q1MQ14fvO1O1S51O3Q1:Q10Q41Q50O2Q10Q50Q4RO2O2O2eQ3{f0O6Q1DQ15Q16Q1MQ4=O1S52Q51O3Q1:Q10Q41Q52O2Q10Q52Q4TO2O2O2eQ2WQ3^Q3}Q3^Q1DQ15Q16Q1TQ3~O1S53Q1TQ14fwO1O1S54O3Q1:Q10Q19Q53O2Q10Q53Q4AO2O2O2pB0128Q2WQ16Q41Q16Q1DQ15Q16Q1TfCO1Q54O3Q1:Q10Q19Q1TfCO1O2Q10Q1TfCO1Q43O2O2O2pB0120p-0Q16Q16Q16Q16Q16Q2[Q2\Q2]Q2^Q16Q2iQ16Q2jQ4FO3Q2eO3Q2gO2S55Q2[Q2\Q55Q2[Q2\Q2]Q2^Q16Q2oQ2fO3Q2gO2S56Q2[Q2\Q56Q2qQ2\O1O3O3O3O3Q2rQ2\O1Q2sQ16Q2sQ16Q2sQ16Q2tQ16f5O2f5Q2uQ16O1O4f2Q2uQ16O1O4f1Q2sQ16Q2tQ16f4O2f3Q2uQ16O1O4O4Q2wQ16O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q30Q16Q1>Q1=Q12O1O1O2S57Q32Q3<O4Q34O7Q4HQ2yQ16O1Q2zQ2{Q2{Q2|f7O6O7Q36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q37Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q32Q3?O4Q34O7S58Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q4yQ2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33g01oiQ30Q16Q1>Q12O1O2S59O4Q34O7O7O7Q36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q57Q32Q30Q16Q1@O2O4Q34O7Q36Q2{O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q3AQ2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q57Q32Q39O4Q34O7O6Q36Q2{O1Q37Q2yQ16O1Q2zQ2{Q2{Q2|Q58Q3;Q2yQ16O1Q2zQ2{Q2{Q2|Q4YQ2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q3>Q4IQ16Q59Q3<O3O4Q34O7O7O7O8O8O8O8Q3CQ3GpB2121pB2122pB2123pB0124pB0125pB0126i2;4__x4pB012;i2<4__x5pB012<pB0129S5:p-0Q16Q16Q16Q16Q16Q1:Q3If5O2Q1DQ15Q16f1f2O3Q1:Q10Q11Q12O1f1O2Q1[f1f3O2O2O2Q15Q16f5f6O3Q4MQ1DQ15Q16f4f5O3Q1:Q4LQ10f4Q4NO2O2O2pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB112;pB112<pB1129S5;f0Q4PQ1EQ1;fwO1O1Q17fCO1Q46Q54Q1TfCO1fBfDfYftO:pB2127Q1JfBO1fhO6Q1DQ15Q16Q1TQ4:O1S5<Q1TQ14fvO1O1S5=O3Q1:Q10Q19Q5<O2Q10Q5<Q4RO2O2O2eQ3{f0O6Q1DQ15Q16Q1TQ4=O1S5>Q5=O3Q1:Q10Q19Q5>O2Q10Q5>Q4TO2O2O2eQ2WQ3^Q3}Q3^Q10Q1XQ4UO2Q10Q11Q12O1Q1JQ3PQ1WQ13f1O1Q11Q12O1O2Q3YQ3ZQ1Jf1O1Q11Q12O1O2f1O2O2O1O2pB1000pB0128Q2WQ16Q41Q16Q10Q1XQ1RfCO1O2Q10Q11Q12O1Q3Zf1Q11Q12O1O2O2S5?pB1000pB0120Q10Q1XQ1RfBO1O2Q16Q2qQ2\O1Q2rQ2\O1Q4VQ2wQ16O1Q2xQ2yQ16O1Q2zQ2{Q2{Q2|Q4YQ36Q2{O1Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q3<Q3>Q4oO4Q34O7O8Q3CQ3GpB2121pB2122pB2123pB0124S5@Q16Q4^Q5?pB1000pB1124S5Af0Q1JQ14fxO1O1fsO2pB2127pB0000Q1JfBO1fhO6Q10Q1XQ4cO2Q10Q11Q12O1Q1JQ3PQ1WQ13Q3_Q1JfCO1fCO2S5BO1Q11Q12O1O2Q3YQ3ZQ1JQ5BO1Q11Q12O1O2Q5BO2O2O1O2pB1000eQ3{f0O6Q10Q1XQ4dO2Q10Q11Q12O1Q1JQ14Q1cQ3PQ1WQ13Q14Q40O1S5CO1Q11Q12O1O2Q3YQ3ZQ1JQ5CO1Q11Q12O1O2Q5CO2O2Q40O2O1O1O2pB1000eQ2WQ3^Q3}Q3^Q15Q16Q1PQ3~O1Q1PQ14fwO1O1S5DO3pB0128Q2WQ16Q1PQ14fvO1O1S5EQ16Q15Q16f0Q5DO3pB0120Q3DQ16Q5EO2Q1PfBO1fPO6Q15Q16Q1PQ4:O1Q5EO3eQ3{f0O6Q15Q16Q1PQ4=O1Q5EO3eO?i2=2FLpB012=i2>2G5pB012>i2?2G4pB012?i2@2G3pB012@i2A2G2pB012Ai2B2G1pB012Bf4f3f2f1f0O5i2C6rf_cfgi2D7rf_wrapi2E5rf_ini2F7rf_donei2G6rf_tinn200100001015112C12D12E12F12Gi2H1HpB012Hf1f0O2n2001000010121000000i2I1apB212IQ3yfgQ1cQ3PQ1WQ13Q3`O1Q11Q12O1O2Q3YQ3ZQ3aQ11Q12O1O2Q3`O2O2Q3[O2S5FQ2WQ16Q1JQ14fgO1O1S5GQ16Q3\fhQ1cQ3PQ1WQ13f4O1Q11Q12O1O2S5HQ3YQ43f4O2O2Q3UO2O2pB0120Q2WQ16Q13Q14fgO1O1S5IQ16Q3\fhQ1cQ3PQ45Q3YQ3ZQ1JQ14fhO1O1S5JQ11Q12O1O2S5Kf4O2O2Q3UO2O2pB0120Q48fgQ1cQ3PQ1WQ5IQ11Q12O1O2Q3YQ3ZQ5GQ11Q12O1O2S5Lf3O2O2Q3[O2Q3DQ3lQ3LfgO1O2Q3DQ16Q3nfgO1O2Q3DQ2rQ16O1Q3pQ3qfgO1O1O2Q3DQ2rQ16O1Q3sQ3qfgO1O1O2Q3DQ16Q3uQ3qfgO1O1O2O7Q13f3O1fUO6Q1Jf3O1fYO6Q3\fgQ1cQ3PQ1WQ13f3O1Q11Q12O1O2Q3YQ3ZQ1Jf3O1Q11Q12O1O2f3O2O2S5MQ3[O2O2eQ3\fgQ5FO2eQ2WQ1HQ1IQ14fgO1O1S5NQ1HQ15Q1Hf0Q1IQ14fhO1O1O3pB0120Q3DQ1HQ5NO2Q1If3O1f]O6Q15Q1HQ1IQ5MO1Q5NO3eQ15Q1HQ1IQ14Q5FO1S5OO1Q5NO3eQ2WQ16Q1NQ14fgO1O1S5PQ16Q15Q16f0Q1NQ14fhO1O1O3pB0120Q3DQ16Q5PO2Q1Nf3O1fMO6Q15Q16Q1NQ5MO1Q5PO3eQ15Q16Q1NQ5OO1Q5PO3eQ2WQ16Q5GQ16Q1DQ15Q16Q17f4O1Q19O3Q1:Q15Q16Q17f4O1Q11Q12O1O3Q4BO2O2pB0120Q2WQ16Q17Q14fgO1O1Q16Q1DQ4CQ1:Q2XQ10Q11Q12O1Q5KO2O2O2pB0120Q4JQ4Of0Q10Q11Q12O1Q1GQ1;fhO1O1O2Q10Q11Q12O1Q1Jf4O1O2S5QQ17f4O1Q5JQ17Q14fhO1O1f3fJfbfcfeO:pB2127Q17f3O1fIO6Q1Jf3O1fYO6Q1DQ15Q16Q17Q5MO1S5RQ19O3Q1:Q15Q16Q5RQ11Q12O1O3Q10Q11Q12O1Q1JQ5MO1S5SO2O2O2eQ1DQ15Q16Q17Q5OO1S5TQ19O3Q1:Q15Q16Q5TQ11Q12O1O3Q10Q11Q12O1Q1JQ5OO1S5UO2O2O2eQ4]Q4af0Q10Q1Rf4O1Q13Q14fhO1O1S5VO2Q1Rf4O1f6O3pB2127Q1:Q10Q19Q1RQ5MO1S5WO2Q10Q5WQ1AO2O2eQ1:Q10Q19Q1RQ5OO1S5XO2Q10Q5XQ1AO2O2eQ2WQ16Q1RQ14fgO1O1Q4gQ4hQ4if0Q1:Q10Q19Q1BQ1;fhO1O1S5YO2Q10Q5YQ1AO2O2Q1RQ14fhO1O1fdO3pB2127Q1Qf3O1f=O6Q1:Q10Q19Q1QQ5MO1S5ZO2Q10Q5ZQ1AO2O2eQ1:Q10Q19Q1QQ5OO1S5[O2Q10Q5[Q1AO2O2eQ2WQ16Q5GQ16Q15Q16Q3ZQ43Q5HO2Q3ZQ5JQ5VO2S5\O3pB0120Q2WQ16Q5IQ16Q15Q16Q3ZQ5KQ45O2Q5\O3pB0120Q4pQ4rf0Q5VQ5JO2pB2127Q13f3O1fUO6Q1Jf3O1fYO6Q15Q16Q3ZQ5SQ13Q5MO1S5]O2Q3ZQ5GQ5IO2S5^O3eQ15Q16Q3ZQ5UQ13Q5OO1S5_O2Q5^O3eQ2WQ16Q5GQ16Q10Q5KQ43O2pB0120Q4vQ16Q10Q4wQ5LO4Q1Jf3O1fYO6Q10Q5LQ5SO2eQ10Q5LQ5UO2eQ2WQ16Q5IQ4xQ4zQ4{f0Q5VffO2pB2127Q13f3O1fUO6Q10Q19Q5]O2eQ10Q19Q5_O2eQ2WQ16Q5GQ16Q1DQ15Q16Q1Mf4O1Q1MQ14fhO1O1S5`O3Q1:Q10Q5JQ1Mf4O1O2Q10Q1Mf4O1Q43O2O2O2pB0120Q2WQ16Q1MQ14fgO1O1S5aQ16Q1DQ15Q16f0Q5`O3Q1:Q10Q5Jf0O2Q10f0Q5KO2O2O2pB0120p-0Q16Q2qQ2\O1Q2rQ2\O1Q4VQ2wQ16O1Q37Q2yQ16O1Q2zQ2{Q2{Q2|Q2}Q2yQ16O1Q2zQ2{Q2{Q2|Q2~Q16Q33Q32Q33O4Q34O7Q4ZO7Q3CQ3GpB2121pB2122pB2123pB0124pB0129p-0Q16Q1DQ15Q16f0f0O3f1O2pB1124pB1129f0Q1:Q10Q5JQ5`O2Q10Q5`Q5KO2O2Q5`O2pB2127Q1Mf3O1fQO6Q1Jf3O1fYO6Q1DQ15Q16Q1MQ5MO1S5bQ5aO3Q1:Q10Q5GQ5bO2Q10Q5bQ5SO2O2O2eQ1DQ15Q16Q1MQ5OO1S5cQ5aO3Q1:Q10Q5GQ5cO2Q10Q5cQ5UO2O2O2eQ2WQ16Q5GQ16Q1DQ15Q16Q1Tf4O1Q1TQ14fhO1O1S5dO3Q1:Q10Q19Q1Tf4O1O2Q10Q1Tf4O1Q43O2O2O2pB0120Q5:Q5;f0Q5QQ1EQ1;fhO1O1Q17f4O1Q5JQ5dQ1Tf4O1f3f5fJfeO:pB2127Q1Jf3O1fYO6Q1DQ15Q16Q1TQ5MO1S5eQ1TQ14fgO1O1S5fO3Q1:Q10Q19Q5eO2Q10Q5eQ5SO2O2O2eQ1DQ15Q16Q1TQ5OO1S5gQ5fO3Q1:Q10Q19Q5gO2Q10Q5gQ5UO2O2O2eQ2WQ16Q5GQ16Q10Q1XQ1Rf4O1O2Q5?pB1000pB0120Q10Q1XQ1Rf3O1O2Q5@Q5Af0Q1JQ14fiO1O1fdO2pB2127pB0000Q1Jf3O1fYO6Q10Q1XQ5WO2Q10Q11Q12O1Q1JQ3PQ5HQ3YQ3ZQ1Jf4O1Q11Q12O1O2f4O2O2O1O2pB1000eQ10Q1XQ5XO2Q10Q11Q12O1Q1JQ14Q1cQ3PQ1WQ13Q3bO1Q11Q12O1O2Q3YQ3ZQ3cQ11Q12O1O2Q3bO2O2Q3UO2O1O1O2pB1000eQ2WQ16Q1PQ14fgO1O1S5hQ16Q15Q16f0Q1PQ14fhO1O1O3pB0120Q3DQ16Q5hO2Q1Pf3O1fAO6Q15Q16Q1PQ5MO1Q5hO3eQ15Q16Q1PQ5OO1Q5hO3eO?i2J1bn0112J01020101pB212Ji2K2ttpB212KQ1afeQ1cQ3PQ1WQ13Q14Q3EQ3QQ3OQ3EQ3NQ3JQ1IQ14Q1cf1feO2S5iO1S5jQ1WQ1JQ5jO1Q11Q12O1O2O2Q3KQ3LQ5iO1O1Q3MQ5iO1O3S5kO3Q3RQ19Q3SQ3TQ3EQ3NQ5kO3Q5iO2S5lO2Q5ln0100000020000S5mO1S5nO1Q11Q12O1O2Q3YQ3ZQ1JQ5nO1Q11Q12O1O2Q5nO2O2Q5mO2O2S5oeQ5oeQ1afeQ1bQ5iO1O2ei2L3HmapB212Li2M2l2pB212Mi2N3FmspB012Ni2O3FmlpB012Of1f0O2n2101000000121000000pB012Hi2P3FpmpB012Pf1f0O2n2011000000121000000pB012Hi2Q3FplpB012Qf1f0O2n2011000000121000000pB012Hi2R3FwspB012Rf1f0O2n2011000000121000000pB012Hi2S4FinspB012Sf1f0O2n2011000000121000000pB012Hi2T3FmapB012Tf1f0O2n2011000000121000000pB012Hi2U3FhwpB012Uf1f0O2n2011000000121000000pB012Hi2V3FbspB012Vf1f0O2n2011000000121000000pB012Hi2W3FlapB012Wf1f0O2n2011000000121000000pB012Hi2X3FsspB012Xf1f0O2n2011000000121000000pB012Hi2Y2FwpB012Yf1f0O2n2011000000121000000pB212Ii2Z4Hma0pB212Zi2[4Hss0pB212[i2\4Hml0pB212\i2]4Hma2pB012]i2^4Hla1pB012^i2_2HmpB012_i2`2p0pB012`o").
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
