(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintStored.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 4 of its 625 lines of code are new or changed and 3 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored7.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeL2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL2.RefDeflSafeL0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateTaintBits.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateTaintBits.DeflateTaintLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintStored () := "I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel3REL00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZBDeflateTaintStored9StoredRel3HWcC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeL2=RefDeflSafeL02SII47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeL2=RefDeflSafeL08SI_factsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflateRel3dwf00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI12DX00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI12SV00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored67st_wupdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflateRel5df_wlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel5r_winC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel3aeqC56Stdlib6ZArith6BinInt1Z3maxC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel3WHIC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel7r_cleanC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel5cleanC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel?clean_eq_fieldTK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;set_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk3MINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4bool01C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z8leb_specI47Corelib4Init9Datatypes8BoolSpec00I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7zlengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRelCrel_set_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel>rel_set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel@rel_set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel>rel_set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel?rel_set_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel7aeq_updC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decI47Corelib4Init6Specif7sumbool00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBitsAarr_slice_length'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel=aeq_blit_selfK46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z8ltb_specK47Corelib4Init9Datatypes4bool02I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ZProg3blkI47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeL2=RefDeflSafeL02SFC47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes3fstK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored69st_slide3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).






Lemma flush_pending_rel0 W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 ->
  0 <= cs_avail_out (ds_strm s1) -> 0 <= ds_pending s1 -> ds_pending (bi_flush s1) < 2 ^ 32 ->
  ds_pending_out s1 + ds_pending (bi_flush s1) <= arr_len (ds_pending_buf s1) ->
  (cs_avail_out (ds_strm s1) = 0 \/ (ds_pending_out s1 = 0 /\ forall i, 0 <= i < ds_pending s1 -> B i)) ->
  REL W C (Bx B (ds_pending s1) (ds_pending (bi_flush s1))) bnd ms pm (flush_pending s1) (flush_pending s2).
Proof.
  intros R A0 P0 P32 HL PB.
  pose proof (bi_flush_rel _ _ _ _ _ _ _ _ R) as R'.
  pose proof (bi_flush_pending_le s1) as PL1.
  pose proof (k_bi_flush ds_strm true true keeps_strm eq_refl s1) as Est.
  pose proof (k_bi_flush ds_pending_out true true keeps_pending_out eq_refl s1) as Epo.
  pose proof (bi_flush_len s1) as Ebl.
  unfold flush_pending, tr_flush_bits.
  set (s1' := bi_flush s1) in *. clearbody s1'. set (s2' := bi_flush s2) in *. clearbody s2'.
  rel_fields R'. rewrite Est, Epo in *.
  rewrite (wrap32_id (ds_pending s1')) by lia.
  set (len := if cs_avail_out (ds_strm s1) <? ds_pending s1' then cs_avail_out (ds_strm s1) else ds_pending s1').
  assert (Hlen : len = Z.min (cs_avail_out (ds_strm s1)) (ds_pending s1')) by (subst len; destruct (Z.ltb_spec (cs_avail_out (ds_strm s1)) (ds_pending s1')); lia).
  clearbody len.
  destruct (Z.eqb_spec len 0) as [L0|L0]; [exact R'|].
  assert (ES : arr_slice (ds_pending_buf s2') (ds_pending_out s1) len = arr_slice (ds_pending_buf s1') (ds_pending_out s1) len).
  { destruct PB as [A00|[PO HB]]; [exfalso; lia|]. rewrite PO.
    symmetry. apply (aeq_slice _ _ _ _ _ (r_pb _ _ _ _ _ _ _ _ R')); try lia.
    intros k Hk. unfold Bx. destruct (Z_lt_le_dec (0 + k) (ds_pending s1)); [left; apply HB; lia|right; lia]. }
  rewrite ES. unfold cs_emit. dsr. rel_fields R'.
  destruct (Z.eqb_spec (ds_pending s1' - len) 0); dsr; rel_fields R'.
  - match goal with |- REL _ _ _ _ _ _ (set_pending_out (set_pending (set_strm (set_pending_out s1' ?a) ?st) ?p) ?po) _ =>
      pose proof (rel_upd3 _ _ _ _ _ _ _ _ st p po (rel_set_pending_out _ _ _ _ _ _ _ _ a R')) as RR end.
    exact RR.
  - match goal with |- REL _ _ _ _ _ _ (set_pending (set_strm (set_pending_out s1' ?a) ?st) ?p) _ =>
      pose proof (rel_set_pending _ _ _ _ _ _ _ _ p (rel_set_strm _ _ _ _ _ _ _ _ st (rel_set_pending_out _ _ _ _ _ _ _ _ a R'))) as RR end.
    exact RR.
Qed.


Lemma read_buf_window_rel0 W C B bnd ms pm s1 s2 off n :
  REL W C B bnd ms pm s1 s2 -> 0 <= cs_avail_in (ds_strm s1) -> 0 <= n ->
  let r1 := read_buf s1 (RB_window off) n in let r2 := read_buf s2 (RB_window off) n in
  snd r1 = snd r2 /\ ds_strm (fst r1) = ds_strm (fst r2)
  /\ REL (fun i => W i \/ off <= i < off + snd r1) C B bnd ms pm (fst r1) (fst r2).
Proof.
  intros R AIN Hn. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  unfold read_buf, cs_emit. cbv zeta. dsr. rel_fields R.
  set (len := if n <? cs_avail_in (ds_strm s1) then n else cs_avail_in (ds_strm s1)).
  destruct (Z.eqb_spec len 0) as [L0|L0].
  - cbn [fst snd]. split; [reflexivity|]. split; [rel_fields R; reflexivity|].
    eapply rel_weaken; [exact R| intros i [Hi|Hi]; [exact Hi|lia] | auto | lia].
  - cbn [fst snd]. dsr. set (bytes := arr_slice _ _ len).
    assert (Hlen : 0 <= len <= n) by (unfold len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s1))); lia).
    split; [reflexivity|]. split; [reflexivity|].
    assert (BL : zlength bytes = len) by (unfold bytes; rewrite arr_slice_length; lia).
    set (st' := cset_total_in _ _). clearbody st'.
    apply rel_set_strm. eapply rel_set_window; [exact R|].
    eapply aeq_mono; [apply aeq_upd; exact (r_win _ _ _ _ _ _ _ _ R)|]. intros i [Hi|Hi]; [left; exact Hi|right; rewrite BL; exact Hi].
Qed.


Lemma read_buf_next_out_shape s s' n : ds_strm s' = ds_strm s -> ds_wrap s' = ds_wrap s ->
  exists st k, read_buf s RB_next_out n = (set_strm s st, k) /\ read_buf s' RB_next_out n = (set_strm s' st, k).
Proof.
  intros E1 E2. unfold read_buf. cbv zeta. rewrite E1, E2.
  destruct (_ =? 0).
  - exists (ds_strm s), 0. split; [destruct s; reflexivity|]. rewrite <- E1. destruct s'; reflexivity.
  - eexists _, _. split; reflexivity.
Qed.





Section CleanScalars.
  Variable W : Z -> Prop.
Variable C : Z -> Prop.
Variable B : Z -> Prop.
Variable bnd : Z.
Variable ms : bool.
Variable pm : bool.
Variable s1 : deflate_state.
Variable s2 : deflate_state.
  Hypothesis R : REL W C B bnd ms pm s1 s2.
  Let EC := r_clean _ _ _ _ _ _ _ _ R.
  Lemma rel_sb_hdr : sb_hdr s2 = sb_hdr s1. Proof. symmetry. apply (clean_eq_fieldT sb_hdr _ _ EC). reflexivity. Qed.
  Lemma rel_sb_left : sb_left s2 = sb_left s1. Proof. symmetry. apply (clean_eq_fieldT sb_left _ _ EC). reflexivity. Qed.
  Lemma rel_sb_len1 : sb_len1 s2 = sb_len1 s1. Proof. symmetry. apply (clean_eq_fieldT sb_len1 _ _ EC). reflexivity. Qed.
  Lemma rel_sb_len : sb_len s2 = sb_len s1. Proof. symmetry. apply (clean_eq_fieldT sb_len _ _ EC). reflexivity. Qed.
  Lemma rel_sb_lastv f : sb_lastv s2 f = sb_lastv s1 f. Proof. symmetry. apply (clean_eq_fieldT (fun s => sb_lastv s f) _ _ EC). reflexivity. Qed.
  Lemma rel_sb_brk f mb : sb_brk s2 f mb = sb_brk s1 f mb. Proof. symmetry. apply (clean_eq_fieldT (fun s => sb_brk s f mb) _ _ EC). reflexivity. Qed.
  Lemma rel_sb_broke f mb : sb_broke s2 f mb = sb_broke s1 f mb. Proof. symmetry. apply (clean_eq_fieldT (fun s => sb_broke s f mb) _ _ EC). reflexivity. Qed.
  Lemma rel_t_have : t_have s2 = t_have s1. Proof. symmetry. apply (clean_eq_fieldT t_have _ _ EC). reflexivity. Qed.
  Lemma rel_t_mb : t_mb s2 = t_mb s1. Proof. symmetry. apply (clean_eq_fieldT t_mb _ _ EC). reflexivity. Qed.
  Lemma rel_w_size : ds_w_size s2 = ds_w_size s1. Proof. symmetry. apply (clean_eq_fieldT ds_w_size _ _ EC). reflexivity. Qed.
  Lemma rel_window_size : ds_window_size s2 = ds_window_size s1. Proof. symmetry. apply (clean_eq_fieldT ds_window_size _ _ EC). reflexivity. Qed.
  Lemma rel_high_water : ds_high_water s2 = ds_high_water s1. Proof. symmetry. apply (clean_eq_fieldT ds_high_water _ _ EC). reflexivity. Qed.
  Lemma rel_matches : ds_matches s2 = ds_matches s1. Proof. symmetry. apply (clean_eq_fieldT ds_matches _ _ EC). reflexivity. Qed.
  Lemma rel_pending_buf_size : ds_pending_buf_size s2 = ds_pending_buf_size s1. Proof. symmetry. apply (clean_eq_fieldT ds_pending_buf_size _ _ EC). reflexivity. Qed.
  Lemma rel_WHI : WHI s2 = WHI s1. Proof. symmetry. apply (clean_eq_fieldT WHI _ _ EC). reflexivity. Qed.
End CleanScalars.

Lemma WHI_eq3 a b : ds_high_water b = ds_high_water a -> ds_strstart b = ds_strstart a -> ds_lookahead b = ds_lookahead a -> WHI b = WHI a.
Proof. intros E1 E2 E3. unfold WHI. rewrite E1, E2, E3. reflexivity. Qed.

Lemma dmode0_level s : dmode s = 0 -> ds_level s = 0.
Proof.
  unfold dmode. destruct (Z.eqb_spec (ds_level s) 0); [intros _; assumption|].
  destruct (_ =? _); [intros X; discriminate X|]. destruct (_ =? _); [intros X; discriminate X|]. destruct (_ <=? _); intros X; discriminate X.
Qed.

Lemma WHI_SF_LZS a b : SF b = SF a -> LZS b = LZS a -> WHI b = WHI a.
Proof.
  intros E1 E2. pose proof (SF_fields _ _ E1) as (_ & (_ & _ & _ & _ & _ & _ & Elook & _) & _).
  pose proof (LZS_fields _ _ E2) as (_ & Estr & _ & _ & Ehw). unfold WHI. rewrite Elook, Estr, Ehw. reflexivity.
Qed.





Section StoredRel.
  Variable c0 : cstrm.
Variable s01 : deflate_state.
Variable s02 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Variable C : Z -> Prop.
Variable bnd : Z.
Variable ms : bool.
Variable pm : bool.

  
  Definition HWc (W : Z -> Prop) (t : deflate_state) : Prop := forall i, i < WHI t -> W i.

  Local Ltac si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw :=
    pose proof (SI_facts c0 _ HC0 _ HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & Hins & Hinsw & Hhw).

  
  Lemma tsb_none_facts t lastv : 0 <= ds_bi_valid t <= 16 -> 0 <= ds_bi_buf t < 2 ^ 16 ->
    ds_pending (tr_stored_block t None 0 lastv) = tsb_hP t + 1 + 1 + 1 + 1 + 0
    /\ ds_pending_out (tr_stored_block t None 0 lastv) = ds_pending_out t
    /\ ds_strm (tr_stored_block t None 0 lastv) = ds_strm t
    /\ arr_len (ds_pending_buf (tr_stored_block t None 0 lastv)) = arr_len (ds_pending_buf t).
  Proof.
    intros Hbv Hbb. rewrite (tr_stored_block_eq t None 0 lastv Hbv Hbb). unfold tsb_tail. cbn [negb Z.eqb].
    rewrite upd4_pending, upd4_pending_buf. split; [reflexivity|].
    split; [unfold upd4; reflexivity|]. split; [unfold upd4; reflexivity|].
    unfold tsb_lenA. rewrite !arr_len_set. apply tsb_hA_len.
  Qed.

  Lemma sb_patch_facts a len :
    ds_pending (sb_patch a len) = ds_pending a /\ ds_pending_out (sb_patch a len) = ds_pending_out a
    /\ ds_strm (sb_patch a len) = ds_strm a /\ arr_len (ds_pending_buf (sb_patch a len)) = arr_len (ds_pending_buf a).
  Proof.
    unfold sb_patch. cbv zeta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    cbn [ds_pending_buf set_pending_buf]. rewrite !arr_len_set. reflexivity.
  Qed.

  Lemma sb_patch_rel W B a1 a2 len :
    REL W C B bnd ms pm a1 a2 -> REL W C B bnd ms pm (sb_patch a1 len) (sb_patch a2 len).
  Proof.
    intros R1. unfold sb_patch. cbv zeta. rewrite (rel_pending _ _ _ _ _ _ _ _ R1).
    eapply rel_set_pending_buf; [exact R1|]. repeat apply aeq_set_keep. exact (r_pb _ _ _ _ _ _ _ _ R1).
  Qed.

  Lemma emit1_rel W B t1 t2 :
    REL W C B bnd ms pm t1 t2 -> SI c0 s01 t1 -> sb_hdr t1 <= cs_avail_out (ds_strm t1) ->
    exists B', REL W C B' bnd ms pm (st_emit1 t1 flush) (st_emit1 t2 flush).
  Proof.
    intros R HS Hroom.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp). pose proof (df_bl _ D) as Hbl.
    unfold st_emit1. rewrite (rel_sb_lastv _ _ _ _ _ _ _ _ R flush), (rel_sb_len _ _ _ _ _ _ _ _ R).
    set (lastv := sb_lastv t1 flush). set (len := sb_len t1). clearbody lastv len.
    pose proof (tr_stored_block_rel0 W C bnd ms pm B t1 t2 None 0 lastv R ltac:(lia) ltac:(intros _; reflexivity)
                  ltac:(intros off HH; discriminate HH)) as R1.
    pose proof (tsb_none_facts t1 lastv ltac:(clear - Hbv; lia) Hbb) as (Fp & Fpo & Fst & Fbl).
    pose proof (tsb_hP_range t1) as HP. rewrite Hp in HP.
    set (a1 := tr_stored_block t1 None 0 lastv) in *. set (a2 := tr_stored_block t2 None 0 lastv) in *.
    clearbody a1 a2. rewrite Hp in R1.
    pose proof (sb_patch_rel W _ a1 a2 len R1) as R2.
    pose proof (sb_patch_facts a1 len) as (Gp & Gpo & Gst & Gbl).
    set (b1 := sb_patch a1 len) in *. set (b2 := sb_patch a2 len) in *. clearbody b1 b2.
    exists (Bx (Bx B 0 (ds_pending a1)) (ds_pending b1) (ds_pending (bi_flush b1))).
    pose proof (bi_flush_pending_le b1) as BFL.
    apply (flush_pending_rel0 _ _ _ _ _ _ _ _ R2).
    - rewrite Gst, Fst. exact (proj1 Hao).
    - rewrite Gp, Fp. clear - HP. lia.
    - rewrite Gp, Fp in BFL. clear - HP BFL. lia.
    - rewrite Gpo, Fpo, Hpo, Gbl, Fbl, Hbl. rewrite Gp, Fp in BFL. clear - HP Sl BFL. lia.
    - right. split; [rewrite Gpo, Fpo; exact Hpo|]. intros i Hi. unfold Bx. right. rewrite Gp in Hi. exact Hi.
  Qed.

  
  Lemma lcopy_rel W B t1 t2 l :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 ->
    0 <= l -> 0 <= ds_block_start t1 -> ds_block_start t1 + l <= ds_strstart t1 ->
    ds_strstart t1 + ds_lookahead t1 <= arr_len (ds_window t1) -> 0 <= ds_lookahead t1 ->
    REL W C B bnd ms pm (st_lcopy t1 l) (st_lcopy t2 l).
  Proof.
    intros R HW Hl Hb0 Hbl Hwl Hlk. unfold st_lcopy.
    rewrite (rel_strm _ _ _ _ _ _ _ _ R), (rel_block_start _ _ _ _ _ _ _ _ R).
    assert (ES : arr_slice (ds_window t2) (ds_block_start t1) l = arr_slice (ds_window t1) (ds_block_start t1) l).
    { symmetry. apply (aeq_slice _ _ _ _ _ (r_win _ _ _ _ _ _ _ _ R)); [exact Hb0 | exact Hl | lia |].
      intros k Hk. apply HW. unfold WHI. lia. }
    rewrite ES. apply rel_set_block_start. apply rel_set_strm. exact R.
  Qed.

  
  Lemma rdo_rel W B t1 t2 n :
    REL W C B bnd ms pm t1 t2 -> REL W C B bnd ms pm (st_rdo t1 n) (st_rdo t2 n).
  Proof.
    intros R. unfold st_rdo. destruct (negb (n =? 0)); [|exact R].
    destruct (read_buf_next_out_shape t1 t2 n (rel_strm _ _ _ _ _ _ _ _ R) (rel_wrap _ _ _ _ _ _ _ _ R)) as (st & k & E1 & E2).
    rewrite E1, E2. dsr. apply rel_set_strm, rel_set_strm. exact R.
  Qed.

  
  Lemma trip_rel W B t1 t2 mb :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> sb_broke t1 flush mb = false ->
    (exists B', REL W C B' bnd ms pm (st_trip t1 flush) (st_trip t2 flush))
    /\ WHI (st_trip t1 flush) = WHI t1 /\ SF (st_trip t1 flush) = SF t1.
  Proof.
    intros R HW HS Hb.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    pose proof Hb as Hb'. unfold sb_broke in Hb. apply Bool.orb_false_iff in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb.
    pose proof (sb_len_range t1 ltac:(clear - Hai; lia) Hb) as (Rl1 & Rl2 & Rl3).
    pose proof (sb_len1_eq t1 ltac:(clear - Hai; lia)) as (_ & _ & Rl4).
    assert (Eleft : sb_left t1 = ds_strstart t1 - ds_block_start t1) by (unfold sb_left; apply wrap32_id; clear - Hbs Hstr Sw; lia).
    unfold st_trip. rewrite (rel_sb_left _ _ _ _ _ _ _ _ R), (rel_sb_len _ _ _ _ _ _ _ _ R).
    pose proof (emit_stage c0 s01 flush HC0 t1 HS Hb) as E. cbv zeta in E. destruct E as (HS3 & ESF3 & ELZ3 & Ebs3 & Eao3 & Eai3 & Eni3 & Ein3).
    pose proof (LZS_fields _ _ ELZ3) as (Ew3 & Estr3 & _).
    pose proof (WHI_SF_LZS _ _ ESF3 ELZ3) as EW3.
    destruct (emit1_rel W B t1 t2 R HS Hb) as [B3 R3].
    pose proof (SI_facts c0 _ HC0 _ HS3) as (D3 & _ & _ & _ & _ & _ & Hl03 & _).
    set (t3 := st_emit1 t1 flush) in *. set (t3' := st_emit1 t2 flush) in *. clearbody t3 t3'.
    unfold st_copy. rewrite Eleft in Rl4 |- *.
    destruct (Z.eqb_spec (ds_strstart t1 - ds_block_start t1) 0) as [L0|L0]; cbn [negb fst snd].
    - split; [exists B3; apply rdo_rel; exact R3|].
      destruct (Z.eq_dec (sb_len t1) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. exact (conj EW3 ESF3).
      + pose proof (rdo_stage c0 s01 HC0 t3 (sb_len t1) HS3 ltac:(rewrite Eai3; clear - Rl1 Rl3 Rl4 L0 N0; lia) ltac:(rewrite Eao3; exact Rl2)) as RS. cbv zeta in RS.
        destruct RS as (_ & ESF5 & ELZ5 & _). rewrite (WHI_SF_LZS _ _ ESF5 ELZ5), ESF5. exact (conj EW3 ESF3).
    - set (l := lc_len (ds_strstart t1 - ds_block_start t1) (sb_len t1)).
      assert (Hl : 0 <= l <= sb_len t1 /\ l <= ds_strstart t1 - ds_block_start t1 /\ sb_len t1 - l <= cs_avail_in (ds_strm t1)).
      { subst l. unfold lc_len. destruct (Z.ltb_spec (sb_len t1) (ds_strstart t1 - ds_block_start t1)) as [l0|l0]; clear - l0 Rl1 Rl3 Rl4 Hbs Hai; lia. }
      pose proof (lcopy_stage c0 s01 HC0 t3 l HS3 ltac:(clear - Hl; lia) ltac:(rewrite Ebs3, Estr3; clear - Hl; lia) ltac:(rewrite Eao3; clear - Hl Rl2; lia)) as CS. cbv zeta in CS.
      destruct CS as (HS4 & ESF4 & ELZ4 & _ & Eao4 & Eai4 & _).
      pose proof (lcopy_rel W B3 t3 t3' l R3 ltac:(unfold HWc; rewrite EW3; exact HW) ltac:(clear - Hl; lia) ltac:(rewrite Ebs3; clear - Hbs; lia)
                    ltac:(rewrite Ebs3, Estr3; clear - Hl; lia) ltac:(rewrite Estr3, Ew3, Hl03, (df_wl _ D); clear - Hstr; lia) ltac:(rewrite Hl03; lia)) as R4.
      pose proof (WHI_SF_LZS _ _ ESF4 ELZ4) as EW4.
      set (t4 := st_lcopy t3 l) in *. set (t4' := st_lcopy t3' l) in *. clearbody t4 t4'.
      split; [exists B3; apply rdo_rel; exact R4|].
      destruct (Z.eq_dec (sb_len t1 - l) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. rewrite EW4, ESF4. exact (conj EW3 ESF3).
      + pose proof (rdo_stage c0 s01 HC0 t4 (sb_len t1 - l) HS4 ltac:(rewrite Eai4, Eai3; clear - Hl N0; lia) ltac:(rewrite Eao4, Eao3; clear - Hl Rl2; lia)) as RS. cbv zeta in RS.
        destruct RS as (_ & ESF5 & ELZ5 & _). rewrite (WHI_SF_LZS _ _ ESF5 ELZ5), EW4, ESF5, ESF4. exact (conj EW3 ESF3).
  Qed.

  
  Lemma loop_rel fuel : forall W B t1 t2 mb,
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> SI c0 s02 t2 ->
    let r1 := deflate_stored_loop fuel t1 flush mb in let r2 := deflate_stored_loop fuel t2 flush mb in
    snd r1 = snd r2 /\ (exists B', REL W C B' bnd ms pm (fst r1) (fst r2)) /\ HWc W (fst r1)
    /\ SI c0 s01 (fst r1) /\ SI c0 s02 (fst r2) /\ SF (fst r1) = SF t1.
  Proof.
    induction fuel as [|f IH]; intros W B t1 t2 mb R HW HS1 HS2.
    - cbn [deflate_stored_loop fst snd]. split; [reflexivity|]. split; [exists B; exact R|]. split; [exact HW|]. split; [exact HS1|]. split; [exact HS2|reflexivity].
    - cbv zeta. rewrite !sloop_S'. rewrite (rel_sb_broke _ _ _ _ _ _ _ _ R), (rel_sb_lastv _ _ _ _ _ _ _ _ R).
      destruct (sb_broke t1 flush mb) eqn:Hb.
      { cbn [fst snd]. split; [reflexivity|]. split; [exists B; exact R|]. split; [exact HW|]. split; [exact HS1|]. split; [exact HS2|reflexivity]. }
      pose proof (trip_rel W B t1 t2 mb R HW HS1 Hb) as [[B' R'] [EW ESF]].
      pose proof (trip_stage c0 s01 flush HC0 t1 mb HS1 Hb) as T1. cbv zeta in T1. destruct T1 as [HS1' _].
      pose proof (trip_stage c0 s02 flush HC0 t2 mb HS2 ltac:(rewrite (rel_sb_broke _ _ _ _ _ _ _ _ R); exact Hb)) as T2. cbv zeta in T2. destruct T2 as [HS2' _].
      assert (HW' : HWc W (st_trip t1 flush)) by (unfold HWc; rewrite EW; exact HW).
      destruct (sb_lastv t1 flush =? 0).
      + specialize (IH W B' _ _ mb R' HW' HS1' HS2'). cbv zeta in IH. rewrite ESF in IH. exact IH.
      + cbn [fst snd]. split; [reflexivity|]. split; [exists B'; exact R'|]. split; [exact HW'|]. split; [exact HS1'|]. split; [exact HS2'|exact ESF].
  Qed.

  
  Lemma wupd_rel W B t1 t2 used :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> 0 <= used <= cs_next_in (ds_strm t1) ->
    exists W', REL W' C B bnd ms pm (st_wupd t1 used) (st_wupd t2 used) /\ HWc W' (st_wupd t1 used).
  Proof.
    ltac2:(KReplay.run1 (kr_t_DeflateTaintStored ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10p-0pB1000Q10p-0pB1000g000NS11Q11Q10g0022S12f4p,1Cf3p,3bndp,2msp,2pmf2f1O8g003OS13f5f3O2g0057p,2c0p,3s01f4O3g006]S14g0078S15g007TS16f3O2S17Q15f3g0082S18g009QS19f5O1O1O2O2g00:mp,2c0p,3s01p,3HC0f6f1O5Q14g00<YS1:f6O1Q14g00>4S1;f6O1Q14g00?NS1<p,2c0f6O2Q14Q14Q15g00@hS1=g00AFS1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>g00AkS1?O1O1S1@O1O1S1AO1S1BO1S1CO1O1O1S1DO1S1Eg00BPS1Ff6O1O2Q15Q1Ff6O1Q1=Q1>Q1>Q1>Q1>Q1>Q1>Q1DO1O1S1GO1O1O1O1O1S1HO2O2Q14Q14Q15Q1=Q1GO1S1Ig00CnS1Jf6O1O2Q15Q1Jf6O1Q1HO2O2Q14g00EQS1KQ10g00EkS1Lf6O1g00GSS1MQ1Jf6O1Q1=Q1@O1S1NO2O3Q14Q1KQ10g00H0S1Of6O1Q16O3Q14Q14Q15Q16g00IQS1Pf6O1O2Q15Q1Pf6O1g00K4S1Qf6O1O2O2Q14Q1KQ10g00LTS1Rf6O1Q16O3Q14Q14Q15Q16g00N4S1Sf6O1O2Q15Q1Sf6O1Q1=Q1>Q1?O1O1S1TO2O2Q14Q15Q1Qf6O1Q1MQ1TQ1Ff6O1O2S1UO2Q14Q1KQ10g00OSS1Vf6O1Q1UO3Q14Q14Q15Q16g00Q6S1Wf6O1O2Q15Q1Wf6O1Q1TO2O2Q14Q1KQ10g00RRS1Xf6O1Q16O3Q14Q14Q15Q16g00T5S1Yf6O1O2Q15Q1Yf6O1Q1=g00UUS1ZQ1ZQ1?O1O1S1[O1S1\O2O2Q14Q14Q15Q16g00V:S1]f6O1O2g00WXS1^Q1]f6O1g00X4S1_Q1TQ1=Q1AO1O2S1`O2O2Q14Q14Q15Q16g00XQS1aQ19f6O1O1S1bO2Q1^Q1bQ1_Q1TQ1=Q1BO1O2S1cO2O2Q14Q14Q15Q16g00Z2S1dQ19f6O1O1S1eO2Q1^Q1eQ1cO2O2Q14Q14Q15Q16g00[RS1ff6O1O2Q15Q1ff6O1Q1Qf6O1O2O2Q14Q15Q1ff6O1Q1Ff6O1O2Q14Q15Q16g00]0S1gf6O1O2Q1^Q1gf6O1Q1_Q1TQ1=Q1CO1S1hO2S1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q1:f7O1Q14Q1;f7O1Q14Q1<p,2c0f7O2Q14Q14Q15Q1EQ1Ff7O1O2Q15Q1Ff7O1Q1HO2O2Q14Q14Q15Q1IQ1Jf7O1O2Q15Q1Jf7O1Q1HO2O2Q14Q1KQ10Q1Lf7O1Q1MQ1Jf7O1Q1NO2O3Q14Q1KQ10Q1Of7O1Q16O3Q14Q14Q15Q16Q1Pf7O1O2Q15Q1Pf7O1Q1Qf7O1O2O2Q14Q1KQ10Q1Rf7O1Q16O3Q14Q14Q15Q16Q1Sf7O1O2Q15Q1Sf7O1Q1TO2O2Q14Q15Q1Qf7O1Q1MQ1TQ1Ff7O1O2S1jO2Q14Q1KQ10Q1Vf7O1Q1jO3Q14Q14Q15Q16Q1Wf7O1O2Q15Q1Wf7O1Q1TO2O2Q14Q1KQ10Q1Xf7O1Q16O3Q14Q14Q15Q16Q1Yf7O1O2Q15Q1Yf7O1Q1\O2O2Q14Q14Q15Q16Q1]f7O1O2Q1^Q1]f7O1Q1`O2O2Q14Q14Q15Q16Q1aQ19f7O1O1S1kO2Q1^Q1kQ1cO2O2Q14Q14Q15Q16Q1dQ19f7O1O1S1lO2Q1^Q1lQ1cO2O2Q14Q14Q15Q16Q1ff7O1O2Q15Q1ff7O1Q1Qf7O1O2O2Q14Q15Q1ff7O1Q1Ff7O1O2Q14Q15Q16Q1gf7O1O2Q1^Q1gf7O1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2g00^RS1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cf:p,3bndp,2msp,2pmg00^lS1nf9f7O2S1oQ1nf8f7O2O8Q13f0Q1oO2O2i202W'pB0120O2f0Q1:f9O1Q14Q1;f:O1Q14Q1<p,2c0f:O2Q14Q14Q15Q1EQ1Ff:O1O2Q15Q1Ff:O1Q1HO2O2Q14Q14Q15Q1IQ1Jf:O1O2Q15Q1Jf:O1Q1HO2O2Q14Q1KQ10Q1Lf:O1Q1MQ1Jf:O1Q1NO2O3Q14Q1KQ10Q1Of:O1Q16O3Q14Q14Q15Q16Q1Pf:O1O2Q15Q1Pf:O1Q1Qf:O1O2O2Q14Q1KQ10Q1Rf:O1Q16O3Q14Q14Q15Q16Q1Sf:O1O2Q15Q1Sf:O1Q1TO2O2Q14Q15Q1Qf:O1Q1MQ1TQ1Ff:O1O2S1pO2Q14Q1KQ10Q1Vf:O1Q1pO3Q14Q14Q15Q16Q1Wf:O1O2Q15Q1Wf:O1Q1TO2O2Q14Q1KQ10Q1Xf:O1Q16O3Q14Q14Q15Q16Q1Yf:O1O2Q15Q1Yf:O1Q1\O2O2Q14Q14Q15Q16Q1]f:O1O2Q1^Q1]f:O1Q1`O2O2Q14Q14Q15Q16Q1aQ19f:O1O1S1qO2Q1^Q1qQ1cO2O2Q14Q14Q15Q16Q1dQ19f:O1O1S1rO2Q1^Q1rQ1cO2O2Q14Q14Q15Q16Q1ff:O1O2Q15Q1ff:O1Q1Qf:O1O2O2Q14Q15Q1ff:O1Q1Ff:O1O2Q14Q15Q16Q1gf:O1O2Q1^Q1gf:O1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q1;f;O1Q14Q1<p,2c0f;O2Q14Q14Q15Q1EQ1Ff;O1O2Q15Q1Ff;O1Q1HO2O2Q14Q14Q15Q1IQ1Jf;O1O2Q15Q1Jf;O1Q1HO2O2Q14Q1KQ10Q1Lf;O1Q1MQ1Jf;O1Q1NO2O3Q14Q1KQ10Q1Of;O1Q16O3Q14Q14Q15Q16Q1Pf;O1O2Q15Q1Pf;O1Q1Qf;O1O2O2Q14Q1KQ10Q1Rf;O1Q16O3Q14Q14Q15Q16Q1Sf;O1O2Q15Q1Sf;O1Q1TO2O2Q14Q15Q1Qf;O1Q1MQ1TQ1Ff;O1O2S1sO2Q14Q1KQ10Q1Vf;O1Q1sO3Q14Q14Q15Q16Q1Wf;O1O2Q15Q1Wf;O1Q1TO2O2Q14Q1KQ10Q1Xf;O1Q16O3Q14Q14Q15Q16Q1Yf;O1O2Q15Q1Yf;O1Q1\O2O2Q14Q14Q15Q16Q1]f;O1O2Q1^Q1]f;O1Q1`O2O2Q14Q14Q15Q16Q1aQ19f;O1O1S1tO2Q1^Q1tQ1cO2O2Q14Q14Q15Q16Q1dQ19f;O1O1S1uO2Q1^Q1uQ1cO2O2Q14Q14Q15Q16Q1ff;O1O2Q15Q1ff;O1Q1Qf;O1O2O2Q14Q15Q1ff;O1Q1Ff;O1O2Q14Q15Q16Q1gf;O1O2Q1^Q1gf;O1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cf>p,3bndp,2msp,2pmQ1nf=f;O2S1vQ1nf<f;O2O8Q13f0Q1vO2O2pB0120O2f0Q1;f=O1Q14Q1<p,2c0f>O2Q14Q14Q15Q1EQ1Ff>O1O2Q15Q1Ff>O1Q1HO2O2Q14Q14Q15Q1IQ1Jf>O1O2Q15Q1Jf>O1Q1HO2O2Q14Q1KQ10Q1Lf>O1Q1MQ1Jf>O1Q1NO2O3Q14Q1KQ10Q1Of>O1Q16O3Q14Q14Q15Q16Q1Pf>O1O2Q15Q1Pf>O1Q1Qf>O1O2O2Q14Q1KQ10Q1Rf>O1Q16O3Q14Q14Q15Q16Q1Sf>O1O2Q15Q1Sf>O1Q1TO2O2Q14Q15Q1Qf>O1Q1MQ1TQ1Ff>O1O2S1wO2Q14Q1KQ10Q1Vf>O1Q1wO3Q14Q14Q15Q16Q1Wf>O1O2Q15Q1Wf>O1Q1TO2O2Q14Q1KQ10Q1Xf>O1Q16O3Q14Q14Q15Q16Q1Yf>O1O2Q15Q1Yf>O1Q1\O2O2Q14Q14Q15Q16Q1]f>O1O2Q1^Q1]f>O1Q1`O2O2Q14Q14Q15Q16Q1aQ19f>O1O1S1xO2Q1^Q1xQ1cO2O2Q14Q14Q15Q16Q1dQ19f>O1O1S1yO2Q1^Q1yQ1cO2O2Q14Q14Q15Q16Q1ff>O1O2Q15Q1ff>O1Q1Qf>O1O2O2Q14Q15Q1ff>O1Q1Ff>O1O2Q14Q15Q16Q1gf>O1O2Q1^Q1gf>O1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q1<p,2c0f?O2Q14Q14Q15Q1EQ1Ff?O1O2Q15Q1Ff?O1Q1HO2O2Q14Q14Q15Q1IQ1Jf?O1O2Q15Q1Jf?O1Q1HO2O2Q14Q1KQ10Q1Lf?O1Q1MQ1Jf?O1Q1NO2O3Q14Q1KQ10Q1Of?O1Q16O3Q14Q14Q15Q16Q1Pf?O1O2Q15Q1Pf?O1Q1Qf?O1O2O2Q14Q1KQ10Q1Rf?O1Q16O3Q14Q14Q15Q16Q1Sf?O1O2Q15Q1Sf?O1Q1TO2O2Q14Q15Q1Qf?O1Q1MQ1TQ1Ff?O1O2S1zO2Q14Q1KQ10Q1Vf?O1Q1zO3Q14Q14Q15Q16Q1Wf?O1O2Q15Q1Wf?O1Q1TO2O2Q14Q1KQ10Q1Xf?O1Q16O3Q14Q14Q15Q16Q1Yf?O1O2Q15Q1Yf?O1Q1\O2O2Q14Q14Q15Q16Q1]f?O1O2Q1^Q1]f?O1Q1`O2O2Q14Q14Q15Q16Q1aQ19f?O1O1S1{O2Q1^Q1{Q1cO2O2Q14Q14Q15Q16Q1dQ19f?O1O1S1|O2Q1^Q1|Q1cO2O2Q14Q14Q15Q16Q1ff?O1O2Q15Q1ff?O1Q1Qf?O1O2O2Q14Q15Q1ff?O1Q1Ff?O1O2Q14Q15Q16Q1gf?O1O2Q1^Q1gf?O1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1CfBp,3bndp,2msp,2pmQ1nfAf?O2S1}Q1nf@f?O2O8Q13f0Q1}O2O2pB0120O2f0Q1<p,2c0fAO2Q14Q14Q15Q1EQ1FfBO1O2Q15Q1FfBO1Q1HO2O2Q14Q14Q15Q1IQ1JfBO1O2Q15Q1JfBO1Q1HO2O2Q14Q1KQ10Q1LfBO1Q1MQ1JfBO1Q1NO2O3Q14Q1KQ10Q1OfBO1Q16O3Q14Q14Q15Q16Q1PfBO1O2Q15Q1PfBO1Q1QfBO1O2O2Q14Q1KQ10Q1RfBO1Q16O3Q14Q14Q15Q16Q1SfBO1O2Q15Q1SfBO1Q1TO2O2Q14Q15Q1QfBO1Q1MQ1TQ1FfBO1O2S1~O2Q14Q1KQ10Q1VfBO1Q1~O3Q14Q14Q15Q16Q1WfBO1O2Q15Q1WfBO1Q1TO2O2Q14Q1KQ10Q1XfBO1Q16O3Q14Q14Q15Q16Q1YfBO1O2Q15Q1YfBO1Q1\O2O2Q14Q14Q15Q16Q1]fBO1O2Q1^Q1]fBO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fBO1O1S20O2Q1^Q20Q1cO2O2Q14Q14Q15Q16Q1dQ19fBO1O1S21O2Q1^Q21Q1cO2O2Q14Q14Q15Q16Q1ffBO1O2Q15Q1ffBO1Q1QfBO1O2O2Q14Q15Q1ffBO1Q1FfBO1O2Q14Q15Q16Q1gfBO1O2Q1^Q1gfBO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q14Q15Q1EQ1FfCO1O2Q15Q1FfCO1Q1HO2O2Q14Q14Q15Q1IQ1JfCO1O2Q15Q1JfCO1Q1HO2O2Q14Q1KQ10Q1LfCO1Q1MQ1JfCO1Q1NO2O3Q14Q1KQ10Q1OfCO1Q16O3Q14Q14Q15Q16Q1PfCO1O2Q15Q1PfCO1Q1QfCO1O2O2Q14Q1KQ10Q1RfCO1Q16O3Q14Q14Q15Q16Q1SfCO1O2Q15Q1SfCO1Q1TO2O2Q14Q15Q1QfCO1Q1MQ1TQ1FfCO1O2S22O2Q14Q1KQ10Q1VfCO1Q22O3Q14Q14Q15Q16Q1WfCO1O2Q15Q1WfCO1Q1TO2O2Q14Q1KQ10Q1XfCO1Q16O3Q14Q14Q15Q16Q1YfCO1O2Q15Q1YfCO1Q1\O2O2Q14Q14Q15Q16Q1]fCO1O2Q1^Q1]fCO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fCO1O1S23O2Q1^Q23Q1cO2O2Q14Q14Q15Q16Q1dQ19fCO1O1S24O2Q1^Q24Q1cO2O2Q14Q14Q15Q16Q1ffCO1O2Q15Q1ffCO1Q1QfCO1O2O2Q14Q15Q1ffCO1Q1FfCO1O2Q14Q15Q16Q1gfCO1O2Q1^Q1gfCO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1CfFp,3bndp,2msp,2pmQ1nfEfCO2S25Q1nfDfCO2O8Q13f0Q25O2O2pB0120O2f0Q14Q15Q1EQ1FfEO1O2Q15Q1FfEO1Q1HO2O2Q14Q14Q15Q1IQ1JfFO1O2Q15Q1JfFO1Q1HO2O2Q14Q1KQ10Q1LfFO1Q1MQ1JfFO1Q1NO2O3Q14Q1KQ10Q1OfFO1Q16O3Q14Q14Q15Q16Q1PfFO1O2Q15Q1PfFO1Q1QfFO1O2O2Q14Q1KQ10Q1RfFO1Q16O3Q14Q14Q15Q16Q1SfFO1O2Q15Q1SfFO1Q1TO2O2Q14Q15Q1QfFO1Q1MQ1TQ1FfFO1O2S26O2Q14Q1KQ10Q1VfFO1Q26O3Q14Q14Q15Q16Q1WfFO1O2Q15Q1WfFO1Q1TO2O2Q14Q1KQ10Q1XfFO1Q16O3Q14Q14Q15Q16Q1YfFO1O2Q15Q1YfFO1Q1\O2O2Q14Q14Q15Q16Q1]fFO1O2Q1^Q1]fFO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fFO1O1S27O2Q1^Q27Q1cO2O2Q14Q14Q15Q16Q1dQ19fFO1O1S28O2Q1^Q28Q1cO2O2Q14Q14Q15Q16Q1ffFO1O2Q15Q1ffFO1Q1QfFO1O2O2Q14Q15Q1ffFO1Q1FfFO1O2Q14Q15Q16Q1gfFO1O2Q1^Q1gfFO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q14Q15Q1IQ1JfGO1O2Q15Q1JfGO1Q1HO2O2Q14Q1KQ10Q1LfGO1Q1MQ1JfGO1Q1NO2O3Q14Q1KQ10Q1OfGO1Q16O3Q14Q14Q15Q16Q1PfGO1O2Q15Q1PfGO1Q1QfGO1O2O2Q14Q1KQ10Q1RfGO1Q16O3Q14Q14Q15Q16Q1SfGO1O2Q15Q1SfGO1Q1TO2O2Q14Q15Q1QfGO1Q1MQ1TQ1FfGO1O2S29O2Q14Q1KQ10Q1VfGO1Q29O3Q14Q14Q15Q16Q1WfGO1O2Q15Q1WfGO1Q1TO2O2Q14Q1KQ10Q1XfGO1Q16O3Q14Q14Q15Q16Q1YfGO1O2Q15Q1YfGO1Q1\O2O2Q14Q14Q15Q16Q1]fGO1O2Q1^Q1]fGO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fGO1O1S2:O2Q1^Q2:Q1cO2O2Q14Q14Q15Q16Q1dQ19fGO1O1S2;O2Q1^Q2;Q1cO2O2Q14Q14Q15Q16Q1ffGO1O2Q15Q1ffGO1Q1QfGO1O2O2Q14Q15Q1ffGO1Q1FfGO1O2Q14Q15Q16Q1gfGO1O2Q1^Q1gfGO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1CfJp,3bndp,2msp,2pmQ1nfIfGO2S2<Q1nfHfGO2O8Q13f0Q2<O2O2pB0120O2f0Q14Q15Q1IQ1JfIO1O2Q15Q1JfIO1Q1HO2O2Q14Q1KQ10Q1LfJO1Q1MQ1JfJO1Q1NO2O3Q14Q1KQ10Q1OfJO1Q16O3Q14Q14Q15Q16Q1PfJO1O2Q15Q1PfJO1Q1QfJO1O2O2Q14Q1KQ10Q1RfJO1Q16O3Q14Q14Q15Q16Q1SfJO1O2Q15Q1SfJO1Q1TO2O2Q14Q15Q1QfJO1Q1MQ1TQ1FfJO1O2S2=O2Q14Q1KQ10Q1VfJO1Q2=O3Q14Q14Q15Q16Q1WfJO1O2Q15Q1WfJO1Q1TO2O2Q14Q1KQ10Q1XfJO1Q16O3Q14Q14Q15Q16Q1YfJO1O2Q15Q1YfJO1Q1\O2O2Q14Q14Q15Q16Q1]fJO1O2Q1^Q1]fJO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fJO1O1S2>O2Q1^Q2>Q1cO2O2Q14Q14Q15Q16Q1dQ19fJO1O1S2?O2Q1^Q2?Q1cO2O2Q14Q14Q15Q16Q1ffJO1O2Q15Q1ffJO1Q1QfJO1O2O2Q14Q15Q1ffJO1Q1FfJO1O2Q14Q15Q16Q1gfJO1O2Q1^Q1gfJO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q1KQ10Q1LfKO1Q1MQ1JfKO1Q1NO2O3Q14Q1KQ10Q1OfKO1Q16O3Q14Q14Q15Q16Q1PfKO1O2Q15Q1PfKO1Q1QfKO1O2O2Q14Q1KQ10Q1RfKO1Q16O3Q14Q14Q15Q16Q1SfKO1O2Q15Q1SfKO1Q1TO2O2Q14Q15Q1QfKO1Q1MQ1TQ1FfKO1O2S2@O2Q14Q1KQ10Q1VfKO1Q2@O3Q14Q14Q15Q16Q1WfKO1O2Q15Q1WfKO1Q1TO2O2Q14Q1KQ10Q1XfKO1Q16O3Q14Q14Q15Q16Q1YfKO1O2Q15Q1YfKO1Q1\O2O2Q14Q14Q15Q16Q1]fKO1O2Q1^Q1]fKO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fKO1O1S2AO2Q1^Q2AQ1cO2O2Q14Q14Q15Q16Q1dQ19fKO1O1S2BO2Q1^Q2BQ1cO2O2Q14Q14Q15Q16Q1ffKO1O2Q15Q1ffKO1Q1QfKO1O2O2Q14Q15Q1ffKO1Q1FfKO1O2Q14Q15Q16Q1gfKO1O2Q1^Q1gfKO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1CfNp,3bndp,2msp,2pmQ1nfMfKO2S2CQ1nfLfKO2O8Q13f0Q2CO2O2pB0120O2f0Q1KQ10Q1LfMO1Q1MQ1JfMO1Q1NO2O3Q14Q1KQ10Q1OfNO1Q16O3Q14Q14Q15Q16Q1PfNO1O2Q15Q1PfNO1Q1QfNO1O2O2Q14Q1KQ10Q1RfNO1Q16O3Q14Q14Q15Q16Q1SfNO1O2Q15Q1SfNO1Q1TO2O2Q14Q15Q1QfNO1Q1MQ1TQ1FfNO1O2S2DO2Q14Q1KQ10Q1VfNO1Q2DO3Q14Q14Q15Q16Q1WfNO1O2Q15Q1WfNO1Q1TO2O2Q14Q1KQ10Q1XfNO1Q16O3Q14Q14Q15Q16Q1YfNO1O2Q15Q1YfNO1Q1\O2O2Q14Q14Q15Q16Q1]fNO1O2Q1^Q1]fNO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fNO1O1S2EO2Q1^Q2EQ1cO2O2Q14Q14Q15Q16Q1dQ19fNO1O1S2FO2Q1^Q2FQ1cO2O2Q14Q14Q15Q16Q1ffNO1O2Q15Q1ffNO1Q1QfNO1O2O2Q14Q15Q1ffNO1Q1FfNO1O2Q14Q15Q16Q1gfNO1O2Q1^Q1gfNO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q1KQ10Q1OfOO1Q16O3Q14Q14Q15Q16Q1PfOO1O2Q15Q1PfOO1Q1QfOO1O2O2Q14Q1KQ10Q1RfOO1Q16O3Q14Q14Q15Q16Q1SfOO1O2Q15Q1SfOO1Q1TO2O2Q14Q15Q1QfOO1Q1MQ1TQ1FfOO1O2S2GO2Q14Q1KQ10Q1VfOO1Q2GO3Q14Q14Q15Q16Q1WfOO1O2Q15Q1WfOO1Q1TO2O2Q14Q1KQ10Q1XfOO1Q16O3Q14Q14Q15Q16Q1YfOO1O2Q15Q1YfOO1Q1\O2O2Q14Q14Q15Q16Q1]fOO1O2Q1^Q1]fOO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fOO1O1S2HO2Q1^Q2HQ1cO2O2Q14Q14Q15Q16Q1dQ19fOO1O1S2IO2Q1^Q2IQ1cO2O2Q14Q14Q15Q16Q1ffOO1O2Q15Q1ffOO1Q1QfOO1O2O2Q14Q15Q1ffOO1Q1FfOO1O2Q14Q15Q16Q1gfOO1O2Q1^Q1gfOO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1CfRp,3bndp,2msp,2pmQ1nfQfOO2S2JQ1nfPfOO2O8Q13f0Q2JO2O2pB0120O2f0Q1KQ10Q1OfQO1Q16O3Q14Q14Q15Q16Q1PfRO1O2Q15Q1PfRO1Q1QfRO1O2O2Q14Q1KQ10Q1RfRO1Q16O3Q14Q14Q15Q16Q1SfRO1O2Q15Q1SfRO1Q1TO2O2Q14Q15Q1QfRO1Q1MQ1TQ1FfRO1O2S2KO2Q14Q1KQ10Q1VfRO1Q2KO3Q14Q14Q15Q16Q1WfRO1O2Q15Q1WfRO1Q1TO2O2Q14Q1KQ10Q1XfRO1Q16O3Q14Q14Q15Q16Q1YfRO1O2Q15Q1YfRO1Q1\O2O2Q14Q14Q15Q16Q1]fRO1O2Q1^Q1]fRO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fRO1O1S2LO2Q1^Q2LQ1cO2O2Q14Q14Q15Q16Q1dQ19fRO1O1S2MO2Q1^Q2MQ1cO2O2Q14Q14Q15Q16Q1ffRO1O2Q15Q1ffRO1Q1QfRO1O2O2Q14Q15Q1ffRO1Q1FfRO1O2Q14Q15Q16Q1gfRO1O2Q1^Q1gfRO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q14Q15Q16Q1PfSO1O2Q15Q1PfSO1Q1QfSO1O2O2Q14Q1KQ10Q1RfSO1Q16O3Q14Q14Q15Q16Q1SfSO1O2Q15Q1SfSO1Q1TO2O2Q14Q15Q1QfSO1Q1MQ1TQ1FfSO1O2S2NO2Q14Q1KQ10Q1VfSO1Q2NO3Q14Q14Q15Q16Q1WfSO1O2Q15Q1WfSO1Q1TO2O2Q14Q1KQ10Q1XfSO1Q16O3Q14Q14Q15Q16Q1YfSO1O2Q15Q1YfSO1Q1\O2O2Q14Q14Q15Q16Q1]fSO1O2Q1^Q1]fSO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fSO1O1S2OO2Q1^Q2OQ1cO2O2Q14Q14Q15Q16Q1dQ19fSO1O1S2PO2Q1^Q2PQ1cO2O2Q14Q14Q15Q16Q1ffSO1O2Q15Q1ffSO1Q1QfSO1O2O2Q14Q15Q1ffSO1Q1FfSO1O2Q14Q15Q16Q1gfSO1O2Q1^Q1gfSO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1CfVp,3bndp,2msp,2pmQ1nfUfSO2S2QQ1nfTfSO2O8Q13f0Q2QO2O2pB0120O2f0Q14Q15Q16Q1PfUO1O2Q15Q1PfUO1Q1QfUO1O2O2Q14Q1KQ10Q1RfVO1Q16O3Q14Q14Q15Q16Q1SfVO1O2Q15Q1SfVO1Q1TO2O2Q14Q15Q1QfVO1Q1MQ1TQ1FfVO1O2S2RO2Q14Q1KQ10Q1VfVO1Q2RO3Q14Q14Q15Q16Q1WfVO1O2Q15Q1WfVO1Q1TO2O2Q14Q1KQ10Q1XfVO1Q16O3Q14Q14Q15Q16Q1YfVO1O2Q15Q1YfVO1Q1\O2O2Q14Q14Q15Q16Q1]fVO1O2Q1^Q1]fVO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fVO1O1S2SO2Q1^Q2SQ1cO2O2Q14Q14Q15Q16Q1dQ19fVO1O1S2TO2Q1^Q2TQ1cO2O2Q14Q14Q15Q16Q1ffVO1O2Q15Q1ffVO1Q1QfVO1O2O2Q14Q15Q1ffVO1Q1FfVO1O2Q14Q15Q16Q1gfVO1O2Q1^Q1gfVO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q1KQ10Q1RfWO1Q16O3Q14Q14Q15Q16Q1SfWO1O2Q15Q1SfWO1Q1TO2O2Q14Q15Q1QfWO1Q1MQ1TQ1FfWO1O2S2UO2Q14Q1KQ10Q1VfWO1Q2UO3Q14Q14Q15Q16Q1WfWO1O2Q15Q1WfWO1Q1TO2O2Q14Q1KQ10Q1XfWO1Q16O3Q14Q14Q15Q16Q1YfWO1O2Q15Q1YfWO1Q1\O2O2Q14Q14Q15Q16Q1]fWO1O2Q1^Q1]fWO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fWO1O1S2VO2Q1^Q2VQ1cO2O2Q14Q14Q15Q16Q1dQ19fWO1O1S2WO2Q1^Q2WQ1cO2O2Q14Q14Q15Q16Q1ffWO1O2Q15Q1ffWO1Q1QfWO1O2O2Q14Q15Q1ffWO1Q1FfWO1O2Q14Q15Q16Q1gfWO1O2Q1^Q1gfWO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1CfZp,3bndp,2msp,2pmQ1nfYfWO2S2XQ1nfXfWO2O8Q13f0Q2XO2O2pB0120O2f0Q1KQ10Q1RfYO1Q16O3Q14Q14Q15Q16Q1SfZO1O2Q15Q1SfZO1Q1TO2O2Q14Q15Q1QfZO1Q1MQ1TQ1FfZO1O2S2YO2Q14Q1KQ10Q1VfZO1Q2YO3Q14Q14Q15Q16Q1WfZO1O2Q15Q1WfZO1Q1TO2O2Q14Q1KQ10Q1XfZO1Q16O3Q14Q14Q15Q16Q1YfZO1O2Q15Q1YfZO1Q1\O2O2Q14Q14Q15Q16Q1]fZO1O2Q1^Q1]fZO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fZO1O1S2ZO2Q1^Q2ZQ1cO2O2Q14Q14Q15Q16Q1dQ19fZO1O1S2[O2Q1^Q2[Q1cO2O2Q14Q14Q15Q16Q1ffZO1O2Q15Q1ffZO1Q1QfZO1O2O2Q14Q15Q1ffZO1Q1FfZO1O2Q14Q15Q16Q1gfZO1O2Q1^Q1gfZO1Q1iO2O2O2O2O2O2O2O2O2O2O2O2O2Q14Q14Q15Q16Q1Sf[O1O2Q15Q1Sf[O1Q1TO2O2Q14Q15Q1Qf[O1Q1MQ1TQ1Ff[O1O2S2\O2Q14Q1KQ10Q1Vf[O1Q2\O3Q14Q14Q15Q16Q1Wf[O1O2Q15Q1Wf[O1Q1TO2O2Q14Q1KQ10Q1Xf[O1Q16O3Q14Q14Q15Q16Q1Yf[O1O2Q15Q1Yf[O1Q1\O2O2Q14Q14Q15Q16Q1]f[O1O2Q1^Q1]f[O1Q1`O2O2Q14Q14Q15Q16Q1aQ19f[O1O1S2]O2Q1^Q2]Q1cO2O2Q14Q14Q15Q16Q1dQ19f[O1O1S2^O2Q1^Q2^Q1cO2O2Q14Q14Q15Q16Q1ff[O1O2Q15Q1ff[O1Q1Qf[O1O2O2Q14Q15Q1ff[O1Q1Ff[O1O2Q14Q15Q16Q1gf[O1O2Q1^Q1gf[O1Q1iO2O2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cf^p,3bndp,2msp,2pmQ1nf]f[O2S2_Q1nf\f[O2O8Q13f0Q2_O2O2pB0120O2f0Q14Q15Q16Q1Sf]O1O2Q15Q1Sf]O1Q1TO2O2Q14Q15Q1Qf^O1Q1MQ1TQ1Ff^O1O2S2`O2Q14Q1KQ10Q1Vf^O1Q2`O3Q14Q14Q15Q16Q1Wf^O1O2Q15Q1Wf^O1Q1TO2O2Q14Q1KQ10Q1Xf^O1Q16O3Q14Q14Q15Q16Q1Yf^O1O2Q15Q1Yf^O1Q1\O2O2Q14Q14Q15Q16Q1]f^O1O2Q1^Q1]f^O1Q1`O2O2Q14Q14Q15Q16Q1aQ19f^O1O1S2aO2Q1^Q2aQ1cO2O2Q14Q14Q15Q16Q1dQ19f^O1O1S2bO2Q1^Q2bQ1cO2O2Q14Q14Q15Q16Q1ff^O1O2Q15Q1ff^O1Q1Qf^O1O2O2Q14Q15Q1ff^O1Q1Ff^O1O2Q14Q15Q16Q1gf^O1O2Q1^Q1gf^O1Q1iO2O2O2O2O2O2O2O2O2O2O2O2Q14Q15Q1Qf_O1Q1MQ1TQ1Ff_O1O2S2cO2Q14Q1KQ10Q1Vf_O1Q2cO3Q14Q14Q15Q16Q1Wf_O1O2Q15Q1Wf_O1Q1TO2O2Q14Q1KQ10Q1Xf_O1Q16O3Q14Q14Q15Q16Q1Yf_O1O2Q15Q1Yf_O1Q1\O2O2Q14Q14Q15Q16Q1]f_O1O2Q1^Q1]f_O1Q1`O2O2Q14Q14Q15Q16Q1aQ19f_O1O1S2dO2Q1^Q2dQ1cO2O2Q14Q14Q15Q16Q1dQ19f_O1O1S2eO2Q1^Q2eQ1cO2O2Q14Q14Q15Q16Q1ff_O1O2Q15Q1ff_O1Q1Qf_O1O2O2Q14Q15Q1ff_O1Q1Ff_O1O2Q14Q15Q16Q1gf_O1O2Q1^Q1gf_O1Q1iO2O2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cfbp,3bndp,2msp,2pmQ1nfaf_O2S2fQ1nf`f_O2O8Q13f0Q2fO2O2pB0120O2f0Q15Q1QfaO1Q1MQ1TQ1FfaO1O2O2Q14Q1KQ10Q1VfbO1Q1MQ1TQ1FfbO1O2O3Q14Q14Q15Q16Q1WfbO1O2Q15Q1WfbO1Q1TO2O2Q14Q1KQ10Q1XfbO1Q16O3Q14Q14Q15Q16Q1YfbO1O2Q15Q1YfbO1Q1\O2O2Q14Q14Q15Q16Q1]fbO1O2Q1^Q1]fbO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fbO1O1S2gO2Q1^Q2gQ1cO2O2Q14Q14Q15Q16Q1dQ19fbO1O1S2hO2Q1^Q2hQ1cO2O2Q14Q14Q15Q16Q1ffbO1O2Q15Q1ffbO1Q1QfbO1O2O2Q14Q15Q1ffbO1Q1FfbO1O2Q14Q15Q16Q1gfbO1O2Q1^Q1gfbO1Q1iO2O2O2O2O2O2O2O2O2O2O2Q14Q1KQ10Q1VfcO1Q1MQ1TQ1FfcO1O2O3Q14Q14Q15Q16Q1WfcO1O2Q15Q1WfcO1Q1TO2O2Q14Q1KQ10Q1XfcO1Q16O3Q14Q14Q15Q16Q1YfcO1O2Q15Q1YfcO1Q1\O2O2Q14Q14Q15Q16Q1]fcO1O2Q1^Q1]fcO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fcO1O1S2iO2Q1^Q2iQ1cO2O2Q14Q14Q15Q16Q1dQ19fcO1O1S2jO2Q1^Q2jQ1cO2O2Q14Q14Q15Q16Q1ffcO1O2Q15Q1ffcO1Q1QfcO1O2O2Q14Q15Q1ffcO1Q1FfcO1O2Q14Q15Q16Q1gfcO1O2Q1^Q1gfcO1Q1iO2O2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cffp,3bndp,2msp,2pmQ1nfefcO2S2kQ1nfdfcO2O8Q13f0Q2kO2O2pB0120O2f0Q1KQ10Q1VfeO1Q1MQ1TQ1FfeO1O2O3Q14Q14Q15Q16Q1WffO1O2Q15Q1WffO1Q1TO2O2Q14Q1KQ10Q1XffO1Q16O3Q14Q14Q15Q16Q1YffO1O2Q15Q1YffO1Q1\O2O2Q14Q14Q15Q16Q1]ffO1O2Q1^Q1]ffO1Q1`O2O2Q14Q14Q15Q16Q1aQ19ffO1O1S2lO2Q1^Q2lQ1cO2O2Q14Q14Q15Q16Q1dQ19ffO1O1S2mO2Q1^Q2mQ1cO2O2Q14Q14Q15Q16Q1fffO1O2Q15Q1fffO1Q1QffO1O2O2Q14Q15Q1fffO1Q1FffO1O2Q14Q15Q16Q1gffO1O2Q1^Q1gffO1Q1iO2O2O2O2O2O2O2O2O2O2Q14Q14Q15Q16Q1WfgO1O2Q15Q1WfgO1Q1TO2O2Q14Q1KQ10Q1XfgO1Q16O3Q14Q14Q15Q16Q1YfgO1O2Q15Q1YfgO1Q1\O2O2Q14Q14Q15Q16Q1]fgO1O2Q1^Q1]fgO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fgO1O1S2nO2Q1^Q2nQ1cO2O2Q14Q14Q15Q16Q1dQ19fgO1O1S2oO2Q1^Q2oQ1cO2O2Q14Q14Q15Q16Q1ffgO1O2Q15Q1ffgO1Q1QfgO1O2O2Q14Q15Q1ffgO1Q1FfgO1O2Q14Q15Q16Q1gfgO1O2Q1^Q1gfgO1Q1iO2O2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cfjp,3bndp,2msp,2pmQ1nfifgO2S2pQ1nfhfgO2O8Q13f0Q2pO2O2pB0120O2f0Q14Q15Q16Q1WfiO1O2Q15Q1WfiO1Q1TO2O2Q14Q1KQ10Q1XfjO1Q16O3Q14Q14Q15Q16Q1YfjO1O2Q15Q1YfjO1Q1\O2O2Q14Q14Q15Q16Q1]fjO1O2Q1^Q1]fjO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fjO1O1S2qO2Q1^Q2qQ1cO2O2Q14Q14Q15Q16Q1dQ19fjO1O1S2rO2Q1^Q2rQ1cO2O2Q14Q14Q15Q16Q1ffjO1O2Q15Q1ffjO1Q1QfjO1O2O2Q14Q15Q1ffjO1Q1FfjO1O2Q14Q15Q16Q1gfjO1O2Q1^Q1gfjO1Q1iO2O2O2O2O2O2O2O2O2Q14Q1KQ10Q1XfkO1Q16O3Q14Q14Q15Q16Q1YfkO1O2Q15Q1YfkO1Q1\O2O2Q14Q14Q15Q16Q1]fkO1O2Q1^Q1]fkO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fkO1O1S2sO2Q1^Q2sQ1cO2O2Q14Q14Q15Q16Q1dQ19fkO1O1S2tO2Q1^Q2tQ1cO2O2Q14Q14Q15Q16Q1ffkO1O2Q15Q1ffkO1Q1QfkO1O2O2Q14Q15Q1ffkO1Q1FfkO1O2Q14Q15Q16Q1gfkO1O2Q1^Q1gfkO1Q1iO2O2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cfnp,3bndp,2msp,2pmQ1nfmfkO2S2uQ1nflfkO2O8Q13f0Q2uO2O2pB0120O2f0Q1KQ10Q1XfmO1Q16O3Q14Q14Q15Q16Q1YfnO1O2Q15Q1YfnO1Q1\O2O2Q14Q14Q15Q16Q1]fnO1O2Q1^Q1]fnO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fnO1O1S2vO2Q1^Q2vQ1cO2O2Q14Q14Q15Q16Q1dQ19fnO1O1S2wO2Q1^Q2wQ1cO2O2Q14Q14Q15Q16Q1ffnO1O2Q15Q1ffnO1Q1QfnO1O2O2Q14Q15Q1ffnO1Q1FfnO1O2Q14Q15Q16Q1gfnO1O2Q1^Q1gfnO1Q1iO2O2O2O2O2O2O2O2Q14Q14Q15Q16Q1YfoO1O2Q15Q1YfoO1Q1\O2O2Q14Q14Q15Q16Q1]foO1O2Q1^Q1]foO1Q1`O2O2Q14Q14Q15Q16Q1aQ19foO1O1S2xO2Q1^Q2xQ1cO2O2Q14Q14Q15Q16Q1dQ19foO1O1S2yO2Q1^Q2yQ1cO2O2Q14Q14Q15Q16Q1ffoO1O2Q15Q1ffoO1Q1QfoO1O2O2Q14Q15Q1ffoO1Q1FfoO1O2Q14Q15Q16Q1gfoO1O2Q1^Q1gfoO1Q1iO2O2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cfrp,3bndp,2msp,2pmQ1nfqfoO2S2zQ1nfpfoO2O8Q13f0Q2zO2O2pB0120O2f0Q14Q15Q16Q1YfqO1O2Q15Q1YfqO1Q1\O2O2Q14Q14Q15Q16Q1]frO1O2Q1^Q1]frO1Q1`O2O2Q14Q14Q15Q16Q1aQ19frO1O1S2{O2Q1^Q2{Q1cO2O2Q14Q14Q15Q16Q1dQ19frO1O1S2|O2Q1^Q2|Q1cO2O2Q14Q14Q15Q16Q1ffrO1O2Q15Q1ffrO1Q1QfrO1O2O2Q14Q15Q1ffrO1Q1FfrO1O2Q14Q15Q16Q1gfrO1O2Q1^Q1gfrO1Q1iO2O2O2O2O2O2O2Q14Q14Q15Q16Q1]fsO1O2Q1^Q1]fsO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fsO1O1S2}O2Q1^Q2}Q1cO2O2Q14Q14Q15Q16Q1dQ19fsO1O1S2~O2Q1^Q2~Q1cO2O2Q14Q14Q15Q16Q1ffsO1O2Q15Q1ffsO1Q1QfsO1O2O2Q14Q15Q1ffsO1Q1FfsO1O2Q14Q15Q16Q1gfsO1O2Q1^Q1gfsO1Q1iO2O2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cfvp,3bndp,2msp,2pmQ1nfufsO2S30Q1nftfsO2O8Q13f0Q30O2O2pB0120O2f0Q14Q15Q16Q1]fuO1O2Q1^Q1]fuO1Q1`O2O2Q14Q14Q15Q16Q1aQ19fvO1O1S31O2Q1^Q31Q1cO2O2Q14Q14Q15Q16Q1dQ19fvO1O1S32O2Q1^Q32Q1cO2O2Q14Q14Q15Q16Q1ffvO1O2Q15Q1ffvO1Q1QfvO1O2O2Q14Q15Q1ffvO1Q1FfvO1O2Q14Q15Q16Q1gfvO1O2Q1^Q1gfvO1Q1iO2O2O2O2O2O2Q14Q14Q15Q16Q1aQ19fwO1O1S33O2Q1^Q33Q1cO2O2Q14Q14Q15Q16Q1dQ19fwO1O1S34O2Q1^Q34Q1cO2O2Q14Q14Q15Q16Q1ffwO1O2Q15Q1ffwO1Q1QfwO1O2O2Q14Q15Q1ffwO1Q1FfwO1O2Q14Q15Q16Q1gfwO1O2Q1^Q1gfwO1Q1iO2O2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cfzp,3bndp,2msp,2pmQ1nfyfwO2S35Q1nfxfwO2O8Q13f0Q35O2O2pB0120O2f0Q14Q15Q16Q1aQ19fyO1O1S36O2Q1^Q36Q1cO2O2Q14Q14Q15Q16Q1dQ19fzO1O1S37O2Q1^Q37Q1cO2O2Q14Q14Q15Q16Q1ffzO1O2Q15Q1ffzO1Q1QfzO1O2O2Q14Q15Q1ffzO1Q1FfzO1O2Q14Q15Q16Q1gfzO1O2Q1^Q1gfzO1Q1iO2O2O2O2O2Q14Q14Q15Q16Q1dQ19f{O1O1S38O2Q1^Q38Q1cO2O2Q14Q14Q15Q16Q1ff{O1O2Q15Q1ff{O1Q1Qf{O1O2O2Q14Q15Q1ff{O1Q1Ff{O1O2Q14Q15Q16Q1gf{O1O2Q1^Q1gf{O1Q1iO2O2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cf~p,3bndp,2msp,2pmQ1nf}f{O2S39Q1nf|f{O2O8Q13f0Q39O2O2pB0120O2f0Q14Q15Q16Q1dQ19f}O1O1S3:O2Q1^Q3:Q1cO2O2Q14Q14Q15Q16Q1ff~O1O2Q15Q1ff~O1Q1Qf~O1O2O2Q14Q15Q1ff~O1Q1Ff~O1O2Q14Q15Q16Q1gf~O1O2Q1^Q1gf~O1Q1iO2O2O2O2Q14Q14Q15Q16Q1fp+01@O1O2Q15Q1fp+01@O1Q1Qp+01@O1O2O2Q14Q15Q1fp+01@O1Q1Fp+01@O1O2Q14Q15Q16Q1gp+01@O1O2Q1^Q1gp+01@O1Q1iO2O2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Cp,3bndp,2msp,2pmQ1np+01Bp+01@O2S3;Q1np+01Ap+01@O2O8Q13f0Q3;O2O2pB0120O2f0Q14Q15Q16Q1fp+01BO1O2Q15Q1fp+01BO1Q1Qp+01BO1O2O2Q14Q15Q1fp+01CO1Q1Fp+01CO1O2Q14Q15Q16Q1gp+01CO1O2Q1^Q1gp+01CO1Q1iO2O2O2Q14Q15Q1fp+01DO1Q1Fp+01DO1O2Q14Q15Q16Q1gp+01DO1O2Q1^Q1gp+01DO1Q1iO2O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Gp,3bndp,2msp,2pmQ1np+01Fp+01DO2S3<Q1np+01Ep+01DO2O8Q13f0Q3<O2O2pB0120O2f0Q15Q1fp+01FO1Q1Fp+01FO1O2Q14Q15Q16Q1gp+01GO1O2Q1^Q1gp+01GO1Q1iO2O2g00`Jp+01Hf}O2Q1KQ10g00aeS3=Q10g00c;S3>p+01HO1O2Q1MQ1TQ1Fp+01HO1O2O3g00dYp+01Kp,1Cp+01Jp,3bndp,2msp,2pmp+01Ip+01Hp+01FO9g00f6S3?p+01KQ3>p+01IO1Q3>p+01HO1O3Q10Q1^f0g00gQS3@Q1gp+01KO1Q1Qp+01KO1O2O2S3Ap+01Hf1g00gnS3BQ10Q16Q10Q1^f2Q3@Q1gp+01MO1g00hLS3CQ1Qp+01MO1f0O2O2O2i211zpB0121Q3BQ10Q1Qp+01LO1Q10Q1^f2Q3@Q1gp+01MO1f0O2O2pB0121f0Q3CQ1Qp+01LO1Q16O2g00hiQ1Qp+01LO1O1O6Q1Op+01LO1fiO6Q1^f1g00iJp+01LO1O2eO2i222HipB0122i231ipB0123Q10Q3Ap+01Nf1O1pB1000pB1123g00jeS3Dp+01Mp,1Cp+01Lp,3bndp,2msp,2pmp+01Kp+01Jp+01HO9Q1KQ11g00lDS3Ep+01KO1Q3Ep+01JO1O3g00maS3FQ10Q1Fp+01LO1Q1Fp+01KO1g00n=S3GQ10Q1Fp+01Lp+01Kf0Q11g00odS3HQ10Q1Ff0O1O2i241spB0124S3IO6O4Q1KQ10Q1Fp+01KO1Q1Fp+01LO1O3Q3BQ10Q1Fp+01MO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Pp,3bndp,2msp,2pmg010>S3JQ11g010^S3Kg011<S3Lp+01MQ16O2O1S3Mg011YS3NQ3JQ11g013=S3OQ1Fp+01OO1p+01MO2g013ZS3Pg0159S3Qg016ZS3Rg0189S3Sp+01OQ1TO2S3Tg019YS3UQ10Q3>p+01OO1Q16g01:oS3VQ10g01<GS3WQ19p+01OO1O1g01=dS3XQ18Q19p+01OO1O1Q1Fp+01OO1O2Q1Fp+01OO1O4O4O2Q1Fp+01OO1O2Q1Fp+01OO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01OO1Q1Qp+01OO1O2S3Yp+01MO2Q3JQ11g01>AS3ZQ1QQ3JQ11Q3ZQ1Sp+01OO1Q1TO2S3[Q3SQ3RQ3Qp+01OQ3XQ1Qp+01OO1Q1Fp+01OO1O2S3\O2g01>^S3]Q10Q3>p+01OO1Q16Q3>p+01OO1Q1Fp+01OO1Q3\O6O2S3^Q3CQ1Sp+01OO1Q1=Q1?O1O2S3_O2Q3^n0100000020000S3`O1S3aQ1fQ3`O1O2Q3PQ3`Q3aO2Q3`n0100000020101p+01On0100000020100S3bQ3UQ10Q3>Q3bO1Q1QQ3bO1S3cQ3VQ10Q3WQ19Q3bO1S3dO1Q3XQ18Q3dO1p+01MO2p+01MO4O4O2Q3CQ3cp+01MO2O2Q3CQ1fQ3bO1S3eg01@5S3fp+01Mg01AKS3gQ3XQ1FQ3bO1Q3eO2O1O2O2O2n0100000020001S3hQ1QQ3hO1O2p+01On0100000020100S3iQ3JQ11Q3MQ3NQ3JQ11Q3Of1p+01MO2Q3PQ3QQ3RQ3Sp+01NQ1TO2Q3UQ10Q3>p+01NO1Q16Q3VQ10Q3WQ19p+01NO1O1Q3XQ18Q19p+01NO1O1f1O2f1O4O4O2f1O2f1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01NO1Q1Qp+01NO1O2p+01MO2Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01NO1Q1TO2Q3SQ3RQ3Qp+01NQ3XQ1Qp+01NO1f1O2S3jO2Q3]Q10Q3>p+01NO1Q16Q3>p+01NO1f1Q3jO6O2S3kQ3CQ1Sp+01NO1Q1=Q1?O1O2O2Q3kn0100000020000S3lO1S3mQ1fQ3lO1O2Q3PQ3lQ3mO2Q3ln0100000020101p+01Nn0100000020100S3nQ3UQ10Q3>Q3nO1Q1QQ3nO1S3oQ3VQ10Q3WQ19Q3nO1S3pO1Q3XQ18Q3pO1p+01MO2p+01MO4O4O2Q3CQ3op+01MO2O2Q3CQ1fQ3nO1S3qQ3fp+01MQ3gQ3XQ1FQ3nO1Q3qO2O1O2O2O2n0100000020001S3rQ1QQ3rO1O2p+01Nn0100000020100O8Q13f0Q3iO2O2pB0120O2pB0121Q3Fg01B`S3sQ19p+01MO1Q19p+01LO1Q3GQ3sQ19p+01Mp+01Lf1Q11Q3HQ3sQ19f0O1O2pB0124S3tO6O4Q1KQ3sQ19p+01LO1Q19p+01MO1O3Q3BQ3sQ19p+01NO1Q3sQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Qp,3bndp,2msp,2pmQ3JQ11Q3KQ3Lp+01NQ16O2O1S3uQ3NQ3JQ11Q3OQ1Fp+01PO1p+01NO2S3vQ3PQ3QQ3RQ3Sp+01PQ1TO2S3wQ3UQ10Q3>p+01PO1Q16Q3VQ10Q3WQ19p+01PO1O1Q3XQ18Q19p+01PO1O1Q1Fp+01PO1O2Q1Fp+01PO1O4O4O2Q1Fp+01PO1O2Q1Fp+01PO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01PO1Q1Qp+01PO1O2p+01NO2Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01PO1Q1TO2S3xQ3SQ3RQ3Qp+01PQ3XQ1Qp+01PO1Q1Fp+01PO1O2S3yO2Q3]Q10Q3>p+01PO1Q16Q3>p+01PO1Q1Fp+01PO1Q3yO6O2S3zQ3CQ1Sp+01PO1Q1=Q1?O1O2S3{O2Q3zn0100000020000S3|O1S3}Q1fQ3|O1O2Q3PQ3|Q3}O2Q3|n0100000020101p+01Pn0100000020100S3~Q3UQ10Q3>Q3~O1Q1QQ3~O1S40Q3VQ10Q3WQ19Q3~O1S41O1Q3XQ18Q41O1p+01NO2p+01NO4O4O2Q3CQ40p+01NO2O2Q3CQ1fQ3~O1S42Q3fp+01NQ3gQ3XQ1FQ3~O1Q42O2O1O2O2O2n0100000020001S43Q1QQ43O1O2p+01Pn0100000020100S44Q3JQ11Q3uQ3NQ3JQ11Q3vQ3PQ3QQ3RQ3TQ3UQ10Q3>p+01OO1Q16Q3VQ10Q3Wf1O1Q3XQ18f1O1Q1Fp+01PO1O2Q1Fp+01PO1O4O4O2Q1Fp+01PO1O2Q1Fp+01PO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3Yp+01NO2Q3JQ11Q3ZQ1QQ3JQ11Q3[Q3SQ3RQ3Qp+01OQ3XQ1Qp+01OO1Q1Fp+01PO1O2S45O2Q3]Q10Q3>p+01OO1Q16Q3>p+01OO1Q1Fp+01PO1Q45O6O2S46Q3_O2Q46n0100000020000S47O1S48Q1fQ47O1O2Q3PQ47Q48O2Q47n0100000020101p+01On0100000020100S49Q3UQ10Q3>Q49O1Q1QQ49O1S4:Q3VQ10Q3WQ19Q49O1S4;O1Q3XQ18Q4;O1p+01NO2p+01NO4O4O2Q3CQ4:p+01NO2O2Q3CQ1fQ49O1S4<Q3fp+01NQ3gQ3XQ1FQ49O1Q4<O2O1O2O2O2n0100000020001S4=Q1QQ4=O1O2p+01On0100000020100O8Q13f0Q44O2O2pB0120O2i251cpB0125Q3FQ10Q1Vp+01NO1Q1Vp+01MO1Q3GQ10Q1Vp+01Np+01Mf2Q11Q3HQ10Q1Vf0O1O2pB0124O6O4Q1KQ10Q1Vp+01MO1Q1Vp+01NO1O3Q3BQ10Q1Vp+01OO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Rp,3bndp,2msp,2pmQ3JQ11Q3KQ3Lp+01OQ16O2S4>O1S4?Q3NQ3JQ11Q3OQ1Fp+01QO1p+01OO2S4@Q3PQ3QQ3RQ3Sp+01QQ1TO2S4AQ3UQ10Q3>p+01QO1Q16Q3VQ10Q3WQ19p+01QO1O1Q3XQ18Q19p+01QO1O1Q1Fp+01QO1O2Q1Fp+01QO1O4S4BO4O2Q1Fp+01QO1O2Q1Fp+01QO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01QO1Q1Qp+01QO1O2p+01OO2Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01QO1Q1TO2S4CQ3SQ3RQ3Qp+01QQ3XQ1Qp+01QO1Q1Fp+01QO1O2S4DO2Q3]Q10Q3>p+01QO1Q16Q3>p+01QO1Q1Fp+01QO1Q4DO6O2S4EQ3CQ1Sp+01QO1Q1=Q1?O1O2S4FO2Q4En0100000020000S4GO1S4HQ1fQ4GO1O2Q3PQ4GQ4HO2Q4Gn0100000020101p+01Qn0100000020100S4IQ3UQ10Q3>Q4IO1Q1QQ4IO1S4JQ3VQ10Q3WQ19Q4IO1S4KO1Q3XQ18Q4KO1p+01OO2p+01OO4O4O2Q3CQ4Jp+01OO2O2Q3CQ1fQ4IO1S4LQ3fp+01OQ3gQ3XQ1FQ4IO1Q4LO2O1O2O2O2n0100000020001S4MQ1QQ4MO1O2p+01Qn0100000020100S4NQ3JQ11Q4?Q3NQ3JQ11Q4@Q3PQ3QQ3RQ3wQ3UQ10Q3>p+01PO1Q16Q4BO4O2Q1Fp+01QO1O2Q1Fp+01QO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3Xf1Q1Qp+01PO1O2p+01OO2Q3JQ11Q3ZQ1QQ3JQ11Q3xQ3SQ3RQ3Qp+01PQ3XQ1Qp+01PO1Q1Fp+01QO1O2S4OO2Q3]Q10Q3>p+01PO1Q16Q3>p+01PO1Q1Fp+01QO1Q4OO6O2S4PQ3{O2Q4Pn0100000020000S4QO1S4RQ1fQ4QO1O2Q3PQ4QQ4RO2Q4Qn0100000020101p+01Pn0100000020100S4SQ3UQ10Q3>Q4SO1Q1QQ4SO1S4TQ3VQ10Q3WQ19Q4SO1S4UO1Q3XQ18Q4UO1p+01OO2p+01OO4O4O2Q3CQ4Tp+01OO2O2Q3CQ1fQ4SO1S4VQ3fp+01OQ3gQ3XQ1FQ4SO1Q4VO2O1O2O2O2n0100000020001S4WQ1QQ4WO1O2p+01Pn0100000020100O8Q13f0Q4NO2O2pB0120O2pB0121Q3FQ10Q1Qp+01OO1Q1Qp+01NO1Q3GQ10Q1Qp+01Op+01Nf3Q11Q3HQ10Q1Qf0O1O2pB0124S4XO6O4Q1KQ10Q1Qp+01NO1Q1Qp+01OO1O3Q3BQ10Q1Qp+01PO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Sp,3bndp,2msp,2pmQ3JQ11Q3KQ3Lp+01PQ16O2S4YO1S4ZQ3NQ3JQ11Q3OQ1Fp+01RO1p+01PO2S4[Q3PQ3QQ3RQ3Sp+01RQ1TO2S4\Q3UQ10Q3>p+01RO1Q16Q3VQ10Q3WQ19p+01RO1O1Q3XQ18Q19p+01RO1O1Q1Fp+01RO1O2Q1Fp+01RO1O4S4]O4O2Q1Fp+01RO1O2Q1Fp+01RO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01RO1Q1Qp+01RO1O2p+01PO2Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01RO1Q1TO2Q3SQ3RQ3Qp+01RQ3XQ1Qp+01RO1Q1Fp+01RO1O2S4^O2Q3]Q10Q3>p+01RO1Q16Q3>p+01RO1Q1Fp+01RO1Q4^O6O2S4_Q3CQ1Sp+01RO1Q1=Q1?O1O2O2Q4_n0100000020000S4`O1S4aQ1fQ4`O1O2Q3PQ4`Q4aO2Q4`n0100000020101p+01Rn0100000020100S4bQ3UQ10Q3>Q4bO1Q1QQ4bO1S4cQ3VQ10Q3WQ19Q4bO1S4dO1Q3XQ18Q4dO1p+01PO2p+01PO4O4O2Q3CQ4cp+01PO2O2Q3CQ1fQ4bO1S4eQ3fp+01PQ3gQ3XQ1FQ4bO1Q4eO2O1O2O2O2n0100000020001S4fQ1QQ4fO1O2p+01Rn0100000020100S4gQ3JQ11Q4ZQ3NQ3JQ11Q4[Q3PQ3QQ3RQ4AQ3UQ10Q3>p+01QO1Q16Q4]O4O2Q1Fp+01RO1O2Q1Fp+01RO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01RO1f1O2p+01PO2Q3JQ11Q3ZQ1QQ3JQ11Q4CQ3SQ3RQ3Qp+01QQ3Xf1Q1Fp+01RO1O2S4hO2Q3]Q10Q3>p+01QO1Q16Q3>p+01QO1Q1Fp+01RO1Q4hO6O2S4iQ4FO2Q4in0100000020000S4jO1S4kQ1fQ4jO1O2Q3PQ4jQ4kO2Q4jn0100000020101p+01Qn0100000020100S4lQ3UQ10Q3>Q4lO1Q1QQ4lO1S4mQ3VQ10Q3WQ19Q4lO1S4nO1Q3XQ18Q4nO1p+01PO2p+01PO4O4O2Q3CQ4mp+01PO2O2Q3CQ1fQ4lO1S4oQ3fp+01PQ3gQ3XQ1FQ4lO1Q4oO2O1O2O2O2n0100000020001S4pQ1QQ4pO1O2p+01Qn0100000020100O8Q13f0Q4gO2O2pB0120O2pB0121Q3FQ10Q1Sp+01PO1Q1Sp+01OO1Q3GQ10Q1Sp+01Pp+01Of4Q11Q3HQ10Q1Sf0O1O2pB0124O6O4Q1KQ10Q1Sp+01OO1Q1Sp+01PO1O3Q3BQ10Q1Sp+01QO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Tp,3bndp,2msp,2pmQ3JQ11Q3KQ3Lp+01QQ16O2O1S4qQ3NQ3JQ11Q3OQ1Fp+01SO1p+01QO2S4rQ3PQ3QQ3RQ3Sp+01SQ1TO2Q3UQ10Q3>p+01SO1Q16Q3VQ10Q3WQ19p+01SO1O1Q3XQ18Q19p+01SO1O1Q1Fp+01SO1O2Q1Fp+01SO1O4S4sO4O2Q1Fp+01SO1O2Q1Fp+01SO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01SO1Q1Qp+01SO1O2p+01QO2S4tQ3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01SO1Q1TO2Q3SQ3RQ3Qp+01SQ3XQ1Qp+01SO1Q1Fp+01SO1O2S4uO2Q3]Q10Q3>p+01SO1Q16Q3>p+01SO1Q1Fp+01SO1Q4uO6O2S4vQ3CQ1Sp+01SO1Q1=Q1?O1O2O2Q4vn0100000020000S4wO1S4xQ1fQ4wO1O2Q3PQ4wQ4xO2Q4wn0100000020101p+01Sn0100000020100S4yQ3UQ10Q3>Q4yO1Q1QQ4yO1S4zQ3VQ10Q3WQ19Q4yO1S4{O1Q3XQ18Q4{O1p+01QO2p+01QO4O4O2Q3CQ4zp+01QO2O2Q3CQ1fQ4yO1S4|Q3fp+01QQ3gQ3XQ1FQ4yO1Q4|O2O1O2O2O2n0100000020001S4}Q1QQ4}O1O2p+01Sn0100000020100S4~Q3JQ11Q4qQ3NQ3JQ11Q4rQ3PQ3QQ3RQ4\Q3UQ10Q3>p+01RO1Q16Q4sO4O2Q1Fp+01SO1O2Q1Fp+01SO1O2Q3PQ3QQ3RQ3JQ11Q4tQ3JQ11Q3ZQ1QQ3JQ11Q3Zf1Q1TO2Q3SQ3RQ3Qp+01RQ4uO2Q3]Q10Q3>p+01RO1Q16Q3>p+01RO1Q1Fp+01SO1Q4uO6O2S50Q3Cf1Q1=Q1?O1O2O2Q50n0100000020000S51O1S52Q1fQ51O1O2Q3PQ51Q52O2Q51n0100000020101p+01Rn0100000020100S53Q3UQ10Q3>Q53O1Q1QQ53O1S54Q3VQ10Q3WQ19Q53O1S55O1Q3XQ18Q55O1p+01QO2p+01QO4O4O2Q3CQ54p+01QO2O2Q3CQ1fQ53O1S56Q3fp+01QQ3gQ3XQ1FQ53O1Q56O2O1O2O2O2n0100000020001S57Q1QQ57O1O2p+01Rn0100000020100O8Q13f0Q4~O2O2pB0120O2pB0121g01D<p+01OQ16O2g01D^S58Q1KQ10p+01OQ16O3Q4>O2Q4YQ3JQ58Q1KQ10p+01QQ16O3Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Wp,3bndp,2msp,2pmQ3JQ11Q3Kf2O1Q3NQ3JQ11Q3OQ1Fp+01VO1p+01TO2S59Q3PQ3QQ3RQ3Sp+01VQ1TO2Q3UQ10Q3>p+01VO1Q16Q3VQ10Q3WQ19p+01VO1O1Q3XQ18Q19p+01VO1O1Q1Fp+01VO1O2Q1Fp+01VO1O4S5:O4O2Q1Fp+01VO1O2Q1Fp+01VO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01VO1Q1Qp+01VO1O2p+01TO2S5;Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01VO1Q1TO2S5<Q3SQ3RQ3Qp+01VQ3XQ1Qp+01VO1Q1Fp+01VO1O2S5=O2Q3]Q10Q3>p+01VO1Q16Q3>p+01VO1Q1Fp+01VO1Q5=O6O2S5>Q3CQ1Sp+01VO1Q1=Q1?O1O2S5?O2Q5>n0100000020000S5@O1S5AQ1fQ5@O1O2Q3PQ5@Q5AO2Q5@n0100000020101p+01Vn0100000020100S5BQ3UQ10Q3>Q5BO1Q1QQ5BO1S5CQ3VQ10Q3WQ19Q5BO1S5DO1Q3XQ18Q5DO1p+01TO2p+01TO4O4O2Q3CQ5Cp+01TO2O2Q3CQ1fQ5BO1S5EQ3fp+01TQ3gQ3XQ1FQ5BO1Q5EO2O1O2O2O2n0100000020001S5FQ1QQ5FO1O2S5Gp+01Vn0100000020100S5HQ3JQ11Q3Kf2O1Q3NQ3JQ11Q59Q3PQ3QQ3RQ3Sp+01UQ1TO2Q3UQ10Q3>p+01UO1Q16Q5:O4O2Q1Fp+01VO1O2Q1Fp+01VO1O2Q3PQ3QQ3RQ3JQ11Q5;Q3JQ11Q3ZQ1QQ3JQ11Q5<Q3SQ3RQ3Qp+01UQ5=O2Q3]Q10Q3>p+01UO1Q16Q3>p+01UO1Q1Fp+01VO1Q5=O6O2S5IQ5?O2Q5In0100000020000S5JO1S5KQ1fQ5JO1O2Q3PQ5JQ5KO2Q5Jn0100000020101p+01Un0100000020100S5LQ3UQ10Q3>Q5LO1Q1QQ5LO1S5MQ3VQ10Q3WQ19Q5LO1S5NO1Q3XQ18Q5NO1p+01TO2p+01TO4O4O2Q3CQ5Mp+01TO2O2Q3CQ1fQ5LO1S5OQ3fp+01TQ3gQ3XQ1FQ5LO1Q5OO2O1O2O2O2n0100000020001S5PQ1QQ5PO1O2S5Qp+01Un0100000020100O8Q13f0Q5HO2O2pB0120O2f1Q1KQ10p+01RQ16O3S5Rg01EAS5SQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Wp,3bndp,2msp,2pmp+01Vp+01UO8Q13f0p+01VO2O2pB0120p+01Wg01E[S5TQ12p+01Wp,1Cp+01Vp,3bndp,2msp,2pmp+01Up+01TO8Q13p+01Wp+01UO2p+01Rp+01QO4O4Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Wp,3bndp,2msp,2pmQ3JQ11Q3Kg01F6S5UO1Q5Gp+01Vn0100000020100S5VQ3JQ11Q3KQ5UO1Q5Qp+01Un0100000020100O8Q13f0Q5VO2O2pB0120O2ei262U0pB0126f0O1g01FVQ5RO1g01FoS5WQ1Fp+01UO1p+01SO2g01GQS5XQ15Q1Fp+01UO1p+01SO2Q1^p+01SQ1Fp+01UO1O2Q3OQ1Fp+01UO1p+01SO2O3Q59Q3JQ5XQ15Q1Fp+01WO1p+01UO2Q1^p+01UQ1Fp+01WO1O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01[p,3bndp,2msp,2pmQ3NQ3JQ11f2Q3PQ3QQ3RQ3Sp+01ZQ1TO2Q3UQ10Q3>p+01ZO1Q16Q3VQ10Q3WQ19p+01ZO1O1Q3XQ18Q19p+01ZO1O1Q1Fp+01ZO1O2Q1Fp+01ZO1O4S5YO4O2Q1Fp+01ZO1O2Q1Fp+01ZO1O2S5ZQ3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01ZO1Q1Qp+01ZO1O2p+01XO2S5[Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01ZO1Q1TO2S5\Q3SQ3RQ3Qp+01ZQ3XQ1Qp+01ZO1Q1Fp+01ZO1O2S5]O2Q3]Q10Q3>p+01ZO1Q16Q3>p+01ZO1Q1Fp+01ZO1Q5]O6O2S5^Q3CQ1Sp+01ZO1Q1=Q1?O1O2S5_O2Q5^n0100000020000S5`O1S5aQ1fQ5`O1O2Q3PQ5`Q5aO2Q5`n0100000020101p+01Zn0100000020100S5bQ3UQ10Q3>Q5bO1Q1QQ5bO1S5cQ3VQ10Q3WQ19Q5bO1S5dO1Q3XQ18Q5dO1p+01XO2p+01XO4O4O2Q3CQ5cp+01XO2O2Q3CQ1fQ5bO1S5eQ3fp+01XQ3gQ3XQ1FQ5bO1Q5eO2O1O2O2O2n0100000020001S5fQ1QQ5fO1O2S5gQ3NQ3JQ11f2Q3PQ3QQ3RQ3Sp+01YQ1TO2S5hQ3UQ10Q3>p+01YO1Q16Q5YO4O2Q1Fp+01ZO1O2Q1Fp+01ZO1O2S5iQ3PQ3QQ3RQ3JQ11Q5[Q3JQ11Q3ZQ1QQ3JQ11Q5\Q3SQ3RQ3Qp+01YQ5]O2Q3]Q10Q3>p+01YO1Q16Q3>p+01YO1Q1Fp+01ZO1Q5]O6O2S5jQ5_O2Q5jn0100000020000S5kO1S5lQ1fQ5kO1O2Q3PQ5kQ5lO2Q5kn0100000020101p+01Yn0100000020100S5mQ3UQ10Q3>Q5mO1Q1QQ5mO1S5nQ3VQ10Q3WQ19Q5mO1S5oO1Q3XQ18Q5oO1p+01XO2p+01XO4O4O2Q3CQ5np+01XO2O2Q3CQ1fQ5mO1S5pQ3fp+01XQ3gQ3XQ1FQ5mO1Q5pO2O1O2O2O2n0100000020001S5qQ1QQ5qO1O2O8Q13f0Q5gO2O2pB0120O2f1Q15Q1Fp+01XO1p+01VO2Q5SQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01[p,3bndp,2msp,2pmQ3NQ5ZQ1QQ5ZO1O2S5rQ3NQ5iQ1QQ5iO1O2O8Q13f0Q5rO2O2pB0120Q10g01H5S5sp+01\f0O1Q14Q15Q16f0O2S5tQ1^f0Q3CQ16g01HOS5uQ10Q5YO2O2O2O2O2i271jpB0127S5vQ5TQ12Q5vp,1Cp+01Zp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ5hQ3UQ10Q3>p+01YO1Q16Q3VQ10Q3WQ19p+01YO1O1S5wQ3XQ18Q19p+01YO1O1Q1Fp+01YO1O2S5xQ1Fp+01YO1O4S5yO4S5zO2S5{Q1Fp+01YO1O2S5|Q1Fp+01YO1O2S5}Q1QQ5}O1O2S5~Q3NQ3PQ3QQ3RQ3Sp+01XQ1TO2S60Q3UQ10Q3>p+01XO1Q16Q5yO4S61O2S62Q1Fp+01YO1O2S63Q1Fp+01YO1O2S64Q1QQ64O1S65O2O8Q13Q5vQ5~O2S66g01IeS67Q5vp,1Cp+01Zp,3bndp,2msp,2pmQ5}Q64Q65g01KPS68Q5vp,1Cp+01Zp,3bndp,2msp,2pmQ5|Q63Q1Fp+01YO1g01M6S69Q5vp,1Cp+01Zp,3bndp,2msp,2pmQ5{Q62Q1Fp+01YO1g01N^S6:p+01[Q5vp,1Cp+01Zp,3bndp,2msp,2pmQ5hQ60Q5zQ61g01PDS6;p+01[p,1Cp+01Zp,3bndp,2msp,2pmp+01Yp+01XQ1Tp+01VO:g01QkS6<p+01[Q3>p+01YO1Q3>p+01XO1Q16Q5yf?O6O=O:O:O:Q3BQ10Q1Fp+01YO1Q10Q10Q1^f0Q3@Q1gp+01[O1Q3CQ1Fp+01[O1Q1Op+01[O1O2O2O2Q5sp+01^f1O1Q14Q15Q16f1O2S6=Q1^f1Q3CQ16f2O2O2O2O2pB1000pB1123pB0121Q3BQ10Q16Q10Q10Q1^f0Q3@Q1gp+01[O1Q3CQ1Fp+01[O1f1O2O2O2Q5sp+01^f1O1Q14Q6=Q1^f1Q3CQ16Q1Fp+01\O1O2O2O2O2pB1000pB1123pB0121Q10Q1^f0Q3@Q1gp+01ZO1Q3CQ1Fp+01ZO1Q16O2O2O2g01SJS6>f1Q3@Q1gp+01[O1Q1Qp+01[O1O2S6?O2g01T1S6@Q1^f1Q6?O2Q15Q6?f1O2O2Q6@Q1^f2Q3@Q1gp+01\O1Q1Qp+01\O1O2S6AO2Q15Q6Af2O2Q5sp+01_f3O1Q14Q17Q1^f3Q3CQ16Q1Fp+01]O1O2O2O2O2f0Q1^f3Q3@Q1gp+01]O1Q1Qp+01]O1O2S6BO2g01TQS6Cp+01`f4O1Q14Q15Q16f4O2S6DQ1^f4Q3CQ16Q1Fp+01^O1O2O2O2S6EfCf4f0O2O3i281LpB0128f0O1Q15Q6Bf3O2g01TkS6Fp+01`f4O1Q6Eg01UES6GQ1gp+01^O1Q1Qp+01^O1O2Q5sQ14Q1^Q1gp+01^O1Q1Qp+01^O1O2Q1KQ10Q3@Q1gp+01^O1Q1Qp+01^O1O2S6HQ1Qp+01^O1O3O2Q14Q15Q1Qp+01^O1Q1gp+01^O1O2Q1KQ10Q6HQ1gp+01^O1O3O2O2Q3@Q1gp+01_O1Q1Qp+01_O1O2Q10Q6GQ1gp+01`O1Q3CQ1Fp+01`O1Q16O2S6IO2Q5sQ14Q1^Q1gp+01`O1Q6IO2Q1KQ10Q3@Q1gp+01`O1Q6IO2S6JQ6IO3O2Q14Q15Q6IQ1gp+01`O1O2Q1KQ10Q6JQ1gp+01`O1O3O2O2Q3@Q1gp+01aO1Q3CQ1Fp+01aO1Q16O2O2Q10g01UgQ1TQ1hO2S6KQ1^Q16Q1TO2Q15Q16Q1hO2Q1^Q16Q1iO2pB1000pB1000S6LQ15Q16Q1TO2S6Mg01VOS6Ng01VkQ1TQ1hf1O3pB0000i292HapB0129S6OQ6MQ6NQ15Q16Q1iO2pB1000pB1129S6Pp-0p-0p-0p-0Q10Q10Q10Q10Q10Q10g01WOS6Qg01WoS6Rg01X[S6Sg01YGS6TQ10g01Z0S6UQ10g01ZYS6VQ6VQ6VQ6VQ6Vg01[8S6WO1O1S6XO1S6YO1S6ZO1S6[O2S6\Q6TQ10g01[WS6]Q10g01\@Q10g01\aQ1?O1O2S6^Q6UQ10Q6ZO2S6_O3S6`Q6TQ10Q6UQ10Q6YO2S6aQ6UQ10Q6XO2S6bO3O3O3S6cg01]?S6dO2S6eQ6QQ6RQ6eQ6QQ6RQ6SQ6TQ10Q6UQ10Q6VQ6[O1O2S6fQ6cO3Q6dO2S6gQ6QQ6RQ6gQ6QQ6RQ6SQ6TQ10Q6fQ6TQ10Q6bQ6UQ10Q6WO2S6hO3S6iO3Q6dO2Q6QQ6RQ6SQ6TQ10Q6\Q6TQ10Q6`Q6TQ10Q6aQ6TQ10Q6UQ10Q6VQ6WO1O2S6jQ6hO3S6kO3S6lO3S6mO3Q6dO2Q6QQ6RQ6SQ6mQ6dO2Q6QQ6RQ6SQ6TQ10Q6\Q6iO3Q6dO2g01]kS6nQ6RO1O3O3O3O3O3O3O3O3g01^KS6oQ6RO1g01^kS6pQ10Q6pQ10g01_IS6qQ10f4O2S6rf2Q6qQ10f6O2O4S6sf1Q6pQ10Q6qQ10f5O2S6tf3g01_gS6uQ10O1O4S6vO4S6wg01`ES6xQ10O1g01`cS6yg01aGS6zQ10O1g01b2S6{g01bQS6|Q6|g01c1S6}g01cQS6~Q6zQ10O1Q6{Q6|Q6|Q6}g01d5S70Q6zQ10O1Q6{Q6|Q6|Q6}g01dYS71Q6zQ10O1Q6{Q6|Q6|Q6}f8O6S72g01e=S73Q6zQ10O1Q6{Q6|Q6|Q6}g01eaS74Q10g01fLS75Q10Q1@O2S76g01foS77g01gVS78Q10Q75Q10Q1>Q1?O1O2S79g01h9S7:Q10Q16O2S7;O3O4g01h\S7<O7O7Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q71Q6zQ10O1Q6{Q6|Q6|Q6}f9O6S7=Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q76Q77Q75Q10Q1ZQ1?O1O2S7>O4Q7<O7O7O7g01i<S7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q6~Q6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7>g01i^S7@Q75Q10Q1>Q1ZQ1?O1O1O2S7AO4Q7<O7S7BQ73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q75Q10Q1ZQ1>Q1?O1O1O2S7CQ77Q7AO4Q7<O7O7Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q71Q6zQ10O1Q6{Q6|Q6|Q6}f:O6S7DQ73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7CQ77Q7>O4Q7<O7O7O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7Cg01jES7EQ75Q10Q1?O2S7FO4Q7<O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7FQ7@Q76O4Q7<O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7;Q7EQ7>O4Q7<O7Q71Q6zQ10O1Q6{Q6|Q6|Q6}f;O6S7GO7Q7?Q6|O1Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7;Q7EQ7FO4Q7<O7S7HQ73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7FQ7@Q78Q10Q7;Q79O3O4Q7<O7O7O8O8O8O8O8g01jlQ6zQ10O1Q6}O2S7Ig01kNf0f2Q3HQ3JQ5UO2Q1KQ3Jg01l@f0f2O2Q5UO3dg01llQ10Q16f1O3O4S7Ji2:4__ffpB212:i2;8__varmappB212;i2<5__witpB212<i2=4__x1pB012=i2>4__x2pB012>i2?4__x3pB012?i2@4__x4pB012@i2A4__x5pB012Ai2B4__x6pB012Bi2C4__p1pB012Ci2D4__p2pB012Di2E4__p3pB012Ei2F4__p4pB012Fp-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q5sQ14f6Q1KQ10f3Q3Cf1Q16O2O3O2Q14f7Q1KQ10f3f2O3O2O2Q5sQ14Q1^f3f6O2S7KQ1KQ10f5f6O3O2Q14f9Q1KQ10f5f3O3S7LO2O2Q15f6f2O2Q7KQ14Q15Q16f6O2S7Mf=O2Q14Q15Q16f5O2S7NQ1^f5Q3CQ16f6O2O2O2pB1000pB1000pB1000pB1000pB1000pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112DpB112EpB112Ff0Q1^Q1gp+01eO1Q1iO2Q15Q1Qp+01eO1Q1gp+01eO1O2Q15Q3CQ1Fp+01eO1Q16O2S7OQ1gp+01eO1O2Q1^Q1gp+01eO1Q7OO2Q1Qp+01eO1f5f3Q1gp+01eO1Q1Fp+01eO1f;f4f6f7f:fMO?i2G7__arithpB212Gi2H6__sat4pB212Hi2I6__sat5pB212Ii2J2z3pB212Ji2K2H3pB212Ki2L2z2pB212Li2M2H2pB212MO3pB0128f0O1i2N1ln200112400021012N1112NpB2124pB0122pB0123Q1Op+01YO1fvO6Q5uQ10Q5yO2g01mKS7PQ5wQ5xQ1Fp+01YO1p-0Q10Q6nQ6RO1Q6oQ6RO1Q6qQ10f1O2S7QQ6xQ10O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7:Q10Q1EO2Q7EQ7FO4Q7<O7Q71Q6zQ10O1Q6{Q6|Q6|Q6}f3O6S7RO7Q7?Q6|O1Q7HO8Q7IQ7JpB212:pB212;pB212<pB012=pB012CS7Sp-0Q10Q14Q15Q1Ef0O2f1O2Q6=pB1000pB112=pB112CS7Tf0Q15Q1Fp+01ZO1Q1HO2Q1Fp+01ZO1p+01DO3pB212GO4O6Q10Q1^f0Q3@Q1gQ5rO1Q3CQ1QQ5rO1Q1OQ5rO1O2O2O2Q5sp+01]f1O1Q14Q6=Q1^f1Q3CQ16Q5uQ10Q3VQ10Q3WQ19p+01[O1O1Q3XQ18Q19p+01[O1O1Q1Fp+01[O1O2Q1Fp+01[O1O4O2O2O2O2O2pB1000pB1123S7UeQ7UeQ66eO4O4i2O2C1pB012Of0O1Q1^p+01VQ1Fp+01XO1O2Q3BQ10Q1MQ1TQ1Fp+01YO1O2S7VQ10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01\p,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11Q3OQ3Xf1Q1Qp+01[O1O2p+01YO2S7WQ3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01[O1Q1TO2S7XQ3SQ3RQ3Qp+01[Q3XQ1Qp+01[O1Q1Fp+01[O1O2S7YO2Q3]Q10Q3>p+01[O1Q16Q3>p+01[O1Q1Fp+01[O1Q7YO6O2S7ZQ3CQ1Sp+01[O1Q1=Q1?O1O2S7[O2Q7Zn0100000020000S7\O1S7]Q1fQ7\O1O2Q3PQ7\Q7]O2Q7\n0100000020101p+01[n0100000020100S7^Q3UQ10Q3>Q7^O1Q1QQ7^O1S7_Q3VQ10Q3WQ19Q7^O1S7`O1Q3XQ18Q7`O1p+01YO2p+01YO4O4O2Q3CQ7_p+01YO2O2Q3CQ1fQ7^O1S7aQ3fp+01YQ3gQ3XQ1FQ7^O1Q7aO2O1O2O2O2S7bQ1QQ7bO1O2S7cQ3NQ3PQ3QQ3RQ3JQ11Q7WQ3JQ11Q3ZQ1QQ3JQ11Q7XQ3SQ3RQ3Qp+01ZQ7YO2Q3]Q10Q3>p+01ZO1Q16Q3>p+01ZO1Q1Fp+01[O1Q7YO6O2S7dQ7[O2Q7dn0100000020000S7eO1S7fQ1fQ7eO1O2Q3PQ7eQ7fO2Q7en0100000020101p+01Zn0100000020100S7gQ3UQ10Q3>Q7gO1Q1QQ7gO1S7hQ3VQ10Q3WQ19Q7gO1S7iO1Q3XQ18Q7iO1p+01YO2p+01YO4O4O2Q3CQ7hp+01YO2O2Q3CQ1fQ7gO1S7jQ3fp+01YQ3gQ3XQ1FQ7gO1Q7jO2O1O2O2O2S7kQ1QQ7kO1O2O8Q13f0Q7cO2O2pB0120O2pB0121Q5WQ3XQ7VQ1Qp+01YO1O2S7lp+01WO2Q5XQ15Q7lp+01WO2Q1^p+01WQ7lO2Q3OQ7lp+01WO2O3Q3OQ3XQ1MQ1TQ1Fp+01ZO1O2Q1Qp+01ZO1O2p+01XO2Q3JQ5XQ15Q3XQ1MQ1TQ1Fp+01[O1O2Q1Qp+01[O1O2S7mp+01YO2Q1^p+01YQ7mO2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01_p,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11f2Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1Sp+01^O1Q1TO2S7nQ3SQ3RQ3Qp+01^Q3XQ1Qp+01^O1Q1Fp+01^O1O2S7oO2Q3]Q10Q3>p+01^O1Q16Q3>p+01^O1Q1Fp+01^O1Q7oO6S7pO2S7qQ3CQ1Sp+01^O1Q1=Q1?O1O2S7rO2Q7qn0100000020000S7sO1S7tQ1fQ7sO1O2Q3PQ7sQ7tO2Q7sn0100000020101p+01^n0100000020100S7uQ3UQ10Q3>Q7uO1Q1QQ7uO1S7vQ3VQ10Q3WQ19Q7uO1S7wO1Q3XQ18Q7wO1p+01\O2p+01\O4O4O2Q3CQ7vp+01\O2O2Q3CQ1fQ7uO1S7xQ3fp+01\Q3gQ3XQ1FQ7uO1Q7xO2O1O2O2O2S7yQ1QQ7yO1O2S7zQ3NQ3PQ3QQ3RQ3JQ11f2Q3JQ11Q3ZQ1QQ3JQ11Q7nQ3SQ3RQ3Qp+01]Q7oO2Q3]Q10Q3>p+01]O1Q16Q3>p+01]O1Q1Fp+01^O1Q7oO6S7{O2S7|Q7rO2Q7|n0100000020000S7}O1S7~Q1fQ7}O1O2Q3PQ7}Q7~O2Q7}n0100000020101p+01]n0100000020100S80Q3UQ10Q3>Q80O1Q1QQ80O1S81Q3VQ10Q3WQ19Q80O1S82O1Q3XQ18Q82O1p+01\O2p+01\O4O4O2Q3CQ81p+01\O2O2Q3CQ1fQ80O1S83Q3fp+01\Q3gQ3XQ1FQ80O1Q83O2O1O2O2O2S84Q1QQ84O1O2O8Q13f0Q7zO2O2pB0120O2f1Q15Q3XQ1MQ1TQ1Fp+01\O1O2Q1Qp+01\O1O2S85p+01ZO2Q10p-0pB1000Q3?f0Q3>p+01^O1Q3>p+01]O1O3S86Q10Q14Q5tQ1^f0Q3XQ1Qp+01`O1Q1Fp+01`O1O2S87O2O2f3Q3CQ1Fp+01aO1f1O2O1pB1000i2P1kpB112PS88g01o5f2Q3>p+01`O1Q3>p+01_O1Q16Q1Fp+01`O1Q87f1Q10Q10Q10Q6QQ6RQ6SQ6TQ10Q6bQ6kO3Q6dO2Q6nQ6RO1O3Q6oQ6RO1Q6pQ10Q6qQ10f2O2S89f1Q6qQ10f3O2O4Q6xQ10O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10g020ZS8:Q10g021=S8;Q10Q7:Q10Q1TO2S8<Q79O3Q7FO3Q7EQ7>O4Q7<O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7>Q7@Q79O4Q7<O7Q7?Q6|O1Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7;Q7EQ8:Q10Q7FQ79O3S8=O4Q7<O7O8O8Q7IQ7JpB212:pB212;pB212<pB012=pB012>pB012?Q10Q10Q10Q15Q3XQ1MQ1Tf1O2S8>f0O2f2O2Q1^f3f2O2Q15Q16Q3Xf2f3O2S8?O2pB1000pB1000pB112=pB112>pB112?f0p+01_Q1Fp+01aO1Q1Qp+01aO1f4f8O5pB212GQ7SQ7Tf0Q15Q1Fp+01aO1Q1HO2Q1Fp+01aO1p+01KO3pB212GQ3BQ10Q1MQ1TQ1Fp+01`O1O2Q10Q15Q3CQ1Fp+01aO1Q3XQ1Qp+01aO1Q1Fp+01aO1O2S8@O2f0O2pB0121Q10Q10Q6nQ6RO1Q6oQ6RO1Q6pQ10Q89f1Q6uQ10O1O4Q6xQ10O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q79Q7EQ8;Q10Q8<Q7FO3S8AO4Q7<O7Q7?Q6|O1Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q78Q10Q7FQ8:Q10Q79Q7FO3O3Q7EQ8AO4Q7<O7O8Q7IQ7JpB212:pB212;pB212<pB012=pB012>Q10Q10Q15f1Q1MQ1Tf0O2O2Q15Q3Cf1Q3Xf2f1O2O2Q8>O2pB1000pB112=pB112>f0Q1Qp+01aO1Q1Fp+01aO1fnO3pB212GQ3=Q10Q3>p+01`O1O2fGO6f0O;i2Q2HKpB012Qi2R2HPpB012Ri2S1PpB012SQ10p-0pB1000Q86Q88Q3?Q10Q5sf3f0O1Q14Q5tQ1^f0Q3CQ16Q8@O2O2O2O2pB0127Q3]Q10Q3>p+01`O1Q16Q3>p+01`O1Q1Fp+01`O1Q87O6Q3]Q10Q3>p+01_O1Q16Q3>p+01_O1Q1Fp+01`O1Q87O6O3pB1000pB1000pB112Sf0p+01`fDQ10Q14Q5tQ1^f0Q3XQ1Qp+01_O1Q1Fp+01_O1O2S8BO2O2fEQ3CQ1Fp+01`O1f1O2Q6GQ1gp+01`O1Q1Qp+01`O1O2Q5sQ14Q1^Q1gp+01`O1Q1Qp+01`O1O2Q1KQ10Q3@Q1gp+01`O1Q1Qp+01`O1O2S8CQ1Qp+01`O1O3O2Q14Q15Q1Qp+01`O1Q1gp+01`O1O2Q1KQ10Q8CQ1gp+01`O1O3O2O2Q3@Q1gp+01aO1Q1Qp+01aO1O2Q10p-0p-0Q10Q10Q10Q10Q10Q6QQ6RQ6SQ6TQ10Q6aQ6TQ10Q6]Q10Q6^Q6bO3Q6kO3S8DO3Q6dO2Q6QQ6RQ6SQ8DQ6dO2Q6nQ6RO1O3O3Q6oQ6RO1Q6pQ10Q6pQ10Q6rf2Q6uQ10O1O4f1Q6vO4Q6xQ10O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q6~Q6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q71Q6zQ10O1Q6{Q6|Q6|Q6}f7O6Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7>Q77Q76O4Q7<O7O7Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q76Q7EQ7CO4Q7<O7Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7>Q77Q7CO4Q7<O7O7O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q72Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q79Q7@Q8:Q10Q76Q7FO3O4Q7<O7O7Q7?Q6|O1Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q78Q10Q7FQ79O3Q7@Q7>O4Q7<O7O8O8Q7IQ7JpB212:pB212;pB212<pB012=pB012>pB012?pB012@pB012ApB012CpB012Dp-0p-0Q10Q10Q10Q10Q10Q5sQ14f5Q1KQ10f2f3O3O2Q14Q15f3f4O2Q1KQ10f2f4O3O2O2Q14f7Q1^f2Q3Xf4f1O2O2O2Q1^Q3Cf2f3O2f4O2pB1000pB1000pB112=pB112>pB112?pB112@pB112ApB112CpB112Df0Q6DQ1^Q1gp+01cO1Q1Qp+01cO1O2Q1gp+01cO1Q1Qp+01cO1f1f4Q1Fp+01cO1f2f3O9pB212GpB212LpB212MO2i2T2HkpB012TpB012PO3Q3?Q10Q5sp+01af0O1Q14Q5tQ1^f0Q3CQ16Q8BO2O2O2O2pB0127Q7pQ7{O3g021`S8EQ1Sp+01_O1Q1TO2Q5XQ1^Q1Sp+01_O1Q1TO2Q15Q1TQ1Sp+01_O1O2Q3ZQ1Sp+01_O1Q1TO2O3Q3ZQ1Sp+01`O1Q1TO2Q3JQ5XQ1^Q1Sp+01aO1Q1TO2Q15Q1TQ1Sp+01aO1O2Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01ep,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11Q3ZQ1QQ3JQ11f2Q3SQ3RQ3Qp+01dQ3XQ1Qp+01dO1Q1Fp+01dO1O2S8FO2Q3]Q10Q3>p+01dO1Q16Q3>p+01dO1Q1Fp+01dO1Q8FO6O2S8GQ3CQ1Sp+01dO1Q1=Q1?O1O2S8HO2S8IQ8Gn0100000020000S8JO1S8KQ1fQ8JO1O2Q3PQ8JQ8KO2Q8Jn0100000020101S8LQ3UQ10Q3>Q8LO1Q1QQ8LO1S8MQ3VQ10Q3WQ19Q8LO1S8NO1Q3XQ18Q8NO1p+01bO2p+01bO4O4O2Q3CQ8Mp+01bO2O2Q3CQ1fQ8LO1S8OQ3fp+01bQ3gQ3XQ1FQ8LO1Q8OO2O1O2O2O2S8PQ1QQ8PO1O2S8QQ3NQ3PQ3QQ3RQ3JQ11Q3ZQ1QQ3JQ11f2Q3SQ3RQ3Qp+01cQ8FO2Q3]Q10Q3>p+01cO1Q16Q3>p+01cO1Q1Fp+01dO1Q8FO6O2S8RQ8HO2S8SQ8Rn0100000020000S8TO1S8UQ1fQ8TO1O2Q3PQ8TQ8UO2Q8Tn0100000020101S8VQ3UQ10Q3>Q8VO1Q1QQ8VO1S8WQ3VQ10Q3WQ19Q8VO1S8XO1Q3XQ18Q8XO1p+01bO2p+01bO4O4O2Q3CQ8Wp+01bO2O2Q3CQ1fQ8VO1S8YQ3fp+01bQ3gQ3XQ1FQ8VO1Q8YO2O1O2O2O2S8ZQ1QQ8ZO1O2O8Q13f0Q8QO2O2pB0120O2f1Q1^Q1Sp+01bO1Q1TO2Q3Dp+01ep,1Cp+01dp,3bndp,2msp,2pmp+01cp+01bp+01`O9S8[Q1KQ11Q3Ep+01cO1Q3Ep+01bO1O3S8\Q3FQ10Q1fp+01dO1Q1fp+01cO1Q3GQ10Q1fp+01dp+01cf0Q11Q3HQ10Q1ff0O1O2pB0124S8]O6O4S8^Q1KQ10Q1fp+01cO1Q1fp+01dO1O3S8_Q3BQ10Q1fp+01eO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01hp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11Q3ZQ3XQ1Qp+01gO1Q1Fp+01gO1O2S8`Q1fp+01gO1O2S8aQ3PQ3SQ3RQ3Qp+01gQ8`O2Q3]Q10Q3>p+01gO1Q16Q3>p+01gO1Q1Fp+01gO1Q8`O6O2S8bQ3CQ1Sp+01gO1Q1=Q1?O1O2S8cO2S8dQ8`O2Q8dn0100000020000S8eQ3UQ10Q3>Q8eO1Q1QQ8eO1S8fQ3VQ10Q3WQ19Q8eO1S8gO1Q3XQ18Q8gO1p+01eO2p+01eO4O4O2Q3CQ8fp+01eO2S8hO2Q3CQ1fQ8eO1S8iQ3fp+01eQ3gQ3XQ1FQ8eO1Q8iO2O1O2O2O2Q8hO2S8jQ3NQ3PQ3QQ3RQ3JQ11Q3ZQ8`f1O2S8kQ3PQ3SQ3RQ3Qp+01fQ8`O2Q3]Q10Q3>p+01fO1Q16Q3>p+01fO1Q1Fp+01gO1Q8`O6O2S8lQ8cO2S8mQ8`O2Q8mn0100000020000S8nQ3UQ10Q3>Q8nO1Q1QQ8nO1S8oQ3VQ10Q3WQ19Q8nO1S8pO1Q3XQ18Q8pO1p+01eO2p+01eO4O4O2Q3CQ8op+01eO2S8qO2Q3CQ1fQ8nO1S8rQ3fp+01eQ3gQ3XQ1FQ8nO1Q8rO2O1O2O2O2Q8qO2O8Q13f0Q8jO2O2pB0120O2pB0121Q8EQ3XQ1Qp+01eO1Q1Fp+01eO1O2S8sQ1fp+01eO1O2S8tQ5XQ1^Q8sQ1fp+01eO1O2Q15Q1fp+01eO1Q8sO2Q3ZQ8sQ1fp+01eO1O2O3S8uQ3ZQ3XQ1Qp+01fO1Q1Fp+01fO1O2Q1fp+01fO1O2S8vQ3JQ5XQ1^Q8`Q1fp+01gO1O2S8wQ15Q1fp+01gO1Q8`O2S8xQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01kp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11f2Q3PQ3SQ3RQ3Qp+01jQ3XQ1Qp+01jO1Q1Fp+01jO1O2S8yO2Q3]Q10Q3>p+01jO1Q16Q3>p+01jO1Q1Fp+01jO1Q8yO6O2S8zQ3CQ1Sp+01jO1Q1=Q1?O1O2S8{O2S8|Q8yO2S8}Q8|n0100000020000S8~Q3UQ10Q3>Q8~O1Q1QQ8~O1S90Q3VQ10Q3WQ19Q8~O1S91O1Q3XQ18Q91O1p+01hO2p+01hO4O4O2Q3CQ90p+01hO2S92O2Q3CQ1fQ8~O1S93Q3fp+01hQ3gQ3XQ1FQ8~O1Q93O2O1O2O2O2Q92O2S94Q3NQ3PQ3QQ3RQ3JQ11f2Q3PQ3SQ3RQ3Qp+01iQ8yO2Q3]Q10Q3>p+01iO1Q16Q3>p+01iO1Q1Fp+01jO1Q8yO6O2S95Q8{O2S96Q8yO2S97Q96n0100000020000S98Q3UQ10Q3>Q98O1Q1QQ98O1S99Q3VQ10Q3WQ19Q98O1S9:O1Q3XQ18Q9:O1p+01hO2p+01hO4O4O2Q3CQ99p+01hO2S9;O2Q3CQ1fQ98O1S9<Q3fp+01hQ3gQ3XQ1FQ98O1Q9<O2O1O2O2O2Q9;O2O8Q13f0Q94O2O2pB0120O2f1Q1^Q3XQ1Qp+01hO1Q1Fp+01hO1O2S9=Q1fp+01hO1O2S9>Q3Dp+01kp,1Cp+01jp,3bndp,2msp,2pmp+01ip+01hp+01fO9S9?Q1KQ11Q3Ep+01iO1Q3Ep+01hO1O3S9@Q3FQ3sQ19p+01jO1Q19p+01iO1Q3GQ3sQ19p+01jp+01if0Q3tO6O4S9AQ1KQ3sQ19p+01iO1Q19p+01jO1O3S9BQ3BQ3sQ19p+01kO1Q3sQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01np,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3PQ3SQ3RQ3Qp+01mQ3XQ1Qp+01mO1Q1Fp+01mO1O2S9CO2S9DQ3]Q10Q3>p+01mO1Q16Q3>p+01mO1Q1Fp+01mO1Q9CO6S9EO2S9FQ3CQ1Sp+01mO1Q1=Q1?O1O2S9GO2S9HQ9CO2Q3UQ10Q9EQ9CQ3VQ10Q3WQ19p+01mO1O1S9IQ3XQ18Q19p+01mO1O1S9Jp+01kO2S9Kp+01kO4S9LO4S9MO2Q3CQ9Cp+01kO2S9NO2Q3CQ9CQ3fp+01kQ3gQ3XQ1Fp+01mO1Q9CO2O1O2O2S9OO2Q9NO2S9PQ3NQ3PQ3QQ3RQ3PQ3SQ3RQ3Qp+01lQ9CO2S9QQ3]Q10Q3>p+01lO1Q16Q3>p+01lO1Q1Fp+01mO1Q9CO6S9RO2S9SQ9GO2S9TQ9CO2S9UQ3UQ10Q9RQ9CQ3VQ10Q3Wf1O1Q3XQ18f1O1p+01kO2p+01kO4O4S9VO2Q9NO2Q3CQ9CQ3fp+01kQ3gQ3XQ1Fp+01lO1Q9CO2O1O2O2S9WO2Q9NO2O8Q13f0Q9PO2S9XO2pB0120O2pB0125Q3FQ10Q1Fp+01kO1Q1Fp+01jO1Q3GQ10Q1Fp+01kp+01jf1Q3IO6O4S9YQ1KQ10Q1Fp+01jO1Q1Fp+01kO1O3S9ZQ3BQ10Q1Fp+01lO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01op,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3PQ3SQ3RQ3Qp+01nQ3XQ1Qp+01nO1Q1Fp+01nO1O2S9[O2Q3]Q10Q3>p+01nO1Q16Q3>p+01nO1Q1Fp+01nO1Q9[O6S9\O2S9]Q3CQ1Sp+01nO1Q1=Q1?O1O2S9^O2S9_Q9[O2Q3UQ10Q9\Q9[Q3VQ10Q3WQ19p+01nO1O1Q3XQ18Q19p+01nO1O1S9`p+01lO2p+01lO4S9aO4S9bO2Q3CQ9[p+01lO2S9cO2Q3CQ9[Q3fp+01lQ3gQ3XQ1Fp+01nO1Q9[O2O1O2O2S9dO2Q9cO2S9eQ3NQ3PQ3QQ3RQ3PQ3SQ3RQ3Qp+01mQ9[O2Q3]Q10Q3>p+01mO1Q16Q3>p+01mO1Q1Fp+01nO1Q9[O6S9fO2S9gQ9^O2S9hQ9[O2Q3UQ10Q9fQ9[Q9aO4S9iO2Q9cO2Q3CQ9[Q3fp+01lQ3gQ3Xf1Q9[O2O1O2O2S9jO2Q9cO2O8Q13f0Q9eO2O2pB0120O2pB0121Q5SQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01np,3bndp,2msp,2pmQ9PQ3NQ3PQ3QQ3RQ9UQ3UQ10Q9RQ9CQ9LO4S9kO2Q9NO2Q9OO2Q9NO2O8Q9XO2pB0120Q10Q5sQ10Q5sp+020f0O1Q14Q5tQ1^f0Q3CQ16Q9[O2S9lO2O2O2pB0127S9mf0O1Q14Q15Q9Cf0O2Q1^f0Q3CQ9CQ5uQ10Q9LO2S9nO2O2O2O2pB0127S9oQ5TQ12Q9op,1Cp+01mp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3PQ3SQ3RQ3Qp+01lQ3XQ1Qp+01lO1Q1Fp+01lO1O2S9pO2S9qQ3]Q10Q3>p+01lO1Q16Q3>p+01lO1Q1Fp+01lO1Q9pO6S9rO2S9sQ3CQ1Sp+01lO1Q1=Q1?O1O2S9tO2S9uQ9pO2S9vQ3UQ10Q9rQ9pQ3VQ10Q3WQ19p+01lO1O1S9wQ3XQ18Q19p+01lO1O1p+01jO2S9xp+01jO4S9yO4S9zO2S9{Q3CQ9pp+01jO2S9|O2S9}Q3CQ9pQ3fp+01jQ3gQ3XQ1Fp+01lO1Q9pO2O1O2O2S9~O2S:0Q9|O2S:1Q3NQ3PQ3QQ3RQ3PQ3SQ3RQ3Qp+01kQ9pO2S:2Q3]Q10Q3>p+01kO1Q16Q3>p+01kO1Q1Fp+01lO1Q9pO6S:3O2S:4Q9tO2S:5Q9pO2S:6Q3UQ10Q:3Q9pQ9yO4S:7O2S:8Q9|O2S:9Q9~O2S::Q9|O2O8Q13Q9oQ:1O2S:;Q67Q9op,1Cp+01mp,3bndp,2msp,2pmQ:0Q::Q9|Q68Q9op,1Cp+01mp,3bndp,2msp,2pmQ9}Q:9Q9~Q69Q9op,1Cp+01mp,3bndp,2msp,2pmQ9{Q:8Q9|Q6:Q10Q5sp+01of0O1Q14Q5tQ1^f0Q3CQ16Q9CO2O2O2O2pB0127S:<Q9op,1Cp+01mp,3bndp,2msp,2pmQ9vQ:6Q9zQ:7Q68Q:<p,1Cp+01mp,3bndp,2msp,2pmQ9uQ:5Q9pQ6;Q:<p,1Cp+01mp,3bndp,2msp,2pmQ9sQ:4Q9tQ6:p+01nQ:<p,1Cp+01mp,3bndp,2msp,2pmQ9qQ:2Q9rQ:3Q69p+01np,1Cp+01mp,3bndp,2msp,2pmp+01lp+01kQ9pp+01iO:f=O=S:=O:O:Q6<Q:<Q9rQ:3Q9pQ9yf=O6S:>O=O:O:O:Q3BQ10p+01jQ10Q10Q1^f0Q3@Q1gp+01nO1Q3CQ9cQ1Op+01nO1O2O2O2Q5sQ5sp+021f1O1Q14Q6=Q1^f1Q3CQ16Q3XQ1Qp+01oO1Q1Fp+01oO1O2S:?O2S:@O2O2O2S:AQ14Q15Q:?f1O2S:BQ1^f1Q3CQ:?f2O2O2O2O2pB1000pB1123pB0121Q3BQ10Q16Q10Q10Q1^f0Q3@Q1gp+01nO1Q3CQ9cf1O2O2O2Q5sQ:AQ14Q:BQ1^f1Q3CQ:?p+01mO2S:CO2O2O2pB1000pB1123pB0121Q10Q1^f0Q3@Q1gp+01mO1Q3CQ9NQ16O2O2O2Q6>f1Q3@Q1gp+01nO1Q1Qp+01nO1O2S:DO2Q6@Q1^f1Q:DO2Q15Q:Df1O2O2Q6@Q1^f2Q3@Q1gp+01oO1Q1Qp+01oO1O2S:EO2Q15Q:Ef2O2Q5sQ5sp+022f3O1Q14Q17Q1^f3Q3CQ16Q3XQ1Qp+020O1Q1Fp+020O1O2S:FO2S:GO2O2O2Q14Q15Q:Ff3O2Q1^f3Q3CQ:Fp+01nO2S:HO2O2O2f0Q1^f3Q3@Q1gp+020O1Q1Qp+020O1O2S:IO2Q6CQ5sp+023f4O1Q14Q6DQ1^f4Q3CQ16Q3XQ1Qp+021O1Q1Fp+021O1O2S:JO2S:KO2O2S:LO2Q14Q15Q:Jf4O2S:MQ1^f4Q3CQ:Jp+01oO2S:NO2O2Q6Cp+023f4O1Q:LfVf4f0O2O3O3pB0128f0O1Q15Q:If3O2Q6>f4Q:JO2Q6@Q1^f4Q:JO2Q:MO2Q6@Q1^f5Q3XQ1Qp+022O1Q1Fp+022O1O2S:OO2Q15Q:Of5O2Q5sQ5sp+025f6O1Q14Q7MQ1^f6Q3CQ16Q3XQ1Qp+023O1Q1Fp+023O1O2S:PO2O2O2O2Q14Q15Q:Pf6O2S:QQ1^f6Q3CQ:Pp+021O2O2O2O2f0Q1^f6Q:PO2Q6CQ5sp+026f7O1Q14Q15Q16f7O2S:RQ1^f7Q3CQ16Q3XQ1Qp+024O1Q1Fp+024O1O2S:SO2S:TO2O2S:UO2S:VQ14Q15Q:Sf7O2Q1^f7Q3CQ:Sp+022O2S:WO2O2S:XQ6Fp+026f7O1Q:UQ6GQ1gp+024O1Q1Qp+024O1O2S:YQ5sQ14Q1^Q1gp+024O1Q1Qp+024O1O2Q1KQ10Q3@Q1gp+024O1Q1Qp+024O1O2S:ZQ1Qp+024O1O3O2Q14Q15Q1Qp+024O1Q1gp+024O1O2Q1KQ10Q:ZQ1gp+024O1O3O2O2S:[Q3@Q1gp+025O1Q1Qp+025O1O2S:\Q10Q6GQ1gp+026O1Q3CQ3CQ3XQ1Qp+026O1Q1Fp+026O1O2p+024O2Q16O2S:]O2S:^Q5sQ14Q1^Q1gp+026O1Q:]O2Q1KQ10Q3@Q1gp+026O1Q:]O2S:_Q:]O3O2Q14Q15Q:]Q1gp+026O1O2Q1KQ10Q:_Q1gp+026O1O3O2O2S:`Q3@Q1gp+027O1Q3CQ3CQ3XQ1Qp+027O1Q1Fp+027O1O2p+025O2Q16O2S:aO2S:bQ10Q6KQ6LQ6OQ6Pp-0p-0Q10Q10Q10Q10Q10Q10Q6QQ6RQ6SQ6TQ10Q6]Q10Q6^Q6\O3Q6lO3S:cQ6dO2Q6QQ6RQ6SQ6TQ10Q6fQ:cO3Q6dO2Q6nQ6RO1O3O3Q6oQ6RO1Q6wQ6xQ10O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q6~Q6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q76Q7@Q79O4Q7<O7Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7AQ77Q79O4Q7<O7O7Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q72Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7AQ77Q76O4Q7<O7S:dO7O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7FQ7@Q8:Q10Q79Q7>O3S:eO4Q7<O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7AQ7EQ7FO4Q7<O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7FQ7@Q7CO4Q7<O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7;Q7EQ76O4Q7<O7Q7=O7Q7?Q6|O1Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q7HQ73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7FQ7@Q78Q10Q7;Q:eO3O4Q7<O7O7O8O8O8O8O8Q7IQ7JpB212:pB212;pB212<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DS:fp-0p-0Q10Q10Q10Q10Q10Q10Q5sQ14Q1^f3f1O2Q1KQ10f5f1O3O2Q14f6Q7LO2O2Q1^f1Q8?O2Q15f7f2O2Q1^f3f7O2Q14Q:Rf;O2Q14Q7NQ1^f5Q3CQ16Q3Xf6f7O2O2O2O2pB1000pB1000pB1000pB1000pB1000pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112DS:gf0Q1^Q1gp+02;O1Q1iO2Q15Q1Qp+02;O1Q1gp+02;O1O2S:hf5f3Q1gp+02;O1Q1Fp+02;O1Q1Qp+02;O1f>f6f7f:f=fcO=pB212GpB212HpB212IpB212JpB212KpB212LpB212MO3O3pB012Nf0O1Q:QQ6FQ:VQ:XQ:YQ:[Q:\Q10Q:^Q:`Q:bQ10Q6KQ6LQ6OQ6Pp-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q6QQ6RQ6SQ6TQ10Q6\Q6TQ10Q6`Q6TQ10Q6bQ6jO3S:iO3O3S:jQ6dO2Q6QQ6RQ6SQ6TQ10Q6fQ:jO3Q6dO2Q6QQ6RQ6SQ6TQ10Q6fQ6kO3Q6dO2Q6QQ6RQ6SQ6TQ10Q6\Q6kO3Q6dO2S:kQ6nQ6RO1O3O3O3O3Q6oQ6RO1Q6pQ10Q6sf1Q6pQ10Q6tf3Q6qQ10f7O2O4O4Q6xQ10O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q6~Q6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q7=Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7AQ77Q78Q10Q78Q10Q8=Q76O3S:lQ7;O3O4Q7<O7O7Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q7DQ73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7AQ77Q7CO4Q7<O7O7O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q6~Q6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7CQ7@Q7FO4Q7<O7Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q75Q10Q1[O2S:mQ77Q7FO4Q7<O7O7Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q7GQ73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q:mQ77Q7CO4Q7<O7O7O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q8=Q7EQ7>O4Q7<O7S:nQ7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q:mQ7EQ7>O4Q7<O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q7BQ7?Q6|O1Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q:nQ73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7>Q7@Q:lO4Q7<O7O7O8O8O8O8O8Q7IQ7JpB212:pB212;pB212<pB012=pB012>pB012?pB012@pB012ApB012Bi2U4__x7pB012UpB012CpB012DpB012ES:op-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q5sQ14f7Q1KQ10f5Q3CQ3CQ3Xf0f1O2f3O2Q16O2O3O2Q14f8Q1KQ10f5f4O3O2O2Q5sQ14Q1^f5f1O2Q1KQ10f7f1O3O2Q14f:Q1KQ10f7f5O3O2O2Q15Q8?f4O2Q15f9f5O2Q1^f6f9O2Q14Q15Q3Xf5f6O2S:pf7O2Q1^f7Q3CQ:pf8O2O2O2pB1000pB1000pB1000pB1000pB1000pB112=pB112>pB112?pB112@pB112ApB112BpB112UpB112CpB112DpB112ES:qf0Q:hQ15Q3CQ3CQ3XQ1Qp+02;O1Q1Fp+02;O1O2p+029O2Q16O2S:rQ1gp+02;O1O2Q1^Q1gp+02;O1Q:rO2f5f3Q1gp+02;O1p+029f>Q1Fp+02;O1Q1Qp+02;O1f4f6f7f:f=O?pB212GpB212HpB212IpB212JpB212KpB212LpB212MO3pB012Nf0O1n200112400021112N1112NpB2124pB0128f0O1n200112400021112N1112NpB2124pB0122pB0123Q1Op+01lO1p+01JO6Q5uQ10Q9yO2Q7PQ9wQ9xp+01jp-0Q10Q6nQ6RO1Q6oQ6RO1Q7QQ6xQ10O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q7HQ7RO7Q7?Q6|O1Q7HO8Q7IQ7JpB212:pB212;pB212<pB012=pB012CS:sp-0Q10Q14Q5tf1O2Q6=pB1000pB112=pB112CS:tf0Q15p+01kQ9JO2p+01kp+01gO3pB212GO4O6S:uQ10Q1^f0Q3@Q1gQ9PO1Q3CQ1QQ9PO1Q1OQ9PO1O2O2O2Q5sQ5sp+020f1O1Q14Q6=Q1^f1Q9lO2O2O2Q14Q15Q9[f1O2Q1^f1Q3CQ9[Q5uQ10Q9aO2O2S:vO2O2O2S:wpB1000pB1123S:xeQ:xeQ:;eO4O4Q1Fp+01kO1f0O6i2V1HpB212VQ19p+01jO1f0O6pB212Vi2W3EQCpB212WQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01kp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ8}Q3UQ10Q3>Q8}O1Q1QQ8}O1S:yQ3VQ10Q3WQ19Q8}O1S:zO1Q3XQ18Q:zO1p+01hO2p+01hO4O4O2Q3CQ:yp+01hO2S:{O2Q3CQ1fQ8}O1S:|Q3fp+01hQ3gQ3XQ1FQ8}O1Q:|O2O1O2O2O2Q:{O2S:}Q3NQ3PQ3QQ3RQ97Q3UQ10Q3>Q97O1Q1QQ97O1S:~Q3VQ10Q3WQ19Q97O1S;0O1Q3XQ18Q;0O1p+01hO2p+01hO4O4O2Q3CQ:~p+01hO2S;1O2Q3CQ1fQ97O1S;2Q3fp+01hQ3gQ3XQ1FQ97O1Q;2O2O1O2O2O2Q;1O2O8Q13f0Q:}O2O2pB0120O2S;3eQ;3ei2X2C4pB012Xf0O1Q15Q1fp+01hO1Q9=O2S;4Q9?Q9@Q9AQ9BQ3BQ3sQ19p+01kO1Q3sQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01np,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ9HQ9MO2S;5Q9NO2S;6Q3CQ1fp+01mO1Q3fp+01kQ3gQ3XQ1Fp+01mO1Q1fp+01mO1O2O1O2O2S;7O2S;8Q9NO2S;9Q3NQ3PQ3QQ3RQ9TQ9VO2Q9NO2Q3CQ1fp+01lO1Q3fp+01kQ3gQ3XQ1Fp+01lO1Q1fp+01lO1O2O1O2O2S;:O2Q9NO2O8Q13f0Q;9O2O2pB0120O2pB0125Q3FQ10Q1fp+01kO1Q1fp+01jO1Q3GQ10Q1fp+01kp+01jf1Q8]O6O4S;;Q1KQ10Q1fp+01jO1Q1fp+01kO1O3S;<Q3BQ10Q1fp+01lO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01op,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ9_Q9bO2Q9cO2Q3CQ1fp+01nO1Q3fp+01lQ3gQ3XQ1Fp+01nO1Q1fp+01nO1O2O1O2O2S;=O2Q9cO2S;>Q3NQ3PQ3QQ3RQ9hQ9iO2Q9cO2S;?Q3Cf1Q3fp+01lQ3gQ3XQ1Fp+01mO1f1O2O1O2O2S;@O2Q9cO2O8Q13f0Q;>O2S;AO2pB0120O2pB0121Q3FQ10Q1Fp+01lO1Q1Fp+01kO1Q3GQ10Q1Fp+01lp+01kf2Q3IO6O4S;BQ1KQ10Q1Fp+01kO1Q1Fp+01lO1O3S;CQ3BQ10Q1Fp+01mO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+020p,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3SQ3RQ3Qp+01oQ:?O2Q3]Q10Q3>p+01oO1Q16Q3>p+01oO1Q1Fp+01oO1Q:?O6S;DO2S;EQ3CQ1Sp+01oO1Q1=Q1?O1O2S;FO2Q3UQ10Q;DQ:?Q3VQ10Q3WQ19p+01oO1O1Q3XQ18Q19p+01oO1O1p+01mO2p+01mO4S;GO4S;HO2Q:CO2Q3CQ1fp+01oO1Q3fp+01mQ3gQ3XQ1Fp+01oO1Q1fp+01oO1O2O1O2O2S;IO2Q:CO2S;JQ3NQ3PQ3QQ3RQ3SQ3RQ3Qp+01nQ:?O2Q3]Q10Q3>p+01nO1Q16Q3>p+01nO1Q1Fp+01oO1Q:?O6S;KO2S;LQ;FO2Q3UQ10Q;KQ:?Q;GO4S;MO2Q:CO2Q3CQ1fp+01oO1Q3fp+01mQ3gQ3Xf1Q1fp+01oO1O2O1O2O2S;NO2Q:CO2O8Q13f0Q;JO2O2pB0120O2pB0121Q5SQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01op,3bndp,2msp,2pmQ;>Q3NQ3PQ;?Q;=O2Q9cO2O8Q;AO2pB0120Q10Q5sQ10Q5sp+021f0O1Q14Q5tQ1^f0Q:@O2O2O2pB0127f0O1Q14Q15Q9[f0O2Q1^f0Q:vO2O2O2pB0127S;OQ5TQ12Q;Op,1Cp+01np,3bndp,2msp,2pmQ;9Q3NQ3PQ3QQ3RQ9TQ9kO2S;PQ9NO2S;QQ;7O2S;RQ9NO2O8Q13Q;OQ;9O2S;SQ67Q;Op,1Cp+01np,3bndp,2msp,2pmQ;8Q;RQ9NQ68Q;Op,1Cp+01np,3bndp,2msp,2pmQ;6Q;QQ;7Q69Q;Op,1Cp+01np,3bndp,2msp,2pmQ;5Q;PQ9NQ6:Q9mQ;Op,1Cp+01np,3bndp,2msp,2pmQ9HQ9TQ9MQ9kQ6;Q9mp,1Cp+01np,3bndp,2msp,2pmQ9FQ9SQ9GQ6:p+01oQ9mp,1Cp+01np,3bndp,2msp,2pmQ9DQ9QQ9EQ9RQ69p+01op,1Cp+01np,3bndp,2msp,2pmp+01mp+01lQ9Cp+01jO:f>O=S;TO:Q6<Q9mQ9EQ9RQ9CQ9Lf>O6S;UO=O:O:O:Q3BQ10p+01kQ10Q10Q1^f0Q3@Q1gp+01oO1Q3CQ:CQ1Op+01oO1O2O2O2Q5sQ5sp+022f1O1Q14Q6=Q1^f1Q:GO2O2O2S;VQ14Q15Q:Ff1O2S;WQ1^f1Q3CQ:Ff2O2O2O2O2pB1000pB1123pB0121Q3BQ10Q16Q10Q10Q1^f0Q3@Q1gp+01oO1Q3CQ:Cf1O2O2O2Q5sQ;VQ14Q;WQ1^f1Q:HO2O2O2pB1000pB1123pB0121Q10Q1^f0Q3@Q1gp+01nO1Q3CQ9cQ16O2O2O2Q6>f1Q:EO2Q6@Q1^f1Q:EO2Q15Q:Ef1O2O2Q6@Q1^f2Q:IO2Q15Q:If2O2Q5sQ5sp+023f3O1Q14Q17Q1^f3Q:KO2O2O2Q14Q15Q:Jf3O2Q1^f3Q:NO2O2O2f0Q1^f3Q3@Q1gp+021O1Q1Qp+021O1O2S;XO2Q6CQ5sp+024f4O1Q14Q6DQ1^f4Q3CQ16Q:OO2O2O2S;YO2Q14Q15Q:Of4O2S;ZQ1^f4Q3CQ:Op+020O2O2O2Q6Cp+024f4O1Q;YfWf4f0O2O3O3pB0128f0O1Q15Q;Xf3O2Q6>f4Q:OO2Q6@Q1^f4Q:OO2Q;ZO2Q6@Q1^f5Q:PO2Q15Q:Pf5O2Q5sQ5sp+026f6O1Q14Q7MQ1^f6Q:TO2O2O2Q14Q15Q:Sf6O2S;[Q1^f6Q:WO2O2O2f0Q1^f6Q:SO2Q6CQ5sp+027f7O1Q14Q:RQ1^f7Q3CQ16Q3XQ1Qp+025O1Q1Fp+025O1O2S;\O2O2O2S;]O2S;^Q14Q15Q;\f7O2Q1^f7Q3CQ;\p+023O2O2O2S;_Q6Fp+027f7O1Q;]Q6GQ1gp+025O1Q1Qp+025O1O2S;`Q5sQ14Q1^Q1gp+025O1Q1Qp+025O1O2Q1KQ10Q:\Q1Qp+025O1O3O2Q14Q15Q1Qp+025O1Q1gp+025O1O2Q1KQ10Q:\Q1gp+025O1O3O2O2S;aQ3@Q1gp+026O1Q1Qp+026O1O2S;bQ10Q6GQ1gp+027O1Q:aO2S;cQ5sQ14Q1^Q1gp+027O1Q:aO2Q1KQ10Q:bQ:aO3O2Q14Q15Q:aQ1gp+027O1O2Q1KQ10Q:bQ1gp+027O1O3O2O2S;dQ3@Q1gp+028O1Q3CQ3CQ3XQ1Qp+028O1Q1Fp+028O1O2p+026O2Q16O2O2S;eQ10Q6KQ6LQ6OQ6PQ:fQ:gf0Q1^Q1gp+02<O1Q1iO2Q15Q1Qp+02<O1Q1gp+02<O1O2S;ff5f3Q1gp+02<O1Q1Fp+02<O1Q1Qp+02<O1f>f6f7f:f=fdO=pB212GpB212HpB212IpB212JpB212KpB212LpB212MO3O3pB012Nf0O1Q;[Q6FQ;^Q;_Q;`Q;aQ;bQ10Q;cQ;dQ;eQ10Q6KQ6LQ6OQ6PQ:oQ:qf0Q;fQ15Q3CQ3CQ3XQ1Qp+02<O1Q1Fp+02<O1O2p+02:O2Q16O2S;gQ1gp+02<O1O2Q1^Q1gp+02<O1Q;gO2f5f3Q1gp+02<O1p+02:f>Q1Fp+02<O1Q1Qp+02<O1f4f6f7f:f=O?pB212GpB212HpB212IpB212JpB212KpB212LpB212MO3pB012Nf0O1n200112400021112N1112NpB2124pB0128f0O1n200112400021112N1112NpB2124pB0122pB0123Q1Op+01mO1p+01KO6Q9nQ7PQ9IQ9Kp+01kQ:sQ:tf0Q15p+01lQ9`O2p+01lp+01hO3pB212GO4O6S;hQ10Q1^f0Q3@Q1gQ;>O1Q3CQ1QQ;>O1Q1OQ;>O1O2O2O2Q5sQ:AQ14Q:BQ1^f1Q3CQ:?Q5uQ10Q;GO2O2O2O2O2S;ipB1000pB1123S;jeQ;jeQ;SeO4O4Q1Fp+01lO1f0O6pB212VQ1fp+01kO1f0O6pB212VQ19p+01jO1f0O6pB212VpB212WQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01kp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ8|Q3UQ10Q3>Q8|O1Q1QQ8|O1S;kQ3VQ10Q3WQ19Q8|O1S;lO1Q3XQ18Q;lO1p+01hO2p+01hO4O4O2Q3CQ;kp+01hO2S;mO2Q3CQ1fQ8|O1S;nQ3fp+01hQ3gQ3XQ1FQ8|O1Q;nO2O1O2O2O2Q;mO2S;oQ3NQ3PQ3QQ3RQ96Q3UQ10Q3>Q96O1Q1QQ96O1S;pQ3VQ10Q3WQ19Q96O1S;qO1Q3XQ18Q;qO1p+01hO2p+01hO4O4O2Q3CQ;pp+01hO2S;rO2Q3CQ1fQ96O1S;sQ3fp+01hQ3gQ3XQ1FQ96O1Q;sO2O1O2O2O2Q;rO2O8Q13f0Q;oO2O2pB0120O2S;teQ;tepB012Xf0O1i2Y1bn200212Y00001021100011000i2Z2b0pB212ZpB212YQ1fp+01dO1f0O6pB212VpB212WQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01ep,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11Q3ZQ1QQ8IO1S;uQ1fQ8IO1O2Q3PQ8IQ;uO2Q8In0100000020100S;vQ3UQ10Q3>Q;vO1Q1QQ;vO1S;wQ3VQ10Q3WQ19Q;vO1S;xO1Q3XQ18Q;xO1p+01bO2p+01bO4O4O2Q3CQ;wp+01bO2O2Q3CQ1fQ;vO1S;yQ3fp+01bQ3gQ3XQ1FQ;vO1Q;yO2O1O2O2O2S;zQ1QQ;zO1O2S;{Q3NQ3PQ3QQ3RQ3JQ11Q3ZQ1QQ8SO1S;|Q1fQ8SO1O2Q3PQ8SQ;|O2Q8Sn0100000020100S;}Q3UQ10Q3>Q;}O1Q1QQ;}O1S;~Q3VQ10Q3WQ19Q;}O1S<0O1Q3XQ18Q<0O1p+01bO2p+01bO4O4O2Q3CQ;~p+01bO2O2Q3CQ1fQ;}O1S<1Q3fp+01bQ3gQ3XQ1FQ;}O1Q<1O2O1O2O2O2S<2Q1QQ<2O1O2O8Q13f0Q;{O2O2pB0120O2S<3eQ<3ei2[2C3pB012[f0O1Q15Q1TQ1Sp+01bO1O2Q8[Q8\Q8^Q8_Q3BQ10Q1fp+01eO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01hp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11Q8aQ3PQ8bQ8`O2Q8bn0100000020000S<4Q3UQ10Q3>Q<4O1Q1QQ<4O1S<5Q3VQ10Q3WQ19Q<4O1S<6O1Q3XQ18Q<6O1p+01eO2p+01eO4O4O2Q3CQ<5p+01eO2S<7O2Q3CQ1fQ<4O1S<8Q3fp+01eQ3gQ3XQ1FQ<4O1Q<8O2O1O2O2O2Q<7O2S<9Q3NQ3PQ3QQ3RQ3JQ11Q8kQ3PQ8lQ8`O2Q8ln0100000020000S<:Q3UQ10Q3>Q<:O1Q1QQ<:O1S<;Q3VQ10Q3WQ19Q<:O1S<<O1Q3XQ18Q<<O1p+01eO2p+01eO4O4O2Q3CQ<;p+01eO2S<=O2Q3CQ1fQ<:O1S<>Q3fp+01eQ3gQ3XQ1FQ<:O1Q<>O2O1O2O2O2Q<=O2O8Q13f0Q<9O2O2pB0120O2pB0121Q8tQ8uQ8vQ3JQ5XQ8wQ8xQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01kp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11f2Q3PQ8zQ8yO2S<?Q8zn0100000020000S<@Q3UQ10Q3>Q<@O1Q1QQ<@O1S<AQ3VQ10Q3WQ19Q<@O1S<BO1Q3XQ18Q<BO1p+01hO2p+01hO4O4O2Q3CQ<Ap+01hO2S<CO2Q3CQ1fQ<@O1S<DQ3fp+01hQ3gQ3XQ1FQ<@O1Q<DO2O1O2O2O2Q<CO2S<EQ3NQ3PQ3QQ3RQ3JQ11f2Q3PQ95Q8yO2S<FQ95n0100000020000S<GQ3UQ10Q3>Q<GO1Q1QQ<GO1S<HQ3VQ10Q3WQ19Q<GO1S<IO1Q3XQ18Q<IO1p+01hO2p+01hO4O4O2Q3CQ<Hp+01hO2S<JO2Q3CQ1fQ<GO1S<KQ3fp+01hQ3gQ3XQ1FQ<GO1Q<KO2O1O2O2O2Q<JO2O8Q13f0Q<EO2O2pB0120O2f1Q9>Q9?Q9@Q9AQ9BQ3BQ3sQ19p+01kO1Q3sQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01np,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3PQ9FQ9CO2Q9MO2Q9NO2Q9OO2Q9NO2S<LQ3NQ3PQ3QQ3RQ3PQ9SQ9CO2S<MQ9VO2Q9NO2Q9WO2Q9NO2O8Q13f0Q<LO2S<NO2pB0120O2pB0125Q9YQ9ZQ3BQ10Q1Fp+01lO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01op,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3PQ9]Q9[O2Q9bO2Q9cO2Q9dO2Q9cO2S<OQ3NQ3PQ3QQ3RQ3PQ9gQ9[O2Q9iO2Q9cO2Q9jO2Q9cO2O8Q13f0Q<OO2O2pB0120O2pB0121Q5SQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01np,3bndp,2msp,2pmQ<LQ3NQ3PQ3QQ3RQ<MQ9kO2Q9NO2Q9OO2Q9NO2O8Q<NO2pB0120Q9oQ5TQ12Q9op,1Cp+01mp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3PQ9sQ9pO2S<PQ9zO2S<QQ9|O2S<RQ9~O2S<SQ9|O2S<TQ3NQ3PQ3QQ3RQ3PQ:4Q9pO2S<UQ:7O2S<VQ9|O2S<WQ9~O2S<XQ9|O2O8Q13Q9oQ<TO2S<YQ67Q9op,1Cp+01mp,3bndp,2msp,2pmQ<SQ<XQ9|Q68Q9op,1Cp+01mp,3bndp,2msp,2pmQ<RQ<WQ9~Q69Q9op,1Cp+01mp,3bndp,2msp,2pmQ<QQ<VQ9|Q6:Q:<Q9op,1Cp+01mp,3bndp,2msp,2pmQ<PQ<UQ9zQ:7Q68Q:<p,1Cp+01mp,3bndp,2msp,2pmQ9sQ:4Q9pQ:=O:Q:>O=O:O:O:Q:uQ10Q1^f0Q3@Q1gQ<LO1Q3CQ1QQ<LO1Q1OQ<LO1O2O2O2Q:wpB1000pB1123S<ZeQ<ZeQ<YeO4O4Q1Fp+01kO1f0O6pB212VQ19p+01jO1f0O6pB212VpB212WQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01kp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ<?Q3UQ10Q3>Q<?O1Q1QQ<?O1S<[Q3VQ10Q3WQ19Q<?O1S<\O1Q3XQ18Q<\O1p+01hO2p+01hO4O4O2Q3CQ<[p+01hO2S<]O2Q3CQ1fQ<?O1S<^Q3fp+01hQ3gQ3XQ1FQ<?O1Q<^O2O1O2O2O2Q<]O2S<_Q3NQ3PQ3QQ3RQ<FQ3UQ10Q3>Q<FO1Q1QQ<FO1S<`Q3VQ10Q3WQ19Q<FO1S<aO1Q3XQ18Q<aO1p+01hO2p+01hO4O4O2Q3CQ<`p+01hO2S<bO2Q3CQ1fQ<FO1S<cQ3fp+01hQ3gQ3XQ1FQ<FO1Q<cO2O1O2O2O2Q<bO2O8Q13f0Q<_O2O2pB0120O2S<deQ<depB012Xf0O1Q;4Q9?Q9@Q9AQ9BQ3BQ3sQ19p+01kO1Q3sQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01np,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ9FQ9MO2S<eQ9NO2S<fQ;7O2S<gQ9NO2S<hQ3NQ3PQ3QQ3RQ9SQ9VO2Q9NO2Q;:O2Q9NO2O8Q13f0Q<hO2O2pB0120O2pB0125Q;;Q;<Q3BQ10Q1fp+01lO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01op,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ9]Q9bO2Q9cO2Q;=O2Q9cO2S<iQ3NQ3PQ3QQ3RQ9gQ9iO2Q9cO2S<jQ;@O2Q9cO2O8Q13f0Q<iO2S<kO2pB0120O2pB0121Q;BQ;CQ3BQ10Q1Fp+01mO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+020p,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ;EQ;HO2Q:CO2Q;IO2Q:CO2S<lQ3NQ3PQ3QQ3RQ;LQ;MO2Q:CO2Q;NO2Q:CO2O8Q13f0Q<lO2O2pB0120O2pB0121Q5SQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01op,3bndp,2msp,2pmQ<iQ3NQ3PQ<jQ;=O2Q9cO2O8Q<kO2pB0120Q;OQ5TQ12Q;Op,1Cp+01np,3bndp,2msp,2pmQ<hQ3NQ3PQ3QQ3RQ9SQ9kO2S<mQ9NO2S<nQ;7O2S<oQ9NO2O8Q13Q;OQ<hO2S<pQ67Q;Op,1Cp+01np,3bndp,2msp,2pmQ<gQ<oQ9NQ68Q;Op,1Cp+01np,3bndp,2msp,2pmQ<fQ<nQ;7Q69Q;Op,1Cp+01np,3bndp,2msp,2pmQ<eQ<mQ9NQ6:Q9mQ;Op,1Cp+01np,3bndp,2msp,2pmQ9FQ9SQ9MQ9kQ;TQ;UO=O:O:O:Q;hQ10Q1^f0Q3@Q1gQ<iO1Q3CQ1QQ<iO1Q1OQ<iO1O2O2O2Q;ipB1000pB1123S<qeQ<qeQ<peO4O4Q1Fp+01lO1f0O6pB212VQ1fp+01kO1f0O6pB212VQ19p+01jO1f0O6pB212VpB212WQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01kp,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ8zQ3UQ10Q3>Q8zO1Q1QQ8zO1S<rQ3VQ10Q3WQ19Q8zO1S<sO1Q3XQ18Q<sO1p+01hO2p+01hO4O4O2Q3CQ<rp+01hO2S<tO2Q3CQ1fQ8zO1S<uQ3fp+01hQ3gQ3XQ1FQ8zO1Q<uO2O1O2O2O2Q<tO2S<vQ3NQ3PQ3QQ3RQ95Q3UQ10Q3>Q95O1Q1QQ95O1S<wQ3VQ10Q3WQ19Q95O1S<xO1Q3XQ18Q<xO1p+01hO2p+01hO4O4O2Q3CQ<wp+01hO2S<yO2Q3CQ1fQ95O1S<zQ3fp+01hQ3gQ3XQ1FQ95O1Q<zO2O1O2O2O2Q<yO2O8Q13f0Q<vO2O2pB0120O2S<{eQ<{epB012Xf0O1n200212Y00001021100011000pB212ZpB212YQ1fp+01dO1f0O6pB212VpB212WQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01ep,3bndp,2msp,2pmQ3NQ3PQ3QQ3RQ3JQ11Q3ZQ1QQ8GO1S<|Q1fQ8GO1O2Q3PQ8GQ<|O2Q8Gn0100000020100S<}Q3UQ10Q3>Q<}O1Q1QQ<}O1S<~Q3VQ10Q3WQ19Q<}O1S=0O1Q3XQ18Q=0O1p+01bO2p+01bO4O4O2Q3CQ<~p+01bO2O2Q3CQ1fQ<}O1S=1Q3fp+01bQ3gQ3XQ1FQ<}O1Q=1O2O1O2O2O2S=2Q1QQ=2O1O2S=3Q3NQ3PQ3QQ3RQ3JQ11Q3ZQ1QQ8RO1S=4Q1fQ8RO1O2Q3PQ8RQ=4O2Q8Rn0100000020100S=5Q3UQ10Q3>Q=5O1Q1QQ=5O1S=6Q3VQ10Q3WQ19Q=5O1S=7O1Q3XQ18Q=7O1p+01bO2p+01bO4O4O2Q3CQ=6p+01bO2O2Q3CQ1fQ=5O1S=8Q3fp+01bQ3gQ3XQ1FQ=5O1Q=8O2O1O2O2O2S=9Q1QQ=9O1O2O8Q13f0Q=3O2O2pB0120O2S=:eQ=:epB012[f0O1n200212Y00001021100011000pB212ZpB212Yi2\2BLpB212\pB212\i2]2C2pB012]f0O1Q1^p+01ZQ85O2Q3Dp+01_p,1Cp+01^p,3bndp,2msp,2pmp+01]p+01\p+01ZO9Q1KQ11Q3Ep+01]O1Q3Ep+01\O1O3Q3FQ10Q1Qp+01^O1Q1Qp+01]O1Q3GQ10Q1Qp+01^p+01]f0Q4XO6O4Q1KQ10Q1Qp+01]O1Q1Qp+01^O1O3Q3BQ10Q1Qp+01_O1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01bp,3bndp,2msp,2pmQ3NQ3PQ3QQ3Rp+01aQ3UQ10Q3>p+01aO1Q1Qp+01aO1Q3VQ10Q3WQ19p+01aO1O1Q3XQ18Q19p+01aO1O1p+01_O2p+01_O4O4O2Q3CQ1Qp+01aO1p+01_O2S=;O2Q3CQ1fp+01aO1Q3fp+01_Q3gQ3XQ1Fp+01aO1Q1fp+01aO1O2O1S=<O2O2O2Q=;O2S==Q3NQ3PQ3QQ3Rp+01`Q3UQ10Q3>p+01`O1f1Q3VQ10Q3WQ19p+01`O1O1Q3XQ18Q19p+01`O1O1p+01_O2p+01_O4O4O2Q3Cf1p+01_O2S=>O2Q3CQ1fp+01`O1Q3fp+01_Q3gQ3XQ1Fp+01`O1Q1fp+01`O1O2O1O2O2O2Q=>O2O8Q13f0Q==O2O2pB0120O2pB0121Q3FQ3sQ19p+01_O1Q19p+01^O1Q3GQ3sQ19p+01_p+01^f1Q3tO6O4Q1KQ3sQ19p+01^O1Q19p+01_O1O3Q3BQ3sQ19p+01`O1Q3sQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01cp,3bndp,2msp,2pmQ3NQ3PQ3QQ3Rp+01bQ3UQ10Q3>p+01bO1Q1Qp+01bO1Q3VQ10Q3WQ19p+01bO1O1S=?Q3XQ18Q19p+01bO1O1p+01`O2S=@p+01`O4S=AO4S=BO2S=CQ3CQ1Qp+01bO1p+01`O2S=DO2S=EQ3CQ1fp+01bO1Q3fp+01`Q3gQ3XQ1Fp+01bO1Q1fp+01bO1O2O1O2O2S=FO2S=GQ=DO2S=HQ3NQ3PQ3QQ3Rp+01aQ3UQ10Q3>p+01aO1Q1Qp+01bO1Q3VQ10Q3Wf1O1Q3XQ18f1O1p+01`O2p+01`O4O4O2Q=DO2Q3CQ1fp+01aO1Q3fp+01`Q=<O2O2O2Q=DO2O8Q13f0Q=HO2O2pB0120O2pB0125Q3FQ10Q1fp+01`O1Q1fp+01_O1Q3GQ10Q1fp+01`p+01_f2Q8]O6O4Q1KQ10Q1fp+01_O1Q1fp+01`O1O3Q3BQ10Q1fp+01aO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01dp,3bndp,2msp,2pmQ3NQ3PQ3QQ3Rp+01cQ3UQ10Q3>p+01cO1Q1Qp+01cO1Q3VQ10Q3WQ19p+01cO1O1Q3XQ18Q19p+01cO1O1S=Ip+01aO2p+01aO4S=JO4O2Q3CQ1Qp+01cO1p+01aO2S=KO2Q3CQ1fp+01cO1Q3fp+01aQ3gQ3XQ1Fp+01cO1Q1fp+01cO1O2O1O2O2S=LO2Q=KO2S=MQ3NQ3PQ3QQ3Rp+01bQ3UQ10Q3>p+01bO1Q1Qp+01cO1Q=JO4O2Q=KO2S=NQ3Cf1Q3fp+01aQ3gQ3XQ1Fp+01bO1f1O2O1O2O2O2Q=KO2O8Q13f0Q=MO2S=OO2pB0120O2pB0121Q3FQ10Q1Fp+01aO1Q1Fp+01`O1Q3GQ10Q1Fp+01ap+01`f3Q3IO6O4Q1KQ10Q1Fp+01`O1Q1Fp+01aO1O3Q3BQ10Q1Fp+01bO1Q10Q1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01ep,3bndp,2msp,2pmQ3NQ3PQ3QQ3Rp+01dQ3UQ10Q3>p+01dO1Q1Qp+01dO1Q3VQ10Q3WQ19p+01dO1O1Q3XQ18Q19p+01dO1O1p+01bO2p+01bO4S=PO4O2Q3CQ1Qp+01dO1p+01bO2S=QO2Q3CQ1fp+01dO1Q3fp+01bQ3gQ3XQ1Fp+01dO1Q1fp+01dO1O2O1O2O2O2Q=QO2S=RQ3NQ3PQ3QQ3Rp+01cQ3UQ10Q3>p+01cO1Q1Qp+01dO1Q=PO4O2Q=QO2Q3CQ1fp+01dO1Q3fp+01bQ3gQ3Xf1Q1fp+01dO1O2O1O2O2O2Q=QO2O8Q13f0Q=RO2O2pB0120O2pB0121Q5SQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01dp,3bndp,2msp,2pmQ=MQ3NQ3PQ=NQ=LO2Q=KO2O8Q=OO2pB0120Q10Q5sp+01ef0O1Q14Q15Q1Qp+01cO1f0O2Q1^f0Q3CQ1Qp+01cO1Q5uQ10Q=JO2O2O2O2O2pB0127S=SQ5TQ12Q=Sp,1Cp+01cp,3bndp,2msp,2pmQ=HQ3NQ3PQ3QQ3Rp+01aQ3UQ10Q3>p+01aO1Q1Qp+01bO1Q=AO4S=TO2S=UQ=DO2S=VQ=FO2S=WQ=DO2O8Q13Q=SQ=HO2S=XQ67Q=Sp,1Cp+01cp,3bndp,2msp,2pmQ=GQ=WQ=DQ68Q=Sp,1Cp+01cp,3bndp,2msp,2pmQ=EQ=VQ=FQ69Q=Sp,1Cp+01cp,3bndp,2msp,2pmQ=CQ=UQ=DQ6:p+01dQ=Sp,1Cp+01cp,3bndp,2msp,2pmp+01bp+01aQ=BQ=Tp+01_Q6<p+01dQ3>p+01bO1Q3>p+01aO1Q1Qp+01bO1Q=AfHO6O=O:O:O:Q3BQ10p+01`Q10Q10Q1^f0Q3@Q1gp+01dO1Q3CQ=QQ1Op+01dO1O2O2O2Q5sp+01gf1O1Q14Q15Q1Qp+01eO1f1O2S=YQ1^f1Q3CQ1Qp+01eO1f2O2O2O2O2pB1000pB1123pB0121Q3BQ10Q16Q10Q10Q1^f0Q3@Q1gp+01dO1Q3CQ=Qf1O2O2O2Q5sp+01gf1O1Q14Q=YQ1^f1Q3CQ1Qp+01eO1p+01cO2O2O2O2pB1000pB1123pB0121Q10Q1^f0Q3@Q1gp+01cO1Q3CQ=KQ16O2O2O2Q6>f1Q3@Q1gp+01dO1Q1Qp+01dO1O2S=ZO2Q6@Q1^f1Q=ZO2Q15Q=Zf1O2O2Q6@Q1^f2Q3@Q1gp+01eO1Q1Qp+01eO1O2S=[O2Q15Q=[f2O2Q5sp+01hf3O1Q14Q15Q1Qp+01fO1f3O2Q1^f3Q3CQ1Qp+01fO1p+01dO2O2O2O2f0Q1^f3Q3@Q1gp+01fO1Q1Qp+01fO1O2S=\O2Q6Cp+01if4O1Q14Q15Q1Qp+01gO1f4O2Q1^f4Q3CQ1Qp+01gO1p+01eO2O2O2S=]fLf4f0O2O3pB0128f0O1Q15Q=\f3O2Q6Fp+01if4O1Q=]Q6GQ1gp+01gO1Q1Qp+01gO1O2Q5sQ14Q1^Q1gp+01gO1Q1Qp+01gO1O2Q1KQ10Q3@Q1gp+01gO1Q1Qp+01gO1O2S=^Q1Qp+01gO1O3O2Q14Q15Q1Qp+01gO1Q1gp+01gO1O2Q1KQ10Q=^Q1gp+01gO1O3O2O2Q3@Q1gp+01hO1Q1Qp+01hO1O2Q10Q6GQ1gp+01iO1Q3CQ3CQ1Qp+01iO1p+01gO2Q16O2S=_O2Q5sQ14Q1^Q1gp+01iO1Q=_O2Q1KQ10Q3@Q1gp+01iO1Q=_O2S=`Q=_O3O2Q14Q15Q=_Q1gp+01iO1O2Q1KQ10Q=`Q1gp+01iO1O3O2O2Q3@Q1gp+01jO1Q3CQ3CQ1Qp+01jO1p+01hO2Q16O2O2Q10Q6KQ6LQ6OQ6Pp-0p-0Q10Q10Q10Q10Q10Q10Q6QQ6RQ6SQ6TQ10Q6\Q6TQ10Q6]Q10Q6^Q6aO3S=aQ:iO3S=bO3Q6dO2S=cQ6QQ6RQ=cQ6QQ6RQ6SQ6TQ10Q6\Q6TQ10Q6_Q=bO3O3Q6dO2S=dQ6QQ6RQ=dQ6QQ6RQ6SQ6TQ10Q=aQ6iO3S=eQ6dO2Q6QQ6RQ:kQ6QQ6RQ:kQ6QQ6RQ6SQ6TQ10Q6_Q=eO3Q6dO2Q6nQ6RO1O3O3O3O3O3O3O3O3Q6oQ6RO1Q6wQ6xQ10O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q6~Q6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q72Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7CQ77Q78Q10Q78Q10Q7FQ7>O3S=fQ7;O3O4Q7<O7O7Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q7=Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7CQ77Q76O4Q7<O7O7O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q6~Q6zQ10O1Q6{Q6|Q6|Q6}Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q76Q7@Q7FO4Q7<O7Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7AQ77Q7FO4Q7<O7O7Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7FQ7EQ76O4Q7<O7Q:dO7O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7AQ7EQ79O4Q7<O7Q7?Q6|O1Q6yQ6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q79Q7@Q7CO4Q7<O7Q7?Q6|O1Q70Q6zQ10O1Q6{Q6|Q6|Q6}Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q7FQ7EQ79O4Q7<O7Q73Q6zQ10O1Q6{Q6|Q6|Q6}Q74Q10Q79Q7@Q=fO4Q7<O7O7O8O8O8O8Q7IQ7JpB212:pB212;pB212<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012Dp-0p-0Q10Q10Q10Q10Q10Q10Q5sQ14f6Q1KQ10f4Q3CQ3Cf0f2O2Q16O2O3O2Q14f7Q1KQ10f4f3O3O2O2Q5sQ14Q1^f4f1O2Q1KQ10f6f1O3O2Q14Q15f1f4O2Q1KQ10f6f4O3O2O2Q15f7f3O2Q1^f4f7O2Q14Q15f4f5O2Q1^f5Q3Cf4f6O2O2O2pB1000pB1000pB1000pB1000pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112Df0Q15Q3CQ3CQ1Qp+01nO1p+01lO2Q16O2S=gQ1gp+01nO1O2Q1^Q1gp+01nO1Q=gO2f5f3Q1gp+01nO1p+01lf;Q1Qp+01nO1f4f6f7f:O<pB212GpB212HpB212IpB212JpB212KpB212LpB212MO3pB0128f0O1n200112400021012N1112NpB2124pB0122pB0123Q1Op+01bO1p+01@O6Q5uQ10Q=AO2Q7PQ=?Q=@p+01`Q:sQ:tf0Q15p+01aQ=IO2p+01ap+01]O3pB212GO4O6Q10Q1^f0Q3@Q1gQ=MO1Q3CQ1QQ=MO1Q1OQ=MO1O2O2O2Q5sp+01ff1O1Q14Q15Q1Qp+01dO1f1O2Q1^f1Q3CQ1Qp+01dO1Q5uQ10Q=PO2O2O2O2O2pB1000pB1123S=heQ=heQ=XeO4O4Q1Fp+01aO1f0O6pB212VQ1fp+01`O1f0O6pB212VQ19p+01_O1f0O6pB212VQ1Qp+01^O1f0O6pB212VpB212WQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01_p,3bndp,2msp,2pmQ3NQ3PQ3QQ3Rp+01^Q3UQ10Q3>p+01^O1Q1Qp+01^O1Q3VQ10Q3WQ19p+01^O1O1Q3XQ18Q19p+01^O1O1p+01\O2p+01\O4O4O2Q3CQ1Qp+01^O1p+01\O2O2Q3CQ1fp+01^O1Q3fp+01\Q3gQ3XQ1Fp+01^O1Q1fp+01^O1O2O1O2O2O2S=iQ1QQ=iO1O2S=jQ3NQ3PQ3QQ3Rp+01]Q3UQ10Q3>p+01]O1Q1Qp+01]O1Q3VQ10Q3WQ19p+01]O1O1Q3XQ18Q19p+01]O1O1p+01\O2p+01\O4O4O2Q3CQ1Qp+01]O1p+01\O2O2Q3CQ1fp+01]O1Q3fp+01\Q3gQ3XQ1Fp+01]O1Q1fp+01]O1O2O1O2O2O2S=kQ1QQ=kO1O2O8Q13f0Q=jO2O2pB0120O2S=leQ=lepB012]f0O1n200212Y00001021100011000pB212ZpB212YQ1Vp+01YO1fbO6pB012Of0O1n200212Y00001021100011000pB212ZpB212YQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Wp,3bndp,2msp,2pmQ3JQ11Q3Kg022BS=mO1Q5Gp+01Vn0100000020100S=nQ3JQ11Q3KQ=mO1Q5Qp+01Un0100000020100O8Q13f0Q=nO2O2pB0120O2epB0126f0O1i2^1ri2_1ei2`1nn10212Y12^01021112_1112`pB212YpB212^Q1Sp+01PO1f0O6pB212VQ1Qp+01OO1f0O6pB212VQ1Vp+01NO1f0O6pB212VQ19p+01MO1f0O6pB212VQ1Fp+01LO1f0O6pB212VpB212WQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Mp,3bndp,2msp,2pmQ3JQ11Q3KQ3Lp+01JQ16O2O1S=oQ3NQ3JQ11Q3OQ1Fp+01LO1p+01JO2Q3PQ3QQ3RQ3Sp+01LQ1TO2S=pQ3UQ10Q3>Q=pO1Q16Q3VQ10Q3WQ19Q=pO1S=qO1Q3XQ18Q=qO1Q1FQ=pO1S=rO2Q=rO4O4O2S=sQ1FQ=sO1O2S=tQ1QQ=tO1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01LO1Q1Qp+01LO1O2p+01JO2Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1SQ3RQ3Qp+01LQ3XQ1Qp+01LO1Q1Fp+01LO1O2O2S=uQ3]Q10Q3>Q=uO1S=vQ16Q=vQ1FQ=uO1Q1QQ=uO1O6O2S=wO1S=xQ1TO2Q3SQ=wQ3CQ=xQ1=Q1?O1O2O2Q=wn0100000020101S=yO1S=zQ1fQ=yO1O2Q3PQ=yQ=zO2Q=yn0100000020101p+01Ln0100000020100S={Q3UQ10Q3>Q={O1Q1QQ={O1Q3VQ10Q3WQ19Q={O1S=|O1Q3XQ18Q=|O1p+01JO2p+01JO4O4O2S=}Q3CQ1QQ=}O1p+01JO2O2S=~Q3CQ1fQ=~O1S>0Q3fp+01JQ3gQ3XQ1FQ=~O1Q>0O2O1O2O2O2n0100000020101S>1Q1QQ>1O1O2p+01Ln0100000020100S>2Q3JQ11Q=oQ3NQ3JQ11Q3OQ1Fp+01KO1p+01JO2Q3PQ3QQ3RQ3Sp+01KQ1TO2S>3Q3UQ10Q3>Q>3O1Q16Q3VQ10Q3WQ19Q>3O1S>4O1Q3XQ18Q>4O1Q1FQ>3O1S>5O2Q>5O4O4O2S>6Q1FQ>6O1O2S>7Q1QQ>7O1O2Q3PQ3QQ3RQ3JQ11Q3OQ3XQ1Vp+01KO1Q1Qp+01KO1O2p+01JO2Q3JQ11Q3ZQ1QQ3JQ11Q3ZQ1SQ3RQ3Qp+01KQ3XQ1Qp+01KO1Q1Fp+01KO1O2O2S>8Q3]Q10Q3>Q>8O1S>9Q16Q>9Q1FQ>8O1Q1QQ>8O1O6O2S>:O1S>;Q1TO2Q3SQ>:Q3CQ>;Q1=Q1?O1O2O2Q>:n0100000020101S><O1S>=Q1fQ><O1O2Q3PQ><Q>=O2Q><n0100000020101p+01Kn0100000020100S>>Q3UQ10Q3>Q>>O1Q1QQ>>O1Q3VQ10Q3WQ19Q>>O1S>?O1Q3XQ18Q>?O1p+01JO2p+01JO4O4O2S>@Q3CQ1QQ>@O1p+01JO2O2S>AQ3CQ1fQ>AO1S>BQ3fp+01JQ3gQ3XQ1FQ>AO1Q>BO2O1O2O2O2n0100000020101S>CQ1QQ>CO1O2p+01Kn0100000020100O8Q13f0Q>2O2O2pB0120O2S>DeQ>DeQ1mQ10p-0pB1000Q10p-0pB1000Q14Q12f0p,1Cp+01Mp,3bndp,2msp,2pmQ1np+01Lp+01JO2S>EQ1np+01Kp+01JO2O8Q13f0Q>EO2O2pB0120O2ei2a3HWipB212ai2b2AWpB212bi2c3HwlpB212ci2d3HhwpB012di2e5HinswpB012ef1f0O2n2001000000121000000pB012Vi2f4HinspB012ff1f0O2n2001000000121000000pB012Vi2g3HaipB012gf1f0O2n2001000000121000000pB012Vi2h3HaopB012hf1f0O2n2011000000121000000pB012Vi2i3HbbpB012if1f0O2n2011000000121000000pB012Vi2j3HbvpB012jf1f0O2n2011000000121000000pB012Vi2k3HpopB012kf1f0O2n2011000000121000000pB012Vi2l3HwrpB012lf1f0O2n2011000000121000000pB012Vi2m4EwszpB012mf1f0O2n2011000000121000000pB012Vi2n4HstrpB012nf1f0O2n2011000000121000000pB012Vi2o3HmtpB012of1f0O2n2011000000121000000pB012Vi2p3HsnpB012pf1f0O2n2011000000121000000pB012Vi2q3HbspB012qf1f0O2n2011000000121000000pB012Vi2r3Hl0pB012rf1f0O2n2011000000121000000pB012Vi2s4EpbspB012sf1f0O2n2011000000121000000pB012Vi2t2SlpB012tf1f0O2n2111000000121000000pB012Vi2u2SwpB012uf1f0O2n2111000000121000000pB012Vi2v1VpB012vf1f0O2n2011000000121000000pB012Vi2w1XpB012wf1f0O2n2011000000121000000pB012Vi2x1DpB012xf1f0O2n2011000000121000000pB212Vi2y2HupB012yi2z2HSpB012zi2{2HWpB012{i2|1RpB012|i2}4usedpB012}i2~2t2pB012~i302t1pB0130i311BpB0131i321WpB0132o").
Qed.

  
  Lemma hw_rel W B t1 t2 :
    REL W C B bnd ms pm t1 t2 -> REL W C B bnd ms pm (hw_st t1) (hw_st t2).
  Proof.
    intros R. unfold hw_st. rel_fields R. destruct (_ <? _); [apply rel_set_high_water|]; exact R.
  Qed.
  Lemma WHI_hw_st t : 0 <= ds_lookahead t -> WHI (hw_st t) = WHI t.
  Proof. intros H. unfold hw_st, WHI. destruct (Z.ltb_spec (ds_high_water t) (ds_strstart t)); dsr; lia. Qed.

  
  Lemma slide3_rel W B t1 t2 have :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> have = 2 * ds_w_size t1 - ds_strstart t1 ->
    let r1 := st_slide3 t1 have in let r2 := st_slide3 t2 have in
    snd r1 = snd r2 /\ exists W', REL W' C B bnd ms pm (fst r1) (fst r2) /\ HWc W' (fst r1).
  Proof.
    intros R HW HS Hhave.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    pose proof (df_wl _ D) as Hwl. pose proof (r_win _ _ _ _ _ _ _ _ R) as AW.
    assert (HWi : forall i, i < Z.max (ds_high_water t1) (ds_strstart t1) -> W i).
    { intros i Hi. apply HW. unfold WHI. rewrite Hl0, Z.add_0_r. exact Hi. }
    cbv zeta. unfold st_slide3. dsr. rel_fields R.
    destruct (Z.ltb_spec have (cs_avail_in (ds_strm t1))) as [C1|C1]; cbn [andb]; [| split; [reflexivity | exists W; split; [exact R | exact HW]]].
    destruct (Z.leb_spec (ds_w_size t1) (ds_block_start t1)) as [C2|C2]; [| cbn [fst snd]; split; [reflexivity | exists W; split; [exact R | exact HW]]].
    assert (BL : aeq (fun j => W j \/ 0 <= j < 0 + (ds_strstart t1 - ds_w_size t1))
                     (arr_blit (ds_window t1) 0 (ds_window t1) (ds_w_size t1) (ds_strstart t1 - ds_w_size t1))
                     (arr_blit (ds_window t2) 0 (ds_window t2) (ds_w_size t1) (ds_strstart t1 - ds_w_size t1))).
    { apply aeq_blit_self; [exact AW | clear - C2 Hbs; lia | clear - Sw; lia | rewrite Hwl; clear - Hstr; lia | intros k Hk; apply HWi; clear - Hk; lia]. }
    destruct (Z.ltb_spec (ds_matches t1) 2) as [C3|C3]; dsr; rel_fields R;
      destruct (Z.ltb_spec (ds_strstart t1 - ds_w_size t1) (ds_insert t1)) as [C4|C4]; dsr; rel_fields R; cbn [fst snd].
    all: split; [reflexivity|]; eexists; split;
      [ try apply rel_set_insert; try apply rel_set_matches; eapply rel_set_window; [apply rel_set_strstart, rel_set_block_start; exact R | exact BL]
      | unfold HWc, WHI; dsr; rewrite Hl0;
        intros i Hi; destruct (Z_lt_le_dec i (Z.max (ds_high_water t1) (ds_strstart t1))) as [L|L];
        [ left; apply HWi; exact L | right; clear - L Hi Hhw; lia ] ].
  Qed.

  
  Lemma read_buf_snd s dst n : 0 < n <= cs_avail_in (ds_strm s) -> snd (read_buf s dst n) = n.
  Proof.
    intros Hn. unfold read_buf. cbv zeta. rewrite (rb_len_eq n (cs_avail_in (ds_strm s)) Hn).
    destruct (Z.eqb_spec n 0); [lia|]. destruct dst; dsr; destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)| |destruct (ds_wrap s =? 2)]; reflexivity.
  Qed.

  Lemma fillw_rel W B t1 t2 n :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 -> 0 <= n <= cs_avail_in (ds_strm t1) ->
    exists W', REL W' C B bnd ms pm (st_fillw t1 n) (st_fillw t2 n) /\ HWc W' (st_fillw t1 n).
  Proof.
    intros R HW HS Hn.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    unfold st_fillw. destruct (Z.eqb_spec n 0) as [N0|N0]; cbn [negb].
    { exists W. split; [exact R | exact HW]. }
    rewrite (rel_strstart _ _ _ _ _ _ _ _ R).
    pose proof (read_buf_window_rel0 _ _ _ _ _ _ _ _ (ds_strstart t1) n R ltac:(clear - Hai; lia) ltac:(clear - Hn; lia)) as RB. cbv zeta in RB.
    destruct RB as (Ek & Est & R').
    pose proof (read_buf_snd t1 (RB_window (ds_strstart t1)) n ltac:(clear - Hn N0; lia)) as Hk.
    pose proof (lz5_eq _ _ (read_buf_lz5 t1 (RB_window (ds_strstart t1)) n)) as (Estr & Elook & Ehw & _ & _).
    destruct (read_buf t1 _ n) as [u1 k1]. destruct (read_buf t2 _ n) as [u2 k2]. cbn [fst snd] in *. subst k2 k1.
    exists (fun i => W i \/ ds_strstart t1 <= i < ds_strstart t1 + n). split.
    - dsr. rel_fields R'. apply rel_set_insert, rel_set_strstart. exact R'.
    - unfold HWc, WHI in *. dsr. rewrite Estr, Elook, Ehw, Hl0 in *.
      intros i Hi. destruct (Z_lt_le_dec i (Z.max (ds_high_water t1) (ds_strstart t1 + 0))) as [L|L]; [left; apply HW; exact L | right; clear - L Hi Hhw; lia].
  Qed.

  
  Definition wv (s : deflate_state) := (ds_high_water s, ds_strstart s, ds_lookahead s).
  Lemma wv_fp_tail s len : wv (fp_tail s len) = wv s.
  Proof. unfold fp_tail. destruct (_ =? 0); reflexivity. Qed.
  Lemma wv_tr_flush_bits s : wv (tr_flush_bits s) = wv s.
  Proof. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; reflexivity. Qed.
  Lemma wv_flush_pending s : wv (flush_pending s) = wv s.
  Proof. rewrite flush_pending_eq. cbv zeta. destruct (_ =? 0); rewrite ?wv_fp_tail; apply wv_tr_flush_bits. Qed.
  Lemma wv_bi_flush s : wv (bi_flush s) = wv s.
  Proof. exact (k_bi_flush wv true true ltac:(constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end) eq_refl s). Qed.
  Lemma WHI_wv a b : wv b = wv a -> WHI b = WHI a.
  Proof. intros E. unfold wv in E. injection E as E1 E2 E3. unfold WHI. rewrite E1, E2, E3. reflexivity. Qed.

  
  Lemma tsb_some_facts t off len lastv : 0 <= ds_bi_valid t <= 16 -> 0 <= ds_bi_buf t < 2 ^ 16 ->
    let a := tr_stored_block t (Some off) len lastv in
    ds_pending a = tsb_hP t + 1 + 1 + 1 + 1 + len /\ ds_pending_out a = ds_pending_out t /\ ds_strm a = ds_strm t
    /\ arr_len (ds_pending_buf a) = arr_len (ds_pending_buf t) /\ ds_bi_valid a = 0
    /\ SF a = SF t /\ wv a = wv t.
  Proof.
    intros Hbv Hbb. cbv zeta. rewrite (tr_stored_block_eq t (Some off) len lastv Hbv Hbb). unfold tsb_tail. cbv zeta.
    rewrite upd4_pending, upd4_pending_buf, upd4_bi_valid. split; [reflexivity|].
    split; [unfold upd4; reflexivity|]. split; [unfold upd4; reflexivity|].
    split; [| split; [reflexivity | split; [apply SF_upd4 | unfold upd4; reflexivity]]].
    destruct (negb (len =? 0)); rewrite ?arr_len_blit; unfold tsb_lenA; rewrite !arr_len_set; apply tsb_hA_len.
  Qed.

  Lemma SF_tr_flush_bits s : SF (tr_flush_bits s) = SF s.
  Proof. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; reflexivity. Qed.
  Lemma SF_flush_pending s : SF (flush_pending s) = SF s.
  Proof. rewrite flush_pending_eq. cbv zeta. destruct (_ =? 0); rewrite ?SF_fp_tail; apply SF_tr_flush_bits. Qed.

  Lemma final_rel W B t1 t2 :
    REL W C B bnd ms pm t1 t2 -> HWc W t1 -> SI c0 s01 t1 ->
    let r1 := st_final t1 flush in let r2 := st_final t2 flush in
    snd r1 = snd r2
    /\ (exists B', REL W C B' bnd ms pm (fst r1) (fst r2) /\ PBC B' (fst r1))
    /\ WHI (fst r1) = WHI t1 /\ SF (fst r1) = SF t1.
  Proof.
    intros R HW HS.
    si_facts HS D X V Sw Sl Epbs Hl0 Hbs Hsn Hmt Hstr Ewsz Hwr Hpo Hbv Hbb Hao Hai Hins Hinsw Hhw.
    pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp). pose proof (df_bl _ D) as Hbl. pose proof (df_wl _ D) as Hwl.
    cbv zeta. unfold st_final. cbv zeta.
    rewrite (rel_t_have _ _ _ _ _ _ _ _ R), (rel_t_mb _ _ _ _ _ _ _ _ R). rel_fields R.
    assert (PBC0 : PBC B t1) by (left; split; [exact Hpo | intros i Hi; exfalso; clear - Hi Hp; lia]).
    match goal with |- context [if ?c then _ else (t1, need_more)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exists B; split; [exact R | exact PBC0]|]. split; reflexivity. }
    pose proof (t_have_eq t1 ltac:(clear - Hbv; lia) ltac:(rewrite Epbs; clear - Sl; lia)) as (Eh & Rh & Rhdr).
    assert (Hleft : wrap32 (ds_strstart t1 - ds_block_start t1) = ds_strstart t1 - ds_block_start t1) by (apply wrap32_id; clear - Hbs Hstr Sw; lia).
    rewrite Hleft in *.
    assert (Hhv : t_have t1 <= ds_pending_buf_size t1 - (ds_bi_valid t1 + 42) / 2 ^ 3).
    { rewrite Eh. destruct (Z.ltb_spec (ds_pending_buf_size t1 - (ds_bi_valid t1 + 42) / 2 ^ 3) 65536) as [l|l]; clear - l Rhdr Epbs Sl; lia. }
    set (len := MIN (ds_strstart t1 - ds_block_start t1) (t_have t1)) in *.
    assert (Hlen : 0 <= len <= t_have t1 /\ len <= ds_strstart t1 - ds_block_start t1).
    { subst len. unfold MIN. destruct (Z.ltb_spec (t_have t1) (ds_strstart t1 - ds_block_start t1)) as [l|l]; clear - l Rh Hbs; lia. }
    clearbody len.
    set (last := if (flush =? Z_FINISH) && (cs_avail_in (ds_strm t1) =? 0) && (len =? ds_strstart t1 - ds_block_start t1) then 1 else 0). clearbody last.
    cbn [fst snd]. split; [reflexivity|].
    pose proof (tsb_hP_range t1) as HP. rewrite Hp in HP.
    pose proof (sb_hdr_eq' t1 ltac:(clear - Hbv; lia)) as EP. rewrite Hp in EP. pose proof (proj1 (sb_hdr_eq t1 ltac:(clear - Hbv; lia))) as Ehdr.
    
    pose proof (tr_stored_block_rel0 W C bnd ms pm B t1 t2 (Some (ds_block_start t1)) len last R (proj1 (proj1 Hlen)) ltac:(intros HH; discriminate HH)
                  ltac:(intros off Eo _; injection Eo as <-; split; [clear - Hbs; lia|]; split; [rewrite Hwl; clear - Hlen Hstr; lia|];
                        intros i Hi; apply HW; unfold WHI; clear - Hi Hlen Hl0; lia)) as R1.
    rewrite Hp in R1.
    pose proof (tsb_some_facts t1 (ds_block_start t1) len last ltac:(clear - Hbv; lia) Hbb) as Fa. cbv zeta in Fa.
    destruct Fa as (Fp & Fpo & Fst & Fbl & Fbv & FSF & Flzv).
    set (a1 := tr_stored_block t1 _ len last) in *. set (a2 := tr_stored_block t2 _ len last) in *. clearbody a1 a2.
    
    rewrite (rel_block_start _ _ _ _ _ _ _ _ R1).
    pose proof (rel_set_block_start _ _ _ _ _ _ _ _ (ds_block_start a1 + len) R1) as R2.
    assert (Fb : ds_pending (set_block_start a1 (ds_block_start a1 + len)) = ds_pending a1
                 /\ ds_pending_out (set_block_start a1 (ds_block_start a1 + len)) = ds_pending_out a1
                 /\ ds_strm (set_block_start a1 (ds_block_start a1 + len)) = ds_strm a1
                 /\ ds_pending_buf (set_block_start a1 (ds_block_start a1 + len)) = ds_pending_buf a1
                 /\ ds_bi_valid (set_block_start a1 (ds_block_start a1 + len)) = ds_bi_valid a1
                 /\ SF (set_block_start a1 (ds_block_start a1 + len)) = SF a1
                 /\ WHI (set_block_start a1 (ds_block_start a1 + len)) = WHI a1) by (repeat split; reflexivity).
    set (b1 := set_block_start a1 _) in *. set (b2 := set_block_start a2 _) in *. clearbody b1 b2.
    destruct Fb as (Gp & Gpo & Gst & Gpb & Gbv & GSF & GWHI).
    assert (Epf : ds_pending (bi_flush b1) = ds_pending b1) by (rewrite bi_flush_pending, Gbv, Fbv; reflexivity).
    assert (Hpb : 0 <= ds_pending b1 <= ds_lit_bufsize t1 * 4).
    { rewrite Gp, Fp. rewrite Ehdr in EP. clear - HP Hlen Hhv Epbs EP Rhdr. lia. }
    
    pose proof (flush_pending_rel0 _ _ _ _ _ _ _ _ R2 ltac:(rewrite Gst, Fst; exact (proj1 Hao)) ltac:(clear - Hpb; lia) ltac:(rewrite Epf; clear - Hpb Sl; lia)
                  ltac:(rewrite Epf, Gpo, Fpo, Hpo, Gpb, Fbl, Hbl; clear - Hpb; lia)
                  ltac:(right; split; [rewrite Gpo, Fpo; exact Hpo | intros i Hi; unfold Bx; right; rewrite Gp in Hi; exact Hi])) as R3.
    pose proof (flush_pending_shape b1 ltac:(rewrite Gst, Fst; exact (proj1 Hao)) ltac:(clear - Hpb; lia) ltac:(clear - Hpb Sl; lia)) as SH.
    cbv zeta in SH. destruct SH as (po & st & E & Ei & En & Ea & Eo & El & Hlen' & Hpo' & _).
    pose proof (wv_flush_pending b1) as L3. pose proof (SF_flush_pending b1) as S3.
    rewrite E in *. rewrite Epf in *.
    set (s9 := bi_flush b1) in *. clearbody s9.
    split.
    - exists (Bx (Bx B 0 (ds_pending a1)) (ds_pending b1) (ds_pending b1)). split; [exact R3|].
      unfold PBC. dsr. rewrite Eo, Gpo, Fpo, Hpo in *.
      destruct Hpo' as [[A1 A2]|[[A1 [A2 A3]]|[A1 A2]]].
      + left. split; [exact A2 | intros i Hi; exfalso; clear - Hi A1; lia].
      + right. split; [clear - Ea A2; lia|]. intros i Hi. unfold Bx. left. right. rewrite <- Gp. clear - Hi Hlen' A2 A3 Hpb. lia.
      + left. split; [exact A2|]. intros i Hi. unfold Bx. left. right. rewrite <- Gp. clear - Hi Hlen' A1. lia.
    - split; [| rewrite S3, GSF; exact FSF]. rewrite (WHI_wv _ _ L3), GWHI. apply WHI_wv. exact Flzv.
  Qed.

  
  Lemma SF_st_wupd t used : SF (st_wupd t used) = SF t.
  Proof.
    ltac2:(KReplay.run1 (kr_t_DeflateTaintStored ()) [] "p%1p%2p'2g000NS10g0000S11g011<f0g007TS12O2g010>S13Q13g00EQS14g022bS15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q11Q11O2Q11O2S16Q11O2Q11O2S17Q11O2S18Q15Q15Q18Q11O2Q11O2O2Q15Q15Q15Q15Q15Q15Q16g023BS19O2Q19O2Q19O2Q19O2Q19O2Q19O2O2Q15Q15Q15Q15Q15Q15Q15Q19Q19O2Q11O2S1:Q11O2Q11O2Q11O2Q11O2Q11O2O2Q15Q15Q15Q15Q1:Q15Q16Q15Q15Q15Q15g024TS1;g025eS1<Q1;O1O2Q1<Q1;O1O2Q1<Q1;O1O2Q1<Q1;O1O2O2O2Q11O2Q11O2Q11O2O2Q15Q17Q19O2O2S1=g026GS1>Q13Q10g010^S1?f0O1g011YS1@Q13Q10g013=S1Ag00BPS1Bf3O1f2O2g013ZS1Cg0159S1Dg016ZS1Eg0189S1Ff3g00@hS1Gg00AFg00AkS1HO1O1S1IO2S1Jg019YS1KQ11g00c;S1LQ1JO1Q12g01:oS1MQ11g01<GS1Ng009QS1OQ1JO1S1PO1g01=dS1Qg0082S1RQ1PO1Q1BQ1JO1S1SO2Q1SO4O4O2S1TQ1BQ1TO1O2S1Ug00K4S1VQ1UO1O2Q1CQ1DQ1EQ13Q10Q1AQ1Qg00OSS1Wf3O1Q1Vf3O1O2f2O2S1XQ13Q10g01>AS1YQ1VQ13Q10Q1Yg00N4S1ZQ1EQ1Df3Q1QQ1Vf3O1Q1Bf3O1O2O2S1[g01>^S1\Q11Q1LQ1[O1S1]Q12Q1]Q1BQ1[O1Q1VQ1[O1O6O2S1^O1S1_Q1IO2Q1FQ1^g00hLS1`Q1_Q1GQ1HO1O2O2Q1^n0100000020101S1aO1S1bg00[RS1cQ1aO1O2Q1CQ1aQ1bO2Q1an0100000020101f3n0100000020100S1dQ1KQ11Q1LQ1dO1Q1VQ1dO1Q1MQ11Q1NQ1OQ1dO1S1eO1Q1QQ1RQ1eO1f2O2f2O4O4O2S1fQ1`Q1VQ1fO1f2O2O2S1gQ1`Q1cQ1gO1S1hg01@5S1if2g01AKS1jQ1QQ1BQ1gO1Q1hO2O1O2O2O2n0100000020101S1kQ1VQ1kO1O2f3n0100000020100O1Q1>f3O1O3f0g00odS1lQ1=Q1>f2O1O2Q14Q1=Q1>Q13Q10Q1?g01F6O1Q1@Q13Q10Q1AQ1Bf2O1f1O2S1mQ1CQ1DQ1EQ1Ff2Q1IO2S1nQ1KQ11Q1LQ1nO1Q12Q1MQ11Q1NQ1OQ1nO1S1oO1Q1QQ1RQ1oO1Q1BQ1nO1S1pO2Q1pO4O4O2S1qQ1BQ1qO1O2S1rQ1VQ1rO1O2Q1CQ1DQ1EQ13Q10Q1AQ1QQ1Wf2O1Q1Vf2O1O2f1O2Q13Q10Q1YQ1VQ13Q10Q1YQ1ZQ1EQ1Df2Q1QQ1Vf2O1Q1Bf2O1O2O2S1sQ1\Q11Q1LQ1sO1S1tQ12Q1tQ1BQ1sO1Q1VQ1sO1O6O2S1uO1S1vQ1IO2Q1FQ1uQ1`Q1vQ1GQ1HO1O2O2Q1un0100000020101S1wO1S1xQ1cQ1wO1O2Q1CQ1wQ1xO2Q1wn0100000020101f2n0100000020100S1yQ1KQ11Q1LQ1yO1Q1VQ1yO1Q1MQ11Q1NQ1OQ1yO1S1zO1Q1QQ1RQ1zO1f1O2f1O4O4O2S1{Q1`Q1VQ1{O1f1O2O2S1|Q1`Q1cQ1|O1S1}Q1if1Q1jQ1QQ1BQ1|O1Q1}O2O1O2O2O2n0100000020101S1~Q1VQ1~O1O2S20f2n0100000020100O1Q1>f2O1O3eQ1mQ13Q13Q14Q1=Q1>Q1@Q13Q10f0Q1CQ1DQ1EQ1Ff4Q1IO2S21Q1KQ11Q1LQ21O1Q12Q1MQ11Q1NQ1OQ21O1S22O1Q1QQ1RQ22O1Q1BQ21O1S23O2Q23O4O4O2S24Q1BQ24O1O2S25Q1VQ25O1O2Q1CQ1DQ1EQ13Q10Q1AQ1QQ1Wf4O1Q1Vf4O1O2f3O2Q13Q10Q1YQ1VQ13Q10Q1YQ1ZQ1EQ1Df4Q1QQ1Vf4O1Q1Bf4O1O2O2S26Q1\Q11Q1LQ26O1S27Q12Q27Q1BQ26O1Q1VQ26O1O6O2S28O1S29Q1IO2S2:Q1FQ28Q1`Q29Q1GQ1HO1O2O2Q28n0100000020101S2;O1S2<Q1cQ2;O1O2Q1CQ2;Q2<O2Q2;n0100000020101f4n0100000020100S2=Q1KQ11Q1LQ2=O1Q1VQ2=O1Q1MQ11Q1NQ1OQ2=O1S2>O1Q1QQ1RQ2>O1f3O2f3O4O4O2S2?Q1`Q1VQ2?O1f3O2O2S2@Q1`Q1cQ2@O1S2AQ1if3Q1jQ1QQ1BQ2@O1Q2AO2O1O2O2O2n0100000020101S2BQ1VQ2BO1O2O1Q1>f4O1O3f0Q1lQ1=Q1>f3O1O2Q1XQ13Q13Q14Q1=Q1>Q1@Q1CQ1DQ1EQ13Q10f0Q13Q10Q1YQ1VQ13Q10Q1YQ1ZQ1EQ1Df5Q1QQ1Vf5O1Q1Bf5O1O2O2S2CQ1\Q11Q1LQ2CO1S2DQ12Q2DQ1BQ2CO1Q1VQ2CO1O6O2S2EO1S2FQ1IO2Q1FQ2EQ1`Q2FQ1GQ1HO1O2O2S2GQ2En0100000020101S2HO1S2IQ1cQ2HO1O2Q1CQ2HQ2IO2Q2Hn0100000020101f5n0100000020100S2JQ1KQ11Q1LQ2JO1Q1VQ2JO1Q1MQ11Q1NQ1OQ2JO1S2KO1Q1QQ1RQ2KO1f4O2f4O4O4O2S2LQ1`Q1VQ2LO1f4O2O2S2MQ1`Q1cQ2MO1S2NQ1if4Q1jQ1QQ1BQ2MO1Q2NO2O1O2O2O2S2OQ1VQ2OO1O2O1Q1>f5O1O3f0Q2:Q13Q13Q14Q1=Q1>Q1@Q1CQ1DQ1EQ13Q10Q1YQ1VQ13Q10f0Q1FQ1EQ1Df6Q1QQ1Vf6O1Q1Bf6O1O2O2S2PQ1\Q11Q1LQ2PO1S2QQ12Q2QQ1BQ2PO1Q1VQ2PO1O6O2S2RQ1`Q1ZQ2RO1Q1GQ1HO1O2O2Q2Rn0100000020101S2SO1S2TQ1cQ2SO1O2Q1CQ2SQ2TO2Q2Sn0100000020101S2UQ1KQ11Q1LQ2UO1Q1VQ2UO1Q1MQ11Q1NQ1OQ2UO1S2VO1Q1QQ1RQ2VO1f5O2f5O4O4O2S2WQ1`Q1VQ2WO1f5O2O2S2XQ1`Q1cQ2XO1S2YQ1if5Q1jQ1QQ1BQ2XO1Q2YO2O1O2O2O2S2ZQ1VQ2ZO1O2O1Q1>f6O1O3f0Q1YQ1VQ2GO1Q1cQ2GO1O2Q13Q13Q14Q1=Q1>Q1@Q1CQ1DQ1EQ13Q10f0Q1CQ1FQ1EQ1Df7Q1QQ1Vf7O1Q1Bf7O1O2O2S2[Q1\Q11Q1LQ2[O1S2\Q12Q2\Q1BQ2[O1Q1VQ2[O1O6O2S2]Q1`Q1ZQ2]O1Q1GQ1HO1O2O2S2^Q1VQ2^O1O2Q2^n0100000020101S2_Q1KQ11Q1LQ2_O1Q1VQ2_O1Q1MQ11Q1NQ1OQ2_O1S2`O1Q1QQ1RQ2`O1f6O2f6O4O4O2S2aQ1`Q1VQ2aO1f6O2O2S2bQ1`Q1cQ2bO1S2cQ1if6Q1jQ1QQ1BQ2bO1Q2cO2O1O2O2O2S2dQ1VQ2dO1O2O1Q1>f7O1O3f0Q1lQ1=Q1>f6O1O2S2eQ2ei201bn0112001020101pB2120Q1YQ1VQ2EO1Q1cQ2EO1O2Q13Q13Q14Q1=Q1>Q1@Q1CQ1DQ1EQ13Q10f0Q1CQ2]Q1VQ2]O1O2Q2]n0100000020101S2fQ1KQ11Q1LQ2fO1Q1VQ2fO1Q1MQ11Q1NQ1OQ2fO1S2gO1Q1QQ1RQ2gO1f6O2f6O4O4O2S2hQ1`Q1VQ2hO1f6O2O2S2iQ1`Q1cQ2iO1S2jQ1if6Q1jQ1QQ1BQ2iO1Q2jO2O1O2O2O2S2kQ1VQ2kO1O2O1Q1>f7O1O3f0Q2eQ2en0112001020101pB2120n0112001020101pB2120Q1lQ1=Q1>f4O1O2n0112001020101pB2120n0112001020101pB2120Q14Q1=Q1>Q13Q10Q1?g022BO1Q20f2n0100000020100O1Q1>f2O1O3en0112001020101pB2120Q14Q1=Q1>g00^lf1f0O2O1Q1>f1O1O3ei214usedpB0121i221tpB0122o").
Qed.
  Lemma SF_hw_st t : SF (hw_st t) = SF t.
  Proof. unfold hw_st. destruct (_ <? _); reflexivity. Qed.
  Lemma SF_st_slide3 t have : SF (fst (st_slide3 t have)) = SF t.
  Proof. ltac2:(KReplay.run1 (kr_t_DeflateTaintStored ()) [] "p%1p'2g000NS10g0000S11g027mg01>AS12f0g00Z2g009Qf1O1O1O2g013=g00BPS13f1O1g00IQS14f1O1O2O2g010>S15Q15g00EQS16g022bS17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q11Q11O2Q11O2S18Q11O2Q11O2S19Q11O2S1:Q17Q17Q1:Q11O2Q11O2O2Q17Q17Q17Q17Q17Q17Q18g023BS1;O2Q1;O2Q1;O2Q1;O2Q1;O2Q1;O2O2Q17Q17Q17Q17Q17Q17Q17Q1;Q1;O2Q11O2S1<Q11O2Q11O2Q11O2Q11O2Q11O2O2Q17Q17Q17Q17Q1<Q17Q18Q17Q17Q17Q17g024TS1=g025eS1>Q1=O1O2Q1>Q1=O1O2Q1>Q1=O1O2Q1>Q1=O1O2O2O2Q11O2Q11O2Q11O2O2Q17Q19Q1;O2O2S1?g026GS1@g028KS1AQ10Q11Q15Q17Q10Q11O2f0g028hS1BQ10Q11Q15Q10Q12g00K4S1CQ15Q10Q12g00N4S1Dg016ZS1Eg0159S1Fg011YS1Gf3g01=dS1HQ14f3O1Q13f3O1O2O2S1IQ1HQ1CQ1IO1Q13Q1IO1O2O2S1Jg01>^S1KQ11g00c;S1LQ1JO1S1Mg007TS1NQ1MQ13Q1JO1Q1CQ1JO1O6O2S1OO1S1Pg00@hS1Qg00AFg00AkS1RO1O1S1SO2g0189S1TQ1Og00hLS1UQ1PQ1QQ1RO1O2O2S1VQ1On0100000020101S1WO1S1Xg00[RS1YQ1WO1O2g013ZS1ZQ1WQ1XO2Q1Wn0100000020101g01AKS1[Q1Uf2Q13Q1WO1O2O1O4Q1BQ10Q11f3f2O4n0100000020100O3O1Q1@f3O1O3f0Q12Q1DQ1EQ1FQ1Gf2Q1HQ14f2O1Q13f2O1O2O2S1\Q1HQ1CQ1\O1Q13Q1\O1O2O2S1]Q1KQ11Q1LQ1]O1S1^Q1NQ1^Q13Q1]O1Q1CQ1]O1O6O2O1Q1SO2Q15Q15Q16Q1?Q1@Q1AQ10Q11Q1BQ10Q11Q15Q10Q12Q1CQ15Q10f0Q1TQ1EQ1FQ1Gf4Q1HQ14f4O1Q13f4O1O2O2S1_Q1HQ1CQ1_O1Q13Q1_O1O2O2S1`Q1KQ11Q1LQ1`O1S1aQ1NQ1aQ13Q1`O1Q1CQ1`O1O6O2S1bQ1UQ1DQ1bO1Q1QQ1RO1O2O2Q1bn0100000020101S1cO1S1dQ1YQ1cO1O2Q1ZQ1cQ1dO2Q1cn0100000020101Q1[Q1Uf3Q13Q1cO1O2O1O4O3O1Q1@f4O1O3f0Q12Q1CQ1VO1Q1YQ1VO1O2Q15Q15Q16Q1?Q1@Q1AQ10Q11Q1BQ10Q11Q15Q10f0Q1ZQ1TQ1EQ1FQ1Gf5Q1HQ14f5O1Q13f5O1O2O2S1eQ1HQ1CQ1eO1Q13Q1eO1O2O2S1fQ1KQ11Q1LQ1fO1S1gQ1NQ1gQ13Q1fO1Q1CQ1fO1O6O2S1hQ1UQ1DQ1hO1Q1QQ1RO1O2O2S1iQ1CQ1iO1O2Q1in0100000020101Q1[Q1Uf4Q13Q1iO1O2O1O4O3O1Q1@f5O1O3f0g00odS1jQ1?Q1@f4O1O2S1kQ1ki201bn0112001020101pB2120Q12Q1CQ1OO1Q1YQ1OO1O2Q15Q15Q16Q1?Q1@Q1AQ10Q11Q1BQ10Q11Q15Q10f0Q1ZQ1hQ1CQ1hO1O2Q1hn0100000020101Q1[Q1Uf4Q13Q1hO1O2O1O4O3O1Q1@f5O1O3f0Q1kQ1kn0112001020101pB2120n0112001020101pB2120Q1jQ1?Q1@f2O1O2n0112001020101pB2120Q16Q1?Q1@Q1AQ10Q11g029Hf1f0O2O3O1Q1@f1O1O3ei214havepB0121i221tpB0122o").
Qed.
  Lemma SF_read_buf_window t off n : SF (fst (read_buf t (RB_window off) n)) = SF t.
  Proof. unfold read_buf. cbv zeta. destruct (_ =? 0); [reflexivity|]. destruct (ds_wrap t =? 1); [|destruct (ds_wrap t =? 2)]; reflexivity. Qed.
  Lemma SF_st_fillw t n : SF (st_fillw t n) = SF t.
  Proof.
    unfold st_fillw. destruct (negb _); [|reflexivity].
    pose proof (SF_read_buf_window t (ds_strstart t) n) as E. destruct (read_buf t _ n) as [u k]. cbn [fst] in E. exact E.
  Qed.

  
  Theorem deflate_stored_rel_core W B :
    let s1 := s01 in let s2 := s02 in
    REL W C B bnd ms pm s1 s2 -> HWc W s1 -> SI c0 s01 s1 -> SI c0 s02 s2 ->
    let r1 := deflate_stored s1 flush in let r2 := deflate_stored s2 flush in
    snd r1 = snd r2
    /\ (exists W' B', REL W' C B' bnd ms pm (fst r1) (fst r2) /\ HWc W' (fst r1) /\ PBC B' (fst r1))
    /\ DC c0 (fst r1) /\ DC c0 (fst r2) /\ SF (fst r1) = SF s1 /\ dmode (fst r1) = 0.
  Proof.
    cbv zeta. set (s1 := s01). set (s2 := s02). intros R HW HS1 HS2.
    assert (PB0 : forall t B0, SI c0 s01 t -> PBC B0 t).
    { intros t B0 HS. pose proof HS as (_ & _ & _ & _ & _ & Hp).
      pose proof (SI_facts c0 _ HC0 _ HS) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpo & _).
      left. split; [exact Hpo | intros i Hi; exfalso; clear - Hi Hp; lia]. }
    assert (DONE : forall W' B' t1 t2 (b : block_state), REL W' C B' bnd ms pm t1 t2 -> HWc W' t1 -> SI c0 s01 t1 -> SI c0 s02 t2 -> SF t1 = SF s1 ->
              snd (t1, b) = snd (t2, b)
              /\ (exists W'' B'', REL W'' C B'' bnd ms pm (fst (t1, b)) (fst (t2, b)) /\ HWc W'' (fst (t1, b)) /\ PBC B'' (fst (t1, b)))
              /\ DC c0 (fst (t1, b)) /\ DC c0 (fst (t2, b)) /\ SF (fst (t1, b)) = SF s1 /\ dmode (fst (t1, b)) = 0).
    { intros W' B' t1 t2 b R' HW' G1 G2 ESF. cbn [fst snd]. split; [reflexivity|].
      split; [exists W', B'; split; [exact R' | split; [exact HW' | exact (PB0 _ _ G1)]]|].
      split; [exact (proj1 G1)|]. split; [exact (proj1 G2)|]. split; [exact ESF | exact (proj1 (proj2 (proj2 G1)))]. }
    pose proof (SI_facts c0 _ HC0 _ HS1) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
    rewrite (deflate_stored_eq s1 flush), (deflate_stored_eq s2 flush). cbv zeta. rel_fields R.
    set (mb := wrap32 (MIN (ds_pending_buf_size s1 - 5) (ds_w_size s1))). clearbody mb.
    set (fuel := Z.to_nat (cs_avail_out (ds_strm s1) + 1)). clearbody fuel.
    
    pose proof (loop_rel fuel W B s1 s2 mb R HW HS1 HS2) as LR. cbv zeta in LR.
    pose proof (proj2 (loop_stage c0 s01 flush HC0 fuel s1 mb HS1)) as HaiL. revert LR HaiL.
    destruct (deflate_stored_loop fuel s1 flush mb) as [sL1 last1]. destruct (deflate_stored_loop fuel s2 flush mb) as [sL2 last2]. cbn [fst snd].
    intros (Elast & [BL RL] & HWL & HSL1 & HSL2 & SFL) HaiL. subst last2.
    rewrite (rel_strm _ _ _ _ _ _ _ _ RL).
    pose proof (SI_facts c0 _ HC0 _ HSL1) as (DL & XL & VL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HaiL2 & _).
    assert (Eused : wrap32 (cs_avail_in (ds_strm s1) - cs_avail_in (ds_strm sL1)) = cs_avail_in (ds_strm s1) - cs_avail_in (ds_strm sL1))
      by (apply wrap32_id; clear - HaiL Hai HaiL2; lia).
    rewrite Eused.
    pose proof (sv_inlen _ _ V) as Il. pose proof (sv_inlen _ _ VL) as IlL. pose proof (sv_nin _ _ V) as Ni.
    
    set (used := cs_avail_in (ds_strm s1) - cs_avail_in (ds_strm sL1)) in *.
    assert (Hu : 0 <= used <= cs_next_in (ds_strm sL1)) by (subst used; clear - HaiL Il IlL Ni; lia). clearbody used.
    destruct (wupd_rel W BL sL1 sL2 used RL HWL HSL1 Hu) as [W2 [R2 HW2]].
    pose proof (wupd_stage c0 s01 HC0 sL1 used HSL1 Hu) as WS1. cbv zeta in WS1. destruct WS1 as (HSW1 & _ & _).
    pose proof (wupd_stage c0 s02 HC0 sL2 used HSL2 ltac:(rewrite (rel_strm _ _ _ _ _ _ _ _ RL); exact Hu)) as WS2. cbv zeta in WS2. destruct WS2 as (HSW2 & _ & _).
    pose proof (SF_st_wupd sL1 used) as SFW.
    set (sW1 := st_wupd sL1 used) in *. set (sW2 := st_wupd sL2 used) in *. clearbody sW1 sW2.
    pose proof (hw_rel W2 BL sW1 sW2 R2) as R3.
    pose proof (SI_facts c0 _ HC0 _ HSW1) as (_ & _ & _ & _ & _ & _ & Hl0W & _).
    assert (HW3 : HWc W2 (hw_st sW1)) by (unfold HWc; rewrite (WHI_hw_st sW1) by (rewrite Hl0W; lia); exact HW2).
    pose proof (proj1 (hw_stage c0 s01 HC0 sW1 HSW1)) as HS3. pose proof (proj1 (hw_stage c0 s02 HC0 sW2 HSW2)) as HS3'.
    pose proof (SF_hw_st sW1) as SF3.
    set (t1 := hw_st sW1) in *. set (t2 := hw_st sW2) in *. clearbody t1 t2.
    assert (SFt : SF t1 = SF s1) by (rewrite SF3, SFW; exact SFL).
    destruct (negb (last1 =? 0)); [exact (DONE W2 BL t1 t2 finish_done R3 HW3 HS3 HS3' SFt)|].
    rel_fields R3.
    match goal with |- context [if ?c then (t1, block_done) else _] => destruct c end; [exact (DONE W2 BL t1 t2 block_done R3 HW3 HS3 HS3' SFt)|].
    
    pose proof (SI_facts c0 _ HC0 _ HS3) as (_ & _ & _ & Sw3 & _ & _ & _ & Hbs3 & _ & _ & Hstr3 & Ewsz3 & _ & _ & _ & _ & _ & Hai3 & _).
    assert (Ehave : wrap32 (ds_window_size t1 - ds_strstart t1) = 2 * ds_w_size t1 - ds_strstart t1) by (rewrite Ewsz3; apply wrap32_id; clear - Hstr3 Hbs3 Sw3; lia).
    rewrite Ehave.
    pose proof (slide3_rel W2 BL t1 t2 _ R3 HW3 HS3 eq_refl) as SL. cbv zeta in SL.
    pose proof (slide3_stage c0 s01 HC0 t1 _ HS3 eq_refl) as SL1. cbv zeta in SL1.
    pose proof (slide3_stage c0 s02 HC0 t2 (2 * ds_w_size t1 - ds_strstart t1) HS3' ltac:(rewrite <- (rel_w_size _ _ _ _ _ _ _ _ R3), <- (rel_strstart _ _ _ _ _ _ _ _ R3); reflexivity)) as SL2. cbv zeta in SL2.
    pose proof (SF_st_slide3 t1 (2 * ds_w_size t1 - ds_strstart t1)) as SF4.
    revert SL SL1 SL2 SF4.
    destruct (st_slide3 t1 _) as [u1 have1]. destruct (st_slide3 t2 _) as [u2 have2]. cbn [fst snd].
    intros (Ehv & [W4 [R4 HW4]]) (HS4 & _ & Ehave4 & Ews4) (HS4' & _) SF4. subst have2.
    
    rewrite (rel_strm _ _ _ _ _ _ _ _ R4).
    pose proof (SI_facts c0 _ HC0 _ HS4) as (_ & _ & _ & _ & _ & _ & _ & Hbs4 & _ & _ & Hstr4 & _ & _ & _ & _ & _ & _ & Hai4 & _).
    assert (Hfm : 0 <= fmin have1 (cs_avail_in (ds_strm u1)) <= cs_avail_in (ds_strm u1) /\ fmin have1 (cs_avail_in (ds_strm u1)) <= 2 * ds_w_size u1 - ds_strstart u1).
    { unfold fmin. rewrite Ehave4, Ews4. destruct (Z.ltb_spec (cs_avail_in (ds_strm u1)) (2 * ds_w_size t1 - ds_strstart u1)) as [l|l]; clear - l Hai4 Hstr4 Hbs4 Ews4; lia. }
    set (n := fmin have1 (cs_avail_in (ds_strm u1))) in *. clearbody n.
    destruct (fillw_rel W4 BL u1 u2 n R4 HW4 HS4 (proj1 Hfm)) as [W5 [R5 HW5]].
    pose proof (proj1 (fillw_stage c0 s01 HC0 u1 n HS4 (proj1 Hfm) (proj2 Hfm))) as HS5.
    pose proof (proj1 (fillw_stage c0 s02 HC0 u2 n HS4' ltac:(rewrite (rel_strm _ _ _ _ _ _ _ _ R4); exact (proj1 Hfm))
                  ltac:(rewrite (rel_strstart _ _ _ _ _ _ _ _ R4), (rel_w_size _ _ _ _ _ _ _ _ R4); exact (proj2 Hfm)))) as HS5'.
    pose proof (SF_st_fillw u1 n) as SF5.
    set (v1 := st_fillw u1 n) in *. set (v2 := st_fillw u2 n) in *. clearbody v1 v2.
    
    pose proof (hw_rel W5 BL v1 v2 R5) as R6.
    pose proof (SI_facts c0 _ HC0 _ HS5) as (_ & _ & _ & _ & _ & _ & Hl05 & _).
    assert (HW6 : HWc W5 (hw_st v1)) by (unfold HWc; rewrite (WHI_hw_st v1) by (rewrite Hl05; lia); exact HW5).
    pose proof (proj1 (hw_stage c0 s01 HC0 v1 HS5)) as HS6. pose proof (proj1 (hw_stage c0 s02 HC0 v2 HS5')) as HS6'.
    pose proof (SF_hw_st v1) as SF6.
    set (x1 := hw_st v1) in *. set (x2 := hw_st v2) in *. clearbody x1 x2.
    
    pose proof (final_rel W5 BL x1 x2 R6 HW6 HS6) as FR. cbv zeta in FR. destruct FR as (Eb & [B7 [R7 P7]] & EW7 & SF7).
    pose proof (final_stage c0 s01 flush HC0 x1 HS6) as FN1. cbv zeta in FN1. destruct FN1 as (DC7 & _).
    pose proof (final_stage c0 s02 flush HC0 x2 HS6') as FN2. cbv zeta in FN2. destruct FN2 as (DC7' & _).
    split; [exact Eb|]. split; [exists W5, B7; split; [exact R7 | split; [unfold HWc; rewrite EW7; exact HW6 | exact P7]]|].
    split; [exact DC7|]. split; [exact DC7'|].
    assert (SFf : SF (fst (st_final x1 flush)) = SF s1) by (rewrite SF7, SF6, SF5, SF4, SF3, SFW; exact SFL).
    split; [exact SFf|]. rewrite (dmode_SF _ _ SFf). exact (proj1 (proj2 (proj2 HS1))).
  Qed.
End StoredRel.





Lemma CFG_of_INV s : INV s -> CFG s.
Proof. intros I. exact (conj (iv_wbits s I) (conj (iv_hbits s I) (iv_strat s I))). Qed.
Lemma CFG_SF a b : SF b = SF a -> CFG a -> CFG b.
Proof.
  intros E (C1 & C2 & C3). pose proof (SF_fields _ _ E) as ((_ & _ & _ & _ & _ & Esy) & _ & _ & _ & _ & (Ewb & Ehb & _)).
  unfold CFG. rewrite Esy, Ewb, Ehb. exact (conj C1 (conj C2 C3)).
Qed.
Lemma CFG_clean a b : clean a = clean b -> CFG a -> CFG b.
Proof.
  intros E (C1 & C2 & C3). unfold CFG.
  rewrite <- (clean_eq_fieldT ds_w_bits a b E ltac:(reflexivity)), <- (clean_eq_fieldT ds_hash_bits a b E ltac:(reflexivity)),
    <- (clean_eq_fieldT ds_strategy a b E ltac:(reflexivity)).
  exact (conj C1 (conj C2 C3)).
Qed.


Lemma SI_intro c0 s flush : BFPRE c0 s flush -> dmode s = 0 -> SI c0 s s.
Proof.
  intros (HC0 & HDC & Hp & Hst & Hfl) Hm.
  split; [exact HDC|]. split; [reflexivity|]. split; [exact Hm|]. split; [exact Hst|]. split; [apply OUTLE_refl | exact Hp].
Qed.

Theorem deflate_stored_rel c0 s1 s2 flush :
  C0OK' c0 -> SI c0 s1 s1 -> SI c0 s2 s2 -> FREL0 s1 s2 -> INV s1 -> INV s2 ->
  let r1 := deflate_stored s1 flush in let r2 := deflate_stored s2 flush in
  snd r1 = snd r2 /\ FREL0 (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2).
Proof.
  intros HC0 HS1 HS2 (W & C & B & bnd & ms & pm & R & HW & HP & HSY & HL) I1 I2.
  pose proof (deflate_stored_rel_core c0 s1 s2 flush HC0 C bnd ms pm W B R HW HS1 HS2) as XX. cbv zeta in XX.
  destruct XX as (E & (W' & B' & R' & HW' & P') & D1 & D2 & ESF & Hm).
  cbv zeta. split; [exact E|].
  assert (G1 : CFG (fst (deflate_stored s1 flush))) by (apply (CFG_SF s1); [exact ESF | apply CFG_of_INV; exact I1]).
  split.
  - exists W', C, B', bnd, ms, pm. split; [exact R'|]. split; [exact HW'|]. split; [exact P'|]. split.
    + intros i Hi. exfalso. pose proof (proj1 (proj2 (proj2 (dx_st0 _ (proj2 (proj1 D1)) Hm)))) as Hsn. clear - Hi Hsn. lia.
    + apply dmode0_level. exact Hm.
  - split; [apply (INV_of_DC c0); [exact D1 | exact G1]|].
    apply (INV_of_DC c0); [exact D2 | apply (CFG_clean (fst (deflate_stored s1 flush))); [exact (r_clean _ _ _ _ _ _ _ _ R') | exact G1]].
Qed.
