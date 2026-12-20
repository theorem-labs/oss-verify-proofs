(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFast1 — what both block loops ([deflate_fast], [deflate_slow]) share.

    - [rt_fb_frame], [rt_fbo_frame]: RT's flushes touch only the trees, the
      output side of the stream, and [block_start := strstart].
    - [m_fill_measure]: RT's [fill_window] moves bytes from the unread input
      to the lookahead, so [zlen zs_in + lookahead] is unchanged (the loop
      measure of both [deflate_fast] and [deflate_slow]).
    - [mt_inv_trip]: [mt_inv] after a trip, from Bridge/Risk's invariants and
      the window facts a trip keeps.
    - [s5_early] / [m_early]: the top-of-trip fill and its two early exits,
      identical in [deflate_fast_body] and [deflate_slow_body], against RT's
      [ds_need] / [ds_fill] tests in [df_step] and [ds_step]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MReadBuf
  MFill1 MFill2 MFill3 MFill4.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MFast1 () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD3DSt00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD3DSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs6mt_inv00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs6ms_inv00C56Stdlib6ZArith6BinInt1Z2leC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RC8dg_levelC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD5d_cfgK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs;ms_fast_invK47Corelib7Numbers7BinNums8positive02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs;ms_slow_invI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MFast18rt_frame00I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4zarrC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD9ls_windowC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD4d_lsI47Corelib7Numbers7BinNums1Z00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD<ls_highwaterI47Corelib4Init5Logic2or00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=ls_matchavailK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD;ls_strstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD;ls_matchlenC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD:ls_prevlenC56Stdlib6ZArith6BinInt1Z3addC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD<ls_lookaheadC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=ls_blockstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD=ls_matchstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RC9MIN_MATCHI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD6d_wrapI47Corelib4Init9Datatypes4list00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD5zs_inC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD6d_strmC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD7zs_doneC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch6MBasic2RD:zs_totalinC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs6mi_strC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD;ls_strstartC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD4d_lsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs7mi_lookC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge4Risk6MsDefs2RD<ls_lookaheadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs5mt_msC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RC8dg_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD5d_cfgC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs7cf_geomC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD6d_wrapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs5rb_okC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD9ls_windowC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD4d_lsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD=ls_matchavailC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD;ls_strstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD;ls_matchlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD:ls_prevlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD=ls_blockstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD<ls_highwaterI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk4zlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD7zs_doneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD6d_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD<ls_lookaheadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD=ls_matchstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD5zs_inC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RC9MIN_MATCHK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6DMatch:DMatchDefs6mt_inv01C47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RD:zs_totalinK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init5Logic2ex01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SLz := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateLz.
Module SBlk := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateBlk.

(* ------------------------------------------------------------------------- *)
(* 1.  RT's flushes                                                          *)
(* ------------------------------------------------------------------------- *)

Record rt_frame (t t' : RD.DSt) : Prop := mkRtFrame {
  rf_cfg  : RD.d_cfg t' = RD.d_cfg t;
  rf_wrap : RD.d_wrap t' = RD.d_wrap t;
  rf_in   : RD.zs_in (RD.d_strm t') = RD.zs_in (RD.d_strm t);
  rf_done : RD.zs_done (RD.d_strm t') = RD.zs_done (RD.d_strm t);
  rf_tin  : RD.zs_totalin (RD.d_strm t') = RD.zs_totalin (RD.d_strm t)
}.

Lemma rt_flush_pending_frame : forall s,
  rt_frame s (RD.flush_pending s) /\ RD.d_ls (RD.flush_pending s) = RD.d_ls s.
Proof.
  intros s. unfold RD.flush_pending. cbv zeta.
  destruct (Z.eqb _ 0); (split; [constructor|]); reflexivity.
Qed.

Lemma rt_fbo_frame : forall last s,
  rt_frame s (RD.flush_block_only last s)
  /\ RD.d_ls (RD.flush_block_only last s)
     = RD.setL_blockstart (RD.ls_strstart (RD.d_ls s)) (RD.d_ls s).
Proof.
  intros last s. unfold RD.flush_block_only. cbv zeta.
  match goal with |- context [RD.flush_pending ?x] => destruct (rt_flush_pending_frame x) as [[F1 F2 F3 F4 F5] F6] end.
  rewrite F6. cbn [RD.d_ls RD.setD_ls RD.setD_ts RD.setD_strm] in *.
  split; [constructor|reflexivity].
  - rewrite F1. reflexivity.
  - rewrite F2. reflexivity.
  - rewrite F3. reflexivity.
  - rewrite F4. reflexivity.
  - rewrite F5. reflexivity.
Qed.

Lemma rt_fb_frame : forall last s,
  rt_frame s (snd (RD.flush_block last s))
  /\ RD.d_ls (snd (RD.flush_block last s))
     = RD.setL_blockstart (RD.ls_strstart (RD.d_ls s)) (RD.d_ls s).
Proof.
  intros last s. unfold RD.flush_block. destruct (Z.eqb _ 0); apply rt_fbo_frame.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The loop measure across a fill                                        *)
(* ------------------------------------------------------------------------- *)

Lemma rt_fw_insert_la : forall f g str l, RD.ls_lookahead (RD.fw_insert f g str l) = RD.ls_lookahead l.
Proof.
  induction f as [|f IH]; intros g str l; cbn [RD.fw_insert]; [reflexivity|].
  destruct (Z.eqb (RD.ls_insert l) 0); [reflexivity|]. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; [rt_ls; reflexivity|].
  rewrite IH. rt_ls. reflexivity.
Qed.

Lemma rt_fw_seed_la : forall g l, RD.ls_lookahead (RD.fw_seed g l) = RD.ls_lookahead l.
Proof.
  intros g l. unfold RD.fw_seed. destruct (Z.leb _ _); [|reflexivity]. cbv zeta.
  rewrite rt_fw_insert_la. rt_ls. reflexivity.
Qed.

Lemma rt_fw_loop_measure : forall n g wrap l st,
  RC.dg_w_size g = 32768 ->
  Chunk.zlen (RD.zs_in (snd (RD.fw_loop n g wrap l st))) + RD.ls_lookahead (fst (RD.fw_loop n g wrap l st))
  = Chunk.zlen (RD.zs_in st) + RD.ls_lookahead l.
Proof.
  induction n as [|n IH]; intros g wrap l st Hw; [reflexivity|].
  cbn [RD.fw_loop]. rewrite m_rt_body_shape.
  assert (Hm : 0 <= snd (rt_pre g l)).
  { unfold rt_pre. cbv zeta. rewrite Hw.
    assert (0 <= Base.u32 (RD.ls_windowsize l - RD.ls_lookahead l - RD.ls_strstart l))
      by (unfold Base.u32; apply Z.mod_pos_bound; lia).
    destruct (Z.leb _ _); cbn [snd]; lia. }
  assert (Hla : RD.ls_lookahead (fst (rt_pre g l)) = RD.ls_lookahead l).
  { unfold rt_pre. cbv zeta. destruct (Z.leb _ _); cbn [fst]; [|reflexivity].
    unfold rt_slide, RD.slide_hash. cbv zeta.
    match goal with |- context [if ?c then _ else _] => destruct c end; rt_ls; reflexivity. }
  destruct (m_rt_rb_lens wrap (snd (rt_pre g l)) st Hm) as (K1 & K2 & _ & _).
  destruct (Z.eqb (Chunk.zlen (RD.zs_in st)) 0); cbn [fst snd]; [rewrite Hla; reflexivity|].
  set (st' := snd (RD.read_buf wrap (snd (rt_pre g l)) st)) in *.
  set (l' := RD.fw_seed g (rt_blit (fst (RD.read_buf wrap (snd (rt_pre g l)) st)) (fst (rt_pre g l)))).
  assert (Hl' : RD.ls_lookahead l' = RD.ls_lookahead l + Chunk.zlen (fst (RD.read_buf wrap (snd (rt_pre g l)) st))).
  { subst l'. rewrite rt_fw_seed_la. unfold rt_blit. rt_ls. rewrite Hla. reflexivity. }
  destruct (Z.ltb (RD.ls_lookahead l') RC.MIN_LOOKAHEAD && negb (Z.eqb (Chunk.zlen (RD.zs_in st')) 0));
    [rewrite IH by exact Hw|cbn [fst snd]]; lia.
Qed.

Lemma rt_hw_la : forall l, RD.ls_lookahead (RD.fw_highwater l) = RD.ls_lookahead l.
Proof.
  intros l. unfold RD.fw_highwater. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; rt_ls; reflexivity.
Qed.

Lemma m_fill_measure : forall t, RC.dg_w_size (RD.d_cfg t) = 32768 ->
  Chunk.zlen (RD.zs_in (RD.d_strm (RD.fill_if true t))) + RD.ls_lookahead (RD.d_ls (RD.fill_if true t))
  = Chunk.zlen (RD.zs_in (RD.d_strm t)) + RD.ls_lookahead (RD.d_ls t).
Proof.
  intros t Hw. unfold RD.fill_if, RD.fill_window. cbv zeta. cbn [RD.d_ls RD.d_strm RD.setD_ls RD.setD_strm fst snd].
  rewrite rt_hw_la. apply rt_fw_loop_measure. exact Hw.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  mt_inv after a trip                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma mt_inv_trip : forall p t',
  mt_inv p -> RK.ms_inv t' ->
  (RC.dg_level (RD.d_cfg t') <= 3 -> RK.ms_fast_inv t') ->
  (4 <= RC.dg_level (RD.d_cfg t') -> RK.ms_slow_inv t') ->
  rt_frame p t' ->
  RD.ls_window (RD.d_ls t') = RD.ls_window (RD.d_ls p) ->
  RD.ls_highwater (RD.d_ls t') = RD.ls_highwater (RD.d_ls p) ->
  (RD.ls_matchavail (RD.d_ls t') = 0
   \/ (RD.ls_matchavail (RD.d_ls t') = 1 /\ 1 <= RD.ls_strstart (RD.d_ls t'))) ->
  0 <= RD.ls_matchlen (RD.d_ls t') <= 258 -> 0 <= RD.ls_prevlen (RD.d_ls t') <= 258 ->
  RD.ls_strstart (RD.d_ls t') + RD.ls_lookahead (RD.d_ls t')
    = RD.ls_strstart (RD.d_ls p) + RD.ls_lookahead (RD.d_ls p) ->
  RD.ls_strstart (RD.d_ls p) <= RD.ls_strstart (RD.d_ls t') ->
  (RD.ls_blockstart (RD.d_ls t') = RD.ls_blockstart (RD.d_ls p)
   \/ RD.ls_strstart (RD.d_ls p) <= RD.ls_blockstart (RD.d_ls t') <= RD.ls_strstart (RD.d_ls t')) ->
  (RD.ls_matchstart (RD.d_ls t') = RD.ls_matchstart (RD.d_ls p)
   \/ 0 <= RD.ls_matchstart (RD.d_ls t') <= RD.ls_strstart (RD.d_ls t')) ->
  (RC.MIN_MATCH <= RD.ls_matchlen (RD.d_ls t') -> 1 <= RD.ls_strstart (RD.d_ls t')) ->
  mt_inv t'.
Proof.
  ltac2:(KReplay.run1 (kr_t_MFast1 ()) [] "p%1p%2p%3p%4p'2p'3g0000g001Og0031S10f1O1g004YS11f1O1g006;S12g006WS13g008>S14f2O1O1g009bS15g00:@S16g00:eS17O1O1S18O2g00;JS19f3O1pB1000Q12Q15g00<oS1:Q1:Q17O1O1S1;O1S1<Q13Q14f3O1O1O2g00=TS1=f4O1pB1000g00?9S1>f5f4O2Q1>f6f5g00@_S1?g00A9S1@g00BWS1Ag00D?S1Bf6O1O1Q1AQ1Bf7O1O1O3Q1?g00EbS1Cg00F@S1DQ1Bf7O1O1Q1DQ1Bf8O1O1O3g00GkS1EQ1?Q1Cg00HES1FQ1Bf8O1O1S1Gg00J1S1HO3g00JOS1IQ1?Q1CQ1GQ15Q17O1O3Q12Q15Q17O1g00JjS1JQ1Bf8O1O1O2O2O2Q1IQ12Q1Hg00LTS1KQ1Bf9O1O1S1LO2Q12Q1LQ15Q1:Q16Q1:Q1:Q1:Q1:Q1;O1O1S1MO1S1NO1S1OO1O1O1S1PO2O2Q1IQ12Q1Hg00N>S1QQ1Bf:O1O1S1RO2Q12Q1RQ1PO2O2Q1?Q1Cg00OgS1SQ1JQ1Bf;O1O1g00PDS1TQ1Bf;O1O1O2Q1SQ1JQ1Bf<O1O1S1UQ1TQ1Bf<O1O1O2O3Q12Q1JQ1Bf=O1O1S1VQ1UO2Q1EQ1?Q1Cg00QoS1WQ1Bf=O1O1S1XQ1WQ1Bf>O1O1O3Q1IQ12Q1JQ1Bf>O1O1S1YQ1XO2Q12Q1XQ1VO2O2O2Q1EQ1?Q1Cg00S[S1ZQ1Bf>O1O1S1[Q1ZQ1Bf?O1O1O3Q1IQ12Q1HQ1[O2Q12Q1[Q1YO2O2O2Q12g00UGS1\Q1KQ1Bf?O1O1O2Q12Q15Q17O1Q1JQ1Bf@O1O1O2pB1000Q10f@O1pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000f0Q1?g00VoS1]Q14f:O1Q14f;O1O3Q1?Q1Cg00XTS1^f;O1Q1^f<O1O3Q1?g00Z9S1_Q1CO1g00ZYS1`g00\=S1af<O1O1Q1`Q1af=O1O1O3Q1?Q1_Q1CO1g00]bS1bQ1af=O1O1Q1bQ1af>O1O1O3Q1?Q1Cg00_HS1cQ1af>O1O1Q1cQ1af?O1O1O3Q1?Q1@Q1AQ1Bf?O1O1Q1AQ1Bf@O1O1O3Q1?Q1CQ1DQ1Bf@O1O1Q1DQ1BfAO1O1O3Q1EQ1?Q1CQ1FQ1BfAO1O1S1dQ1HO3Q1IQ1?Q1CQ1dQ15Q17O1O3Q12Q15Q17O1Q1JQ1BfAO1O1O2O2O2Q1IQ12Q1HQ1KQ1BfBO1O1S1eO2Q12Q1eQ1PO2O2Q1IQ12Q1HQ1QQ1BfCO1O1S1fO2Q12Q1fQ1PO2O2Q1?Q1CQ1SQ1JQ1BfDO1O1Q1TQ1BfDO1O1O2Q1SQ1JQ1BfEO1O1S1gQ1TQ1BfEO1O1O2O3Q12Q1JQ1BfFO1O1S1hQ1gO2Q1EQ1?Q1CQ1WQ1BfFO1O1S1iQ1WQ1BfGO1O1O3Q1IQ12Q1JQ1BfGO1O1S1jQ1iO2Q12Q1iQ1hO2O2O2Q1EQ1?Q1CQ1ZQ1BfGO1O1S1kQ1ZQ1BfHO1O1O3Q1IQ12Q1HQ1kO2Q12Q1kQ1jO2O2O2Q12Q1\Q1KQ1BfHO1O1O2Q12Q15Q17O1Q1JQ1BfIO1O1O2pB1000g00a1S1lfIfGO2Q12Q1Hg00bQS1mg00d9S1nfIO1O1O2g00eZfJfHO2Q12Q1Hg00g;Q1nfJO1O1O2Q1lfLg00hdfLfJO2O2Q12Q1HQ1mQ1nfLO1O1O2Q10fMQ10fMO1fKQ1IQ12Q1Hg00jIS1og00kkS1pf\O1O1S1qO2Q12Q1qQ15Q16Q1;O1O1S1rO2O2Q1?Q1]Q1pf]O1g00mJS1sQ1oQ1pf]O1O1O1O3Q1?Q1Cg00o1f^O1Q15Q17O1O3g010QS1tf_O1Q11f`O1Q12Q1oQ1pfaO1O1Q18O2Q19fbO1pB1000Q12Q1<Q1oQ1pfbO1O1O2Q1=fcO1pB1000Q1CQ1IQ12Q1Hf0O2S1ug0126S1vf0Q15Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1OO1O1S1wO1O1O1O1O1O1O1O1O1S1xO2O2S1yQ1IQ12Q1Hg012Rg0145S1zfeO1f1O2S1{O2Q1vQ1{Q15Q1wO1S1|O2O2pB1000i201ipB1120Q1EQ1?Q1Cg015SQ1zfdO1O1S1}Q1HO3Q1IQ1?Q1CQ1}Q15Q17O1O3Q12Q15Q17O1g017:S1~Q1zfdO1O1O2O2O2Q1IQ1IQ12Q1Hg018_S20Q1zfeO1O1S21O2Q12Q21Q1PO2O2Q1IQ12Q1Hg01:DS22Q1zfeO1O1S23O2Q12Q23Q1PO2O2O2Q12g01;hS24Q1zffO1O1Q1~Q1zffO1O1O2Q1IQ12Q1Hg01=OQ1zfgO1O1S25O2Q12Q25Q1xO2O2g01?5S26Q1CQ1CQ1IQ1uQ1IQ1?Q1Cg01?OS27g01@nS28g01BOS29fiO1O1O1S2:Q1SQ1Sf0Q1~Q1zfiO1O1S2;O2g01CoS2<Q1zfiO1O1O2O3Q1IQ12Q1HQ1Sf0Q24Q1zfiO1O1O2O2Q1IQ12Q1HQ1Sf0g01EUS2=Q1zfiO1O1S2>O2O2Q12Q2>Q2;O2O2O2O2O2i214slidpB0121O2Q1vQ1SQ2:Q27g01G<S2?Q29fiO1O1O1O2g01H[S2@Q15Q1:Q17O1O1S2AQ15Q1NO1S2BO2S2CO2Q12g01I8Q20Q1zfjO1O1O2Q12Q15Q17O1Q1~Q1zfkO1O1O2pB1000Q26Q1CQ1CQ1IQ1uQ1IQ1?Q1CQ27Q28Q29flO1O1O1Q1SQ1Sf0Q1~Q1zflO1O1S2DO2Q2<Q1zflO1O1O2O3Q1IQ12Q1HQ1Sf0Q24Q1zflO1O1O2O2Q1IQ12Q1HQ1Sf0Q2=Q1zflO1O1S2EO2O2Q12Q2EQ2DO2O2O2O2O2pB0121Q10fkO1f2Q1CQ1IQ1uQ1IQ1?Q1CQ27Q28Q29fnO1O1O1Q1SQ1Sf0Q1~Q1zfnO1O1S2FO2Q2<Q1zfnO1O1O2O3Q1IQ12Q1HQ1Sf0Q24Q1zfnO1O1O2O2Q1IQ12Q1HQ1Sf0Q2=Q1zfnO1O1S2GO2O2Q12Q2GQ2FO2O2O2O2O2Q1IQ12Q1Hf1O2Q1IQ1?Q1CQ27Q28Q29foO1O1O1Q1SQ1Sf1Q1~Q1zfoO1O1S2HO2Q2<Q1zfoO1O1O2O3Q1IQ12Q1HQ1Sf1Q24Q1zfoO1O1O2O2Q1IQ12Q1HQ1Sf1Q2=Q1zfoO1O1S2IO2O2Q12Q2IQ2HO2O2O2O2Q10foO1f0Q12Q1Hf3O2Q1IQ1?Q1CQ27Q28Q29frO1O1O1Q1SQ1Sf4Q1~Q1zfrO1O1S2JO2Q2<Q1zfrO1O1O2O3Q1IQ12Q1HQ1Sf4Q24Q1zfrO1O1O2O2Q1IQ12Q1HQ1Sf4Q2=Q1zfrO1O1S2KO2O2Q12Q2KQ2JO2O2O2O2Q1IQ1?Q1CQ27Q28Q29fsO1O1O1Q1SQ1Sf5Q1~Q1zfsO1O1S2LO2Q2<Q1zfsO1O1O2O3Q1IQ12Q1HQ1Sf5Q24Q1zfsO1O1O2O2Q1IQ12Q1HQ1Sf5Q2=Q1zfsO1O1S2MO2O2Q12Q2MQ2LO2O2O2Q10fsO1f0Q1?Q1CQ27Q28Q29fuO1O1O1Q1SQ1Sf7Q1~Q1zfuO1O1O2Q2<Q1zfuO1O1O2O3Q1IQ12Q1HQ1Sf8Q24Q1zfvO1O1O2O2Q1IQ12Q1HQ1Sf8Q2=Q1zfvO1O1S2NO2O2Q12Q2NQ1~Q1zfvO1O1O2O2O2Q1IQ12Q1HQ1Sf9Q24Q1zfwO1O1O2O2Q1IQ12Q1HQ1Sf9Q2=Q1zfwO1O1S2OO2O2Q12Q2OQ1~Q1zfwO1O1O2O2Q10fwO1f0Q12Q1HQ1Sf;Q24Q1zfyO1O1O2O2Q1IQ12Q1HQ1Sf<Q2=Q1zfzO1O1S2PO2O2Q12Q2PQ1~Q1zfzO1O1O2O2Q1IQ12Q1HQ1Sf=Q2=Q1zf{O1O1S2QO2O2Q12Q2QQ1~Q1zf{O1O1O2Q10f{O1f0Q12Q1HQ1Sf?Q2=Q1zf}O1O1O2O2Q12Q2=Q1zf~O1O1Q1~Q1zf~O1O1O2g01J[f~g01LCS2RQ1]Q14p+01@O1Q1]Q1IQ12Q1HQ1of0O1O2Q12Q1of0O1Q1rO2O2i221dpB0122fRQ14f~O1fsO6Q2RQ1]Q14p+01@O1Q1]Q1?Q1]f0Q1sQ1of0O1O1O3pB0122fQQ14f~O1fsO6Q2RQ1CQ1^p+01@O1Q1CQ1?Q1Cf0Q15Q17O1O3S2Si231zpB0123fPQ1^f~O1frO6Q2RQ1CQ1^p+01@O1Q1CQ1IQ1EQ1?Q1Cf0Q1HO3Q2SO2Q1IQ12Q1Hg01LaQ29p+01@O1O1S2TO2S2UQ1vQ1SQ2TQ27Q2?Q29p+01@O1O1O1S2VO2Q2@Q2AQ15Q1OO1O2S2WO2O2O2pB0123Q2RQ1_Q1CO1Q1`Q1ap+01@O1O1S2XQ1_Q1CO1Q1IQ1EQ1?Q1CQ1^p+01AO1Q1HO3Q1?Q1CQ1^p+01AO1Q15Q17O1O3O2S2YQ1IQ2UQ1vQ1SQ2TQ27f0O1O2Q2WO2O2O2i241lpB0124Q2RQ1CQ1cQ1ap+01@O1O1Q1CQ1IQ2YQ1IQ1uQ1vQ1Sf0Q27Q1`Q1ap+01AO1O1O1O2Q2WO2O2O2pB0123fOQ1cQ1af~O1O1foO6Q1`Q1af~O1O1S2ZfqO6Q1^f~O1frO6Q1tf~O1ef|f{fzQ2RQ1@Q1AQ1Bp+01@O1O1Q1@Q1CQ1yQ1IQ12Q1Hf2f1O1O2Q1vf2f1O1Q1|O2O2pB1000pB1120pB0123fKQ1AQ1Bf~O1O1fnO6flg01NEQ1IQ12Q1HQ20Q1zf~O1O1S2[O2Q12Q2[Q1PO2O2Q1IQ12Q1HQ22Q1zf~O1O1S2\O2Q12Q2\Q1PO2O2fkfjO4Q1EQ1?Q1CQ1WQ1Bf~O1O1S2]Q1WQ1Bp+01@O1O1S2^O3S2_Q1IQ12Q1JQ1Bp+01@O1O1S2`Q2]O2Q12Q2]Q1JQ1Bf~O1O1O2O2S2aQ12Q24Q1zp+01@O1O1S2bQ1~Q1zp+01@O1O1S2cO2fgQ1?Q1CQ2^Q1WQ1Bp+01AO1O1S2dO3S2eQ2RQ1CQ1WQ1Bp+01BO1O1Q1CQ12f0Q1~Q1zp+01BO1O1S2fO2pB0123g01N`Q2AQ2BO2S2gQ1vQ1HQ2AO2Q12Q1HQ2BO2Q1vQ1HQ2CO2pB1000pB1000S2hQ12Q1HQ2AO2S2ig01OHS2jg01OdQ2AQ2Bf1O3pB0000i252HapB0125S2kQ2iQ2jQ12Q1HQ2CO2pB1000pB1125S2lQ1CQ1CQ1Cg01PHS2mg01PhS2ng01QTS2og01R@S2pQ1Cg01RiS2qQ1Cg01SRS2rQ2rg01T1S2sO1O1S2tO2S2uQ2pQ1CQ2qQ1CQ2rQ2sO1O2Q2qQ1CQ2sO2S2vO3S2wO3g01TPS2xO2g01U<S2yQ2nO1O3Q1_Q2nO1g01U\S2zQ1CQ2zQ1Cg01V:S2{Q1CO1f2g01VXS2|Q1Cf3O2O4f1Q2{Q1CO1O4g01W6S2}Q1CO1g01WTS2~g01X8S30Q1CO1g01XcS31g01YBS32Q32g01YbS33g01ZBS34Q30Q1CO1Q31Q32Q32Q33g01ZfS35Q1Cg01[QS36Q1CQ1:Q16Q17O1O1O2S37g01\4S38Q36Q1CQ1:Q17O1O2S39O4g01\[S3:O7g01];S3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ36Q1CQ17O2S3<Q38Q37O4Q3:O7Q3;Q32O1Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ3<Q38Q39O4Q3:O7S3=O8O8g01]]Q30Q1CO1Q33O2S3>g01^?f0f2g01_1g01_KS3?g01_kS3@O2Q1?Q3?g01`Kf0f2O2Q3@O3dg01a7Q1CQ1Hf1O3O4S3Ai264__ffpB2126i278__varmappB2127i285__witpB2128i294__x1pB0129i2:4__x2pB012:i2;4__x3pB012;Q1CQ1CQ1CQ12f2f1O2Q12f1f3O2Q12f2f3O2pB1000pB1000pB1129pB112:pB112;f0Q1~Q1zp+01EO1O1Q1~Q1zp+01DO1O1S3BQ1WQ1Bp+01EO1O1S3CfmfMO5i2<7__arithpB212<i2=6__sat6pB212=i2>6__sat7pB212>Q2df0O6i2?1EpB012?f0O1Q1IQ12Q1JQ1Bp+01AO1O1S3DQ2^O2Q12Q2^Q2`O2O2S3EQ2gQ2hQ2kQ2lp-0Q1CQ1CQ2yQ2nO1Q1_Q2nO1Q2zQ1CQ2|Q1Cf2O2f1Q2{Q1CO1O4Q2}Q1CO1Q2~Q30Q1CO1Q31Q32Q32Q33g01aVS3FQ30Q1CO1Q31Q32Q32Q33g01b:S3GQ30Q1CO1Q31Q32Q32Q33f4O6Q3=O7Q3;Q32O1Q3=O8Q3>Q3ApB2126pB2127pB2128pB0129pB012:i2@4__p1pB012@p-0Q1CQ1CQ1If2Q12f0f1O2O2Q12f1f2O2pB1000pB1129pB112:pB112@f0Q12Q1JQ1Bp+01EO1O1Q1WQ1Bp+01DO1O1S3HO2Q3BQ24Q1zp+01DO1O1S3If3O4pB212<pB212=pB212>pB012?f0O1n200100000021100011000Q2RQ1CQ1DQ1Bp+01@O1O1Q1CQ1IQ1uQ12f0Q1xO2O2pB0123fGQ1DQ1Bf~O1O1fmO6g01b^Q1CQ1CQ1IQ1uQ1IQ1?Q1CQ27Q28Q29p+01@O1O1O1Q1SQ1Sf0Q2cO2Q2<Q1zp+01@O1O1S3JO2O3Q1IQ12Q1HQ1Sf0Q2bO2O2Q1IQ12Q1HQ1Sf0Q2=Q1zp+01@O1O1S3KO2O2Q12Q3KQ2cO2S3LO2O2O2O2pB0121fAQ2RQ1_Q1CO1Q1bQ1ap+01@O1O1S3MQ1_Q1CO1Q1IQ12Q1HfBO2S3NQ1IQ1?Q1CQ27f0O1Q1SQ1SfBQ2cO2Q3JO2S3OO3Q1IQ12Q1HQ1SfBQ2bO2O2Q1IQ12Q1HQ1SfBQ3KO2O2Q3LO2O2S3PO2O2pB0124Q1EQ2_Q2aQ1IQ3NQ1IQ1?Q1CQ27Q1bQ1ap+01AO1O1O1S3QQ3OO3Q3PO2O2fgQ2eQ1EQ1?Q1CQ1ZQ1Bp+01AO1O1S3RQ1ZQ1Bp+01BO1O1S3SO3S3TQ1IQ12Q1HQ3RO2Q12Q3RQ3DO2O2S3UQ1IQ12Q1HfDO2Q1IQ1?Q1CQ27Q1bQ1ap+01CO1O1O1Q1SQ1SfDQ2fO2Q2<Q1zp+01BO1O1O2O3Q1IQ12Q1HQ1SfDQ24Q1zp+01BO1O1O2O2Q1IQ12Q1HQ1SfDQ2=Q1zp+01BO1O1S3VO2O2Q12Q3VQ2fO2O2O2O2O2S3WfhQ1?Q1CQ3SQ1ZQ1Bp+01CO1O1S3XO3S3YQ2RQ1CQ3HQ1CQ1IQ12Q1HfFO2S3ZQ1IQ1?Q1CQ27Q1bQ1ap+01EO1O1O1Q1SQ1SfFQ3BO2Q2<Q1zp+01DO1O1O2O3S3[Q1IQ12Q1HQ1SfFf0O2O2S3\Q1IQ12Q1HQ1SfFQ2=Q1zp+01DO1O1S3]O2O2Q12Q3]Q3BO2O2O2O2O2pB0123S3^Q2RQ1CQ1ZQ1Bp+01DO1O1S3_Q1CQ1IQ3ZQ1IQ3[Q1IQ12Q1HQ1SfFQ3CO2O2Q1IQ3\Q12f0Q3BO2O2S3`O2O2O2pB0123Q2gQ2hQ2kQ2lQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ2mQ2nQ2oQ2pQ1CQ2qQ1CQ2rQ2rQ2rQ2rQ2rQ2tO1S3aO1S3bO1S3cO1S3dO1S3eO2S3fQ2pQ1CQ2qQ1CQ3cO2S3gQ2vO3O3Q2xO2Q2mQ2nQ2oQ2pQ1CQ2qQ1CQ3dO2S3hQ2pQ1Cg01c8S3iQ1Cg01caQ1Cg01dBQ17O1O2S3jQ2uO3Q2vO3S3kO3Q2xO2Q2mQ2nQ2oQ2pQ1CQ3iQ1CQ3jQ3hO3Q2pQ1CQ2uQ2vO3S3lO3Q2xO2Q2yQ2nO1O3O3O3Q1_Q2nO1Q2zQ1CQ2zQ1CQ2|Q1Cf4O2S3mf2Q2zQ1CQ2|Q1Cf7O2S3nf6Q2|Q1Cf8O2S3oO4O4f1Q2zQ1CQ2|Q1Cf5O2S3pf3Q2{Q1CO1O4O4S3qQ2}Q1CO1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ36Q1CQ1:Q16Q1:Q17O1O1S3rO1O2S3sQ38Q36Q1CQ16Q17O1O2S3tO4Q3:O7S3uQ3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1Cg01d`S3vQ1CQ3tQ36Q1CQ1;O2S3wO3S3xg01eCS3yQ3vQ1CQ3sQ36Q1CQ1:Q16Q16Q17O1O1S3zO1O2S3{O3O4Q3:O7S3|Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ37Q38Q3sO4Q3:O7S3}Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1Cg01ejQ1CQ1HO2S3~Q38Q3vQ1CQ3<Q37O3O4Q3:O7S40Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ3~Q38Q3vQ1CQ3<Q36Q1CQ3rO2S41O3O4Q3:O7S42Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ39Q3yQ3vQ1CQ3vQ1CQ3<Q3sO3S43Q3{O3O4Q3:O7Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ3~Q38Q3<O4Q3:O7S44Q3;Q32O1Q3FQ30Q1CO1Q31Q32Q32Q33Q44Q3FQ30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ39Q3yQ3vQ1CQ3vQ1CQ3<Q3tO3Q3wO3O4Q3:O7Q3FQ30Q1CO1Q31Q32Q32Q33Q42Q3FQ30Q1CO1Q31Q32Q32Q33Q40Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ37Q38Q3tO4Q3:O7S45O7O7O7O7O8S46O8O8S47O8O8O8O8Q3>Q3ApB2126pB2127pB2128pB0129pB012:pB012;i2A4__x4pB012Ai2B4__x5pB012Bi2C4__x6pB012Ci2D4__x7pB012Di2E4__x8pB012EQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ12f6f2O2Q1?Q1CQ1Sf3f4O2Q1Sf7f8O2O3S48Q12f7f8O2Q12Q1HQ1Sf3f8O2O2Q12Q1HQ1Sf4f8O2O2Q1?Q1Cf6Q1SQ1Sf5f;O2f<O2O3Q12Q1Hf6O2Q1IQ12Q1Hf7O2Q1IQ1?Q1Cf8Q1SQ1Sf7f9O2f:O2O3Q1IQ12Q1HQ1Sf7f;O2O2Q1IQ12Q1HQ1Sf7f<O2O2Q12f<f9O2O2O2O2O2pB1000pB1000S49pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112ApB112BpB112CpB112DpB112Ef0Q2<Q1zp+01GO1O1S4:Q1~Q1zp+01GO1O1S4;Q1ZQ1Bp+01GO1O1S4<Q1WQ1Bp+01GO1O1S4=Q2<Q1zp+01FO1O1S4>Q1~Q1zp+01FO1O1S4?Q27Q1bQ1ap+01GO1O1O1S4@fHfofpf7f8f<f@fDO?pB212<pB212=pB212>Q3Xf0O6Q1WQ1Bp+01CO1O1S4Af2O6i2F2E'pB012Ff0O1Q1IQ12Q1HQ3SO2Q12Q3SQ1JQ1Bp+01BO1O1O2O2S4BQ2RQ1CQ3HQ3^Q2gQ2hQ2kQ2lQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ2mQ2nQ2oQ2pQ1CQ3hQ2wO3Q2xO2Q2mQ2nQ2oQ2pQ1CQ2qQ1CQ3bO2S4CQ3kO3Q2xO2Q2mQ2nQ2oQ2pQ1CQ3iQ1CQ3jQ4CO3Q3lO3Q2xO2Q2yQ2nO1O3O3O3Q1_Q2nO1Q3qQ2}Q1CO1Q2~Q30Q1CO1Q31Q32Q32Q33Q3FQ30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ3~Q38Q37O4Q3:O7Q45O7S4DQ3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q3|Q3;Q32O1Q47O8O8Q3>Q3ApB2126pB2127pB2128pB0129pB012:pB012;pB012ApB012BpB012CpB012DpB012EQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1IQ12Q1Hf5O2S4EQ12f5f2O2O2S4FQ48Q12Q1HQ1Sf2f6O2O2Q1?Q1Cf4Q1SQ1Sf3f9O2f:O2O3Q12Q1Hf4O2Q1IQ4EQ1IQ1?Q1Cf6Q1SQ1Sf5f7O2f8O2O3Q1IQ12Q1HQ1Sf5f9O2O2Q1IQ12Q1HQ1Sf5f:O2O2Q12f:f7O2O2O2O2O2pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112ApB112BpB112CpB112DpB112Ef0Q4:Q4;Q2=Q1zp+01FO1O1S4GQ4=Q4>Q4?Q4@fHf3fpf<f@fDO=pB212<pB212=pB212>Q4Af2O6pB012Ff0O1n200100001021100011000pB012?f0O1Q3EQ1EQ3TQ3UQ3WfhQ3YQ2RQ1CQ3_Q1CQ1IQ3ZQ1IQ3[Q1IQ12Q1HQ1SfFQ3IO2O2Q3`O2O2O2pB0123Q2gQ2hQ2kQ2lQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ2mQ2nQ2oQ2pQ1CQ2qQ1CQ2rQ3eO1O2S4HQ2pQ1CQ3fQ2pQ1CQ4CQ2vO3O3O3Q2xO2Q2mQ2nQ2oQ2pQ1CQ4HQ2pQ1CQ4CQ2pQ1CQ2qQ1CQ3aO2Q2vO3O3S4IO3Q2xO2Q2mQ2nQ2oQ2pQ1CQ3gQ3kO3Q2xO2Q2mQ2nQ2oQ2pQ1CQ3iQ1CQ3jQ3gO3Q3lO3Q2xO2Q2yQ2nO1O3O3S4JO3O3Q1_Q2nO1Q2zQ1CQ2zQ1CQ3mf2Q2zQ1CQ3nf6Q2{Q1CO1O4S4KO4f1Q2zQ1CQ3pf3Q2zQ1CQ2{Q1CO1f8Q3oO4O4O4Q2}Q1CO1Q2~Q30Q1CO1Q31Q32Q32Q33Q3FQ30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ3sQ38Q41O4Q3:O7S4LQ34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ41Q38Q3tO4Q3:O7O7Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q3uQ3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ3xQ3yQ3vQ1CQ3sQ36Q1CQ16Q3zO1O2S4MO3O4Q3:O7S4NQ3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q3}Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q40Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ39Q3yQ3vQ1CQ43Q4MO3O4Q3:O7Q3;Q32O1Q46O8S4OO8O8O8O8O8Q3>Q3ApB2126pB2127pB2128pB0129pB012:pB012;pB012ApB012BpB012CpB012DpB012EQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1IQ12f6f4O2Q12f4f2O2O2Q12f7f3O2Q1?Q1CQ1Sf4f5O2Q1Sf8f9O2O3S4PQ12f8f9O2Q12Q1HQ1Sf4f9O2O2Q49pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112ApB112BpB112CpB112DpB112Ef0Q4:Q4;Q4<Q24Q1zp+01FO1O1S4QQ4>Q4?Q4@fHf5fofpf7f8f@fDO?pB212<pB212=pB212>Q3Xf0O6pB012Ff0O1Q4BQ2gQ2hQ2kQ2lp-0Q1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ2mQ2nQ2oQ2pQ1CQ4HQ2wO3Q2xO2Q2mQ2nQ2oQ2pQ1CQ3hQ4IO3Q2xO2Q4JO3O3Q1_Q2nO1Q2zQ1CQ2zQ1CQ2zQ1CQ2zQ1CQ2|Q1Cf9O2f9Q2{Q1CO1O4f4Q2{Q1CO1O4f2Q4KO4f1Q2zQ1CQ3pf3Q2zQ1CQ2{Q1CO1f9Q3oO4O4O4Q2}Q1CO1Q2~Q30Q1CO1Q31Q32Q32Q33Q4DQ3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q3FQ30Q1CO1Q31Q32Q32Q33Q4LQ3GQ30Q1CO1Q31Q32Q32Q33f;O6O7Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q4NQ3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ36Q1CQ1MO2S4RQ38Q3sO4Q3:O7Q3;Q32O1Q2~Q30Q1CO1Q31Q32Q32Q33Q34Q30Q1CO1Q31Q32Q32Q33Q35Q1CQ3~Q38Q3vQ1CQ3<Q4RO3O4Q3:O7Q3;Q32O1Q4OO8O8O8O8O8Q3>Q3ApB2126pB2127pB2128pB0129pB012:pB012;pB012ApB012BpB012CpB012DpB012Ei2G4__x9pB012GpB012@p-0Q1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ4FQ1IQ12f7f5O2f:O2Q4PQ12f;f9O2Q12Q1HQ1Sf4f<O2O2Q49pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112ApB112BpB112CpB112DpB112EpB112GpB112@f0Q12Q1WQ1Bp+01FO1O1Q1JQ1Bp+01FO1O1O2Q2=Q1zp+01GO1O1Q4:Q4;Q4GQ4QQ4>Q4?Q4@fHf3f5fpf7f8f@fDOApB212<pB212=pB212>pB012Ff0O1n200100001021100011000pB012?f0O1n200100001021100011000Q1bQ1af~O1O1S4SfpO6O4Q2RQ1_Q1CO1Q3MQ1_Q1CO1Q1vQ1SQ27f0O1Q2VO2Q2CO2pB0124Q2RQ1_Q1CO1Q2XQ1_Q1CO1Q1vQ1SQ3QQ27f0O1O2Q2CO2pB0124fEQ2ZfqO6Q4SfpO6feO@i2H2Z4pB012Hi2I2Z3pB012If1f0O2n2001000000121000000i2J1HpB012Ji2K2Z2pB012Kf1f0O2n2001000000121000000pB012Ji2L2Z1pB012Lf1f0O2n2001000000121000000pB012Ji2M2Z0pB012Mf1f0O2n2011000000121000000pB012JpB0121f1f0O2i2N1xn201100000012112N000i2O6Hpend0pB012Oi2P4HinlpB012Pi2Q5HslidpB012Qi2R4Hhw0pB012Ri2S4Hbs0pB012Si2T4Hml0pB012Ti2U4Hma0pB012Ui2V5Hwin0pB012Vi2W4Hsl0pB012Wi2X4Hfa0pB012Xi2Y4Hms0pB012Yi2Z3HrbpB012Zi2[3HwrpB012[i2\4HcfgpB012\i2]4HlevpB012]f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0O?i2^8mt_leveli2_6mt_cfgi2`7mt_wrapi2a5mt_rbi2b5mt_msi2c7mt_fasti2d7mt_slowi2e6mt_wini2f5mt_mai2g5mt_mli2h5mt_bsi2i5mt_hwi2j7mt_slidi2k8mt_inleni2l7mt_pendn1010000001?112^12_12`12a12b12c12d12e12f12g12h12i12j12k12li2m5Hstr0pB212mi2n3HlkpB212ni2o4HstrpB212oi2p5HpendpB012pi2q4HmstpB012qi2r3HbspB012ri2s3HsspB012si2t4HsumpB012ti2u3HplpB012ui2v3HmlpB012vi2w3HmapB012wi2x3HhwpB012xi2y4HwinpB012yi2z2F5pB012zi2{2F4pB012{i2|2F3pB012|i2}2F2pB012}i2~2F1pB012~f4f3f2f1f0O5i306rf_cfgi317rf_wrapi325rf_ini337rf_donei346rf_tinn2001000010151130131132133134pB012Ji353HslpB0135i363HfapB0136i373HmspB0137i382HppB0138i392t'pB0139i3:1ppB013:o").
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The top-of-trip fill                                                  *)
(* ------------------------------------------------------------------------- *)

Definition s5_early (s : DS.deflate_state) (flush : Z) : DS.deflate_state * option SBlk.loop_out :=
  if Z.ltb (DS.ds_lookahead s) DS.MIN_LOOKAHEAD then
    let s := SLz.fill_window s in
    if Z.ltb (DS.ds_lookahead s) DS.MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH
    then (s, Some (SBlk.LRet SLz.need_more))
    else if Z.eqb (DS.ds_lookahead s) 0 then (s, Some SBlk.LBreak)
    else (s, None)
  else (s, None).

Theorem m_early : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let e := s5_early s flush in
  let p0 := RD.ds_fill t in
  dst_rel (fst e) p0 po pi /\ mt_inv p0 /\ em_inv (fst e)
  /\ RD.ls_strstart (RD.d_ls p0) + 262 <= 65536
  /\ Chunk.zlen (RD.zs_in (RD.d_strm p0)) + RD.ls_lookahead (RD.d_ls p0)
     = Chunk.zlen (RD.zs_in (RD.d_strm t)) + RD.ls_lookahead (RD.d_ls t)
  /\ match snd e with
     | Some (SBlk.LRet b) =>
         b = SLz.need_more /\ (RD.ds_need t && RD.ds_need p0 && Z.eqb flush 0) = true
     | Some SBlk.LBreak =>
         (RD.ds_need t && RD.ds_need p0 && Z.eqb flush 0) = false
         /\ (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls p0)) 0) = true
     | Some SBlk.LCont => False
     | None =>
         (RD.ds_need t && RD.ds_need p0 && Z.eqb flush 0) = false
         /\ (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls p0)) 0) = false
         /\ 1 <= RD.ls_lookahead (RD.d_ls p0)
     end.
Proof.
  intros s t po pi flush Hd Hm He e p0.
  pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) Hd))) as Ela.
  pose proof (m_cfg_facts t Hm) as Hc.
  subst e p0. unfold s5_early, RD.ds_fill, RD.ds_need.
  change DS.MIN_LOOKAHEAD with 262. change RC.MIN_LOOKAHEAD with 262. change Z_NO_FLUSH with 0.
  rewrite Ela.
  destruct (Z.ltb_spec (RD.ls_lookahead (RD.d_ls t)) 262) as [Lt|Ge]; cbn [andb fst snd].
  - destruct (m_fill_window s t po pi Hd Hm Lt) as (F1 & F2 & F3 & F4).
    pose proof (m_fill_measure t (cf_w_size _ Hc)) as Fm.
    pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) F1))) as Ela'.
    rewrite Ela'.
    assert (He' : em_inv (SLz.fill_window s)) by (exact (em_inv_frame s _ F4 He)).
    pose proof (fi_la _ (m_fw_inv_of_mt _ F2)) as Hla0.
    destruct (Z.ltb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 262) as [Lt'|Ge'];
      destruct (Z.eqb_spec flush 0) as [Fz|Fz]; cbn [andb];
      [ | destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 0) as [L0|L0]
        | destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 0) as [L0|L0]
        | destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 0) as [L0|L0] ];
      cbn [fst snd andb];
      (split; [exact F1|]); (split; [exact F2|]); (split; [exact He'|]); (split; [exact F3|]);
      (split; [exact Fm|]);
      first [ split; reflexivity | split; [reflexivity|]; split; [reflexivity|]; lia | lia ].
  - change (RD.fill_if false t) with t. pose proof (m_fw_inv_of_mt t Hm) as Hf.
    split; [exact Hd|]. split; [exact Hm|]. split; [exact He|].
    split; [pose proof (fi_room t Hf); lia|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.
