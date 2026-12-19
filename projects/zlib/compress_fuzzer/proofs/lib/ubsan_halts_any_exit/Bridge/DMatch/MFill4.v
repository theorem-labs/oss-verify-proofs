(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFill4 — [fill_window] whole.

    - [m_fw_loop]: the loops in lockstep.  S5 runs at most 263 trips, RT at
      most [avail_in + 2]; the induction carries both measures at once: a
      trip that does not stop grows the lookahead (the loop continues only
      below 262) and shrinks the unread input ([MFill3.m_fw_body]).
    - [m_highwater]: the [WIN_INIT] zero-fill.
    - [m_fill_window]: [DMatchIface.dm_fill_window].  The [ms_*] part of
      [mt_inv] afterwards is Bridge/Risk's [RiskIface.ms_fill]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require DEmitDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MReadBuf MFill1 MFill2 MFill3.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MFill4 () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface3arrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zarrI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge7IRelArr7arr_relK47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_lenI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_inbC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_getC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge6DMatch6MBasic2RD8win_zeroC56Stdlib6ZArith6BinInt1Z8leb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z8ltb_specK47Corelib4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface9wrap32_idC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface8arr_fillC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface<arr_get_fill".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SLz := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.DeflateLz.

(* ------------------------------------------------------------------------- *)
(* 1.  The loops                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma m_avail_zlen : forall s t po pi,
  dst_rel s t po pi -> DS.cs_avail_in (DS.ds_strm s) = Chunk.zlen (RD.zs_in (RD.d_strm t)).
Proof.
  intros s t po pi H. destruct H as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
  destruct Hst as (Hni & Hai & Hfit & Hby & Hin & _). rewrite <- Hin. symmetry. apply m_zlen_slice. lia.
Qed.

Theorem m_fw_loop : forall n m s t po pi,
  dst_rel s t po pi -> fw_inv t -> RD.ls_lookahead (RD.d_ls t) < 262 ->
  262 - RD.ls_lookahead (RD.d_ls t) <= Z.of_nat n ->
  Chunk.zlen (RD.zs_in (RD.d_strm t)) < Z.of_nat m ->
  let r := RD.fw_loop m (RD.d_cfg t) (RD.d_wrap t) (RD.d_ls t) (RD.d_strm t) in
  let t' := RD.setD_strm (snd r) (RD.setD_ls (fst r) t) in
  dst_rel (SLz.fill_window_loop n s 32768) t' po pi
  /\ fw_inv t'
  /\ RD.ls_strstart (fst r) + 262 <= 65536
  /\ RD.ls_matchlen (fst r) = RD.ls_matchlen (RD.d_ls t)
  /\ RD.ls_prevlen (fst r) = RD.ls_prevlen (RD.d_ls t)
  /\ DEmitDefs.em_view (SLz.fill_window_loop n s 32768) = DEmitDefs.em_view s.
Proof.
  induction n as [|n IH]; intros m s t po pi Hd Hf Hla Hn Hm r t'; [lia|].
  destruct m as [|m]; [unfold Chunk.zlen in Hm; lia|].
  subst r t'. cbn [SLz.fill_window_loop RD.fw_loop].
  destruct (m_fw_body s t po pi Hd Hf Hla) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
  cbv zeta in B1, B2, B3, B4, B5, B6, B7, B8.
  destruct (SLz.fill_window_body s 32768) as [s1 brk] eqn:EB.
  destruct (RD.fw_step (RD.d_cfg t) (RD.d_wrap t) (RD.d_ls t) (RD.d_strm t)) as [[brk' l1] st1] eqn:ER.
  cbn [fst snd] in B1, B2, B3, B4, B5, B6, B7, B8. subst brk'.
  set (t1 := RD.setD_strm st1 (RD.setD_ls l1 t)) in *.
  destruct brk.
  - cbn [fst snd]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
    split; [exact B5|]. split; [exact B6|exact B8].
  - destruct (B7 eq_refl) as [G1 G2]. clear B7.
    pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) B2))) as Ela.
    pose proof (m_avail_zlen _ _ _ _ B2) as Eav.
    subst t1. cbn [RD.d_ls RD.d_strm RD.setD_ls RD.setD_strm] in Ela, Eav, G1, G2, B4, B5, B6.
    rewrite Ela, Eav.
    change DS.MIN_LOOKAHEAD with 262. change RC.MIN_LOOKAHEAD with 262.
    destruct (Z.ltb_spec (RD.ls_lookahead l1) 262) as [Lt|Ge]; cbn [andb].
    + destruct (Z.eqb_spec (Chunk.zlen (RD.zs_in st1)) 0) as [Z0|Z0]; cbn [negb].
      * cbn [fst snd]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
        split; [exact B5|]. split; [exact B6|exact B8].
      * set (t1 := RD.setD_strm st1 (RD.setD_ls l1 t)) in *.
        assert (I1 : RD.ls_lookahead (RD.d_ls t1) < 262) by exact Lt.
        assert (I2 : 262 - RD.ls_lookahead (RD.d_ls t1) <= Z.of_nat n) by (subst t1; cbn; lia).
        assert (I3 : Chunk.zlen (RD.zs_in (RD.d_strm t1)) < Z.of_nat m) by (subst t1; cbn; lia).
        destruct (IH m s1 t1 po pi B2 B3 I1 I2 I3) as (C1 & C2 & C3 & C4 & C5 & C6).
        cbv zeta in C1, C2, C3, C4, C5, C6. subst t1.
        cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_strm] in C1, C2, C3, C4, C5, C6.
        replace (RD.setD_strm (snd (RD.fw_loop m (RD.d_cfg t) (RD.d_wrap t) l1 st1))
                   (RD.setD_ls (fst (RD.fw_loop m (RD.d_cfg t) (RD.d_wrap t) l1 st1))
                      (RD.setD_strm st1 (RD.setD_ls l1 t))))
          with (RD.setD_strm (snd (RD.fw_loop m (RD.d_cfg t) (RD.d_wrap t) l1 st1))
                   (RD.setD_ls (fst (RD.fw_loop m (RD.d_cfg t) (RD.d_wrap t) l1 st1)) t))
          in C1, C2 by (destruct t; reflexivity).
        split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
        split; [rewrite C4; exact B5|]. split; [rewrite C5; exact B6|]. rewrite C6. exact B8.
    + cbn [fst snd]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
      split; [exact B5|]. split; [exact B6|exact B8].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The WIN_INIT zero-fill                                                *)
(* ------------------------------------------------------------------------- *)

(** What [fw_highwater] changes on RT's side: the window (zeroes only) and
    [high_water] (up to the window end); nothing else. *)
Lemma rt_hw_fields : forall l,
  RD.ls_windowsize l = 65536 -> 0 <= RD.ls_strstart l -> 0 <= RD.ls_lookahead l ->
  RD.ls_strstart l + RD.ls_lookahead l <= 65536 -> 0 <= RD.ls_highwater l <= 65536 ->
  let l' := RD.fw_highwater l in
  RD.ls_strstart l' = RD.ls_strstart l /\ RD.ls_lookahead l' = RD.ls_lookahead l
  /\ RD.ls_insert l' = RD.ls_insert l /\ RD.ls_matchlen l' = RD.ls_matchlen l
  /\ RD.ls_prevlen l' = RD.ls_prevlen l /\ RD.ls_matchavail l' = RD.ls_matchavail l
  /\ RD.ls_blockstart l' = RD.ls_blockstart l /\ RD.ls_matchstart l' = RD.ls_matchstart l
  /\ RD.ls_windowsize l' = RD.ls_windowsize l
  /\ 0 <= RD.ls_highwater l' <= 65536
  /\ (forall i, RD.ls_window l' i = 0 \/ RD.ls_window l' i = RD.ls_window l i).
Proof.
  intros l Hws Hss Hla Hroom Hhw l'. subst l'. unfold RD.fw_highwater, RD.WIN_INIT, RC.MAX_MATCH.
  rewrite Hws. cbv zeta.
  repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end;
    rt_ls; repeat split; try lia;
    intros i; unfold RD.win_zero; try (destruct (_ && _)); first [left; reflexivity | right; reflexivity].
Qed.

Lemma m_fill_rel : forall (a : arr) (z : Base.zarr) ofs cnt,
  arr_rel a z 0 65536 -> arr_len a = 65536 -> 0 <= cnt < 2 ^ 32 ->
  arr_rel (arr_fill a ofs (wrap32 cnt) 0) (RD.win_zero ofs cnt z) 0 65536.
Proof.
  ltac2:(KReplay.run1 (kr_t_MFill4 ()) [] "p%1p%2p%3p%4p'2g0000g001>g002WS10Q10g0035S11f3f2g004MS12g004kS13g005IS14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14g005nS15O1O1S16O1O1O1S17O1O1O1O1O1O1O1O1O1O1O1O1S18O4g006SS19Q10g006mS1:Q10f4O2Q18O3g008?S1;g008ZS1<Q12f2O2S1=g0096S1>f2g009RQ13Q14Q15O1O1S1?Q13Q17O1S1@O2S1AO2O2Q10Q1;Q1<Q12f0O2Q1>f0Q18O2S1BO2g009oS1CQ10g00:MS1DQ10g00:mS1EQ1Eg00;KS1Ff6f1O2S1Gg00;hS1Hf1g00<ES1If6g00<bS1JQ12g00=?S1Kf5O1O2O2O2O2g00>PS1LQ10f8f1O3S1MO2Q12g00?bS1NQ10f8f1O3S1On0100000020000Q10Q19Q10f0g00A4S1Pf7f6f8f2O4S1QO3i201zpB0120Q1CQ10f5Q10Q19Q10Q1DQ10Q1EQ1EQ1Ff7f2O2S1RQ1Hf2Q1If7Q1JQ12f0O2O2O2O2Q1LQ10f9f2O3O2Q12Q1NQ10f9f2O3S1Sn0100000020000Q1QO3pB0120Q1CQ10Q18Q10Q19Q10Q1DQ10Q1EQ1EQ1RQ1Hf2Q1If7Q1JQ12f6O2O2O2O2Q1EQ1FQ12f2O2Q1Hf2f0O2O2O2Q12Q1Sn0100000020000Q1DQ10Q1EQ1RQ1Hf2Q1If7f6O2O2O2Q12f8f2O1n0100000020000O3pB0120g00BVS1Tf6f1O2g00C8S1UQ1<f6f1O2Q1>f1f6O2Q1GO3Q1RQ1DQ1UQ1<f8f3O2Q1>f3f8O2Q19Q10Q1DQ10Q1EQ1Ef1Q1Hf5Q1If:Q1JQ12f9O2O2S1VO2S1WO2Q1EQ1FQ12f5O2Q1Hf5Q18O2O2O2Q12Q1NQ10f<f5O3n0100000020000Q1DQ10Q1Ef1Q1Hf5Q1If:f9O2O2O2Q12f;f5O1n0100000020000O3f1Q1<f9f4O2g00C\S1Xf5Q1VO2S1YQ1UQ1>f5Q1VO2Q1<Q1Vf5O2Q1WO3S1ZQ1Hf6Q1If;Q1JQ12f:O2O2O2S1[Q1DQ1UQ1>f7Q1If<Q1JQ12f;O2O2S1\O2S1]Q1<Q1\f7O2S1^Q19Q10Q1DQ10Q1EQ1Eg00D>S1_f1O2S1`Q1EQ1FQ12f9O2Q1Hf9Q18O2O2S1aO2Q12Q1NQ10f@f9O3S1bn0100000020000Q1DQ10Q1EQ1_Q1Hf9Q1If>f=O2S1cO2S1dO2Q12f?f9O1n0100000020000O3f1Q1>f8Q1If=Q1JQ12f<O2O2S1eO2S1fQ1Xf9Q1cO2S1gQ1UQ1>f9Q1cO2Q1<Q1cf9O2Q1dO3S1hQ1Hf:Q1If?f>O2O2S1iQ1DQ1UQ1>f;Q1If@f?O2S1jO2S1kQ1<Q1jf;O2S1lQ19Q10Q1DQ10Q1EQ1EQ1_Q1_O2S1mQ1EQ1FQ12f=O2S1nQ1Hf=Q18O2O2S1oO2Q12Q1NQ10fDf=O3S1pn0100000020000Q1DQ10Q1`Q12fCf=O1n0100000020000S1qO3f1Q1>f<Q1IfAf@O2S1rO2S1sQ1TQ12f=O2S1tQ1UQ1<Q12f=O2Q1>f=Q12O2Q1nO3S1uQ1FQ12f>O2S1vQ1DQ1UQ1<Q12f?O2S1wQ1>f?Q12O2S1xQ19Q10Q1DQ10Q1EQ1mQ1Ef1Q1HfAQ18O2S1yO2S1zO2Q12Q1NQ10fHfAO3S1{n0100000020000S1|Q1DQ10Q1mQ12fGfAO1n0100000020000S1}O3f1Q1<Q12f@O2S1~Q1XfAQ18O2S20Q1UQ1>fAQ18O2Q1<Q18fAO2Q1yO3S21Q1HfBQ18O2S22Q1DQ1UQ1>fCQ18O2S23Q1<Q18fCO2S24Q19Q10Q1DQ10Q1EQ1mQ1`O2Q12Q1NQ10fLfEO3S25n0100000020000S26Q1DQ10Q1mQ12fKfEO1n0100000020000S27O3f1Q1>fDQ18O2S28g00D^Q12fIO2S29g00E@S2:Q1;Q1>Q12fIO2Q19Q10Q1JQ12fIO2S2;fIO3O2Q1;Q1<fIQ12O2Q19Q10Q2;Q12O3O2O2S2<Q1JQ12fJO2S2=Q10g00EZQ1?Q1@O2S2>Q1>Q12Q1?O2Q1<Q12Q1@O2Q1>Q12Q1AO2pB1000pB1000S2?Q1<Q12Q1?O2S2@g00FBS2Ag00F^Q1?Q1@f1O3pB0000i212HapB0121S2BQ2@Q2AQ1<Q12Q1AO2pB1000pB1121S2CQ1;Q1<Q12fIO2S2DQ1>fIQ18O2S2EQ19Q10Q12Q12O3S2FfHQ1<Q12fKO2S2GQ1>fLQ18O2S2HQ1;Q1<Q12fQO2S2IQ1>fQQ1AO2S2JQ2FfNQ1<Q12fSO2S2KQ1>fTQ1AO2S2Lg00GBS2Mg00GbS2NO1g00HNS2OQ2NO1g00HnS2PQ10O1g00ILS2QQ10O1g00IjS2Rg00JNS2SQ10O1g00K9S2Tg00KXS2UQ2Ug00L8S2Vg00LXS2WQ10g00MCS2XQ10Q12O2S2Yg00MfS2ZQ2YO4g00NMS2[O7g00NmQ2SQ10O1Q2VO2S2\g00OOf0f2g00PAQ1DQ1_O2Q19Q1Dg00P[f0f2O2Q1_O3dg00QGQ10Q12f1O3O4S2]i224__ffpB2122i238__varmappB2123i245__witpB2124Q2Ff0i257__arithpB2125i262H8pB0126i272H7pB0127f1f0O2n2001000000121000000i282H6pB0128i292H5pB0129f1f0O2n2001000000121000000i2:6__sat5pB212:i2;6__sat6pB212;i2<2z4pB212<i2=2H4pB212=Q19Q10Q1DQ10Q1EQ1mQ1mO2Q12Q25n0100000020000S2^Q27O3ei2>2H3pB012>f0O1Q1<Q18fDO2S2_Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ19Q10Q1NQ10fQfJO3S2`Q12O3S2afHQ2GQ2HQ1;Q2IQ2JQ19Q10Q1NQ10fUfNO3S2bQ12O3S2cfNQ2KQ2Lp-0Q10Q2MQ2NO1Q2OQ2NO1g00QfS2dQ10Q2dQ10g00RDS2eQ10f1O2S2ff1Q2PQ10O1O4S2gf1Q2PQ10O1O4S2hQ2QQ10O1g00RbS2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2XQ10Q18O2S2jg00SFS2kg00SmS2lQ10Q16O2S2mO4Q2[O7g00TPS2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2mg00U2S2oQ2jO4Q2[O7Q2nQ2UO1g00UYS2pQ2SQ10O1Q2TQ2UQ2UQ2Vf3O6S2qO8O8Q2\Q2]pB2122pB2123pB2124i2?4__x1pB012?i2@4__p1pB012@p-0Q10Q1<Q18f0O2Q1>f1Q18O2f3pB1000pB1000pB112?pB112@S2rf0Q19Q10Q1NQ10fYfRO3S2sQ12O3S2tfRf=f5O4pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=S2uQ19Q10Q1DQ10Q1EQ1mQ1EQ1_g00V=S2vO2S2wO2Q12Q25n0100000020000S2xQ27O3epB012>f0O1i2A1bn200212A00000021100011000i2B2b0pB212BpB212Ai2C2H2pB012Cf0O1Q1>f@Q12O2S2yQ20Q21Q22Q1DQ1UQ23Q24Q19Q10Q1DQ10Q1EQ1mQ1EQ2vf1O2S2zO2Q12Q25n0100000020000S2{Q27O3f1Q28Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ2afHQ2GQ2HQ1;Q2IQ2JQ2cfNQ2KQ2Lp-0Q10Q2MQ2NO1Q2OQ2NO1Q2hQ2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2mQ2oQ2YO4Q2[O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2YQ2kQ2mO4Q2[O7S2|Q2nQ2UO1Q2qO8O8Q2\Q2]pB2122pB2123pB2124pB012?pB012@p-0Q10Q1>f0Q12O2Q1<Q12f1O2S2}f3pB1000pB1000pB112?pB112@S2~f0Q2tfRfAf6O4pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=S30Q19Q10Q1DQ10Q1EQ1mQ1EQ2vQ1_O2S31O2Q12Q25n0100000020000S32Q27O3epB012>f0O1Q2_Q30Q19Q10Q1DQ10Q1EQ1mQ1EQ2vQ2vO2S33O2Q12Q25n0100000020000S34Q27O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1n200212A00001021100011000pB212BpB212Ai2D2H1pB012Df0O1Q1<Q1rf<O2S35Q1tQ1uQ1vQ1DQ1UQ1wQ1xQ19Q10Q1|Q1DQ10Q2wQ12fGfAO1n0100000020000S36O3f1Q1~Q20Q21Q22Q1DQ1UQ23Q24Q19Q10Q26Q1DQ10Q2wQ12fKfEO1n0100000020000S37O3f1Q28Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ19Q10Q12fPfJO1O3fHQ2GQ2HQ1;Q2IQ2JQ19Q10Q12fTfNO1O3fNQ2KQ2Lp-0p-0p-0Q10Q10Q10Q10g00V]S38Q2Ng00W=S39g00WiS3:Q10g00XRS3;Q10g00Y;S3<Q3<Q3<g00YZS3=O1O1S3>O1O2S3?Q3:Q10Q3;Q10Q3<Q3=O1O2S3@Q3;Q10Q3=O2S3AO3S3BO3g00Z9S3CO2Q38Q2NQ39Q3:Q10Q3?Q3:Q10Q3;Q10Q3>O2S3DQ3@O3S3EO3Q3CO2Q2MQ2NO1O3O3Q2OQ2NO1Q2dQ10Q2dQ10Q2eQ10f2O2S3Ff4Q2eQ10f4O2O4S3Gf4Q2dQ10Q2eQ10f3O2S3Hf1Q2PQ10O1O4O4S3IQ2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2Vg00ZeS3JQ2SQ10O1Q2TQ2UQ2UQ2Vg00[IS3KQ2SQ10O1Q2TQ2UQ2UQ2VQ2pQ2SQ10O1Q2TQ2UQ2UQ2Vf6O6S3LQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2lQ10Q14g00[mS3MQ15O1O1O2S3NQ2ZQ2lQ10Q3MQ15O1O2S3OO4Q2[O7O7S3PQ3KQ2SQ10O1Q2TQ2UQ2UQ2VQ2pQ2SQ10O1Q2TQ2UQ2UQ2Vf7O6S3QQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3NQ2ZQ2YO4Q2[O7O7O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10g00\RS3RQ10Q2lQ10Q3MQ14Q15O1O1O2S3SQ3OO3S3TQ2kQ2mO4Q2[O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2mQ2oQ3RQ10Q3SQ3NO3S3UO4Q2[O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3SQ2kQ2mO4Q2[O7Q2nQ2UO1Q2pQ2SQ10O1Q2TQ2UQ2UQ2Vf8O6S3VO8S3WO8O8O8Q2\Q2]pB2122pB2123pB2124pB012?i2E4__x2pB012Ei2F4__x3pB012Fi2G4__x4pB012GpB012@i2H4__p2pB012Hi2I4__p3pB012Ip-0p-0p-0Q10Q10Q10Q10Q2:Q1;f4Q19Q10f3f0O3S3XO2S3YQ1;f5Q19Q10f3Q12O3S3ZO2S3[O2Q1<Q1If3f1O2S3\f2O2S3]Q1>f3Q1If4f5O2S3^O2Q1<f5f4O2f:pB1000S3_pB1000pB1000pB1000pB112?pB112EpB112FpB112GpB112@pB112HpB112If0Q19Q10Q12fXfRO1O3Q1<fVQ12O2S3`Q1>Q12fVO2S3af;fWfRfVf<fEfIfMO;pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=Q19Q10Q2^Q37O3epB012>f0O1Q2_Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ19Q10Q2`fPfJO1O3S3bfHQ2GQ2HQ1;Q2IQ2JQ19Q10Q2bfTfNO1O3S3cfNQ2KQ2Lp-0Q10Q2MQ2NO1Q2OQ2NO1Q2dQ10Q2PQ10O1f1Q2gO4S3dQ2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2jQ2kQ3SO4Q2[O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3SQ2oQ2jO4Q2[O7Q2nQ2UO1Q2qO8O8Q2\Q2]pB2122pB2123pB2124pB012?pB012@Q2rf0Q19Q10Q2sfXfRO1O3S3efRf=f5O4pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=S3fQ19Q10Q2xQ37O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1Q2yQ20Q21Q22Q1DQ1UQ23Q24Q19Q10Q2{Q37O3f1Q28Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ3bfHQ2GQ2HQ1;Q2IQ2JQ3cfNQ2KQ2Lp-0Q10Q2MQ2NO1Q2OQ2NO1Q3dQ2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3SQ2oQ2YO4Q2[O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2YQ2kQ3SO4Q2[O7Q2nQ2UO1Q2qO8O8Q2\Q2]pB2122pB2123pB2124pB012?pB012@Q2~f0Q3efRfAf6O4pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=S3gQ19Q10Q32Q37O3epB012>f0O1Q2_Q3gQ19Q10Q34Q37O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1n200212A00001021100011000pB212BpB212ApB012Df0O1n200212A00001021100011000pB212BpB212Ai2J2H0pB012Jf0O1Q1<Q1ef8O2S3hQ1gQ1hQ1iQ1DQ1UQ1kQ1lQ19Q10Q1DQ10Q1EQ2wQ1oO2Q12Q1pn0100000020000Q1qO3f1Q1sQ1tQ1uQ1vQ1DQ1UQ1wQ1xQ19Q10Q1DQ10Q1EQ2wQ1zO2Q12Q1{n0100000020000S3iQ1}O3f1Q1~Q20Q21Q22Q1DQ1UQ23Q24Q19Q10Q1DQ10Q1EQ2wQ1`O2Q12Q25n0100000020000S3jQ27O3f1Q28Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ2afHQ2GQ2HQ1;Q2IQ2JQ2cfNQ2KQ2Lp-0p-0p-0Q10Q10Q10Q10Q38Q2NQ39Q3:Q10Q3?Q3:Q10Q3DQ3AO3O3Q3CO2S3kQ38Q2NQ39Q3:Q10g00]5S3lQ10g00]^Q10g00^?Q15O1O2S3mQ3?O3S3nQ3EO3Q3CO2Q2MQ2NO1O3O3Q2OQ2NO1Q3IQ2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ3JQ2SQ10O1Q2TQ2UQ2UQ2VQ3PQ3KQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3OQ2kQ2YO4Q2[O7Q3QO7O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2mQ2oQ3TO4Q2[O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3UQ2kQ2mO4Q2[O7Q2nQ2UO1Q3WO8O8O8Q2\Q2]pB2122pB2123pB2124pB012?pB012EpB012FpB012GpB012@pB012HpB012Ip-0p-0p-0Q10Q10Q10Q10Q2:Q3YQ1;Q1<f0Q12O2f5O2O2Q1>f2Q3\O2Q1<Q3^f3O2S3oQ3_pB1000pB1000pB1000pB112?pB112EpB112FpB112GpB112@pB112HpB112If0Q2tQ19Q10f;Q12O3Q3af;fWfRfVf<fEfIfMO;pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=Q19Q10Q1DQ10Q1EQ2wQ1mO2Q12Q25n0100000020000S3pQ27O3epB012>f0O1Q2_Q2uQ19Q10Q1DQ10Q1EQ2wQ2wO2Q12Q25n0100000020000S3qQ27O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1Q2yQ20Q21Q22Q1DQ1UQ23Q24Q19Q10Q1DQ10Q1EQ2wQ2zO2Q12Q25n0100000020000S3rQ27O3f1Q28Q30Q19Q10Q1DQ10Q1EQ2wQ31O2Q12Q25n0100000020000S3sQ27O3epB012>f0O1Q2_Q30Q19Q10Q1DQ10Q1EQ2wQ33O2Q12Q25n0100000020000S3tQ27O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1n200212A00001021100011000pB212BpB212ApB012Df0O1Q35Q1tQ1uQ1vQ1DQ1UQ1wQ1xQ19Q10Q3iQ36O3f1Q1~Q20Q21Q22Q1DQ1UQ23Q24Q19Q10Q3jQ37O3f1Q28fHfEQ29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ1;Q1<Q12fJO2Q1>fJQ18O2O2fHQ2GQ2HQ1;Q2IQ2JQ1;Q1<Q12fNO2Q1>fNQ18O2O2fNQ2KQ2LQ10Q2MQ2NO1Q2OQ2NO1Q2fQ2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2lQ10Q15O2S3uQ2oQ2jO4Q2[O7S3vQ2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2YQ2kQ3uO4Q2[O7S3wQ2nQ2UO1Q3KQ2SQ10O1Q2TQ2UQ2UQ2VQ3wQ3vO7O8O8Q2\Q2]pB2122pB2123pB2124pB012?Q10Q1BQ2}Q1;Q1=Q1>f2Q18O2O2pB1000pB1000pB112?f0fRf5f6O3pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=O2S3xQ19Q10Q3pQ37O3epB012>f0O1Q2_Q3fQ19Q10Q3qQ37O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1Q2yQ20Q21Q22Q1DQ1UQ23Q24Q19Q10Q3rQ37O3f1Q28Q3gQ19Q10Q3sQ37O3epB012>f0O1Q2_Q3gQ19Q10Q3tQ37O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1n200212A00001021100011000pB212BpB212ApB012Df0O1n200212A00001021100011000pB212BpB212ApB012Jf0O1n200212A00001021100011000pB212BpB212Ai2K1HpB012Kf0O1Q1>f4f9O2Q1YQ1ZQ1[Q1DQ1UQ1]Q1^Q19Q10Q1DQ10Q1EQ2zQ1aO2Q12Q1bn0100000020000Q1DQ10Q1EQ2vQ1dO2Q12f?f9O1n0100000020000O3f1Q1fQ1gQ1hQ1iQ1DQ1UQ1kQ1lQ19Q10Q1DQ10Q1EQ31Q1oO2Q12Q1pn0100000020000Q1DQ10Q2zQ12fCf=O1n0100000020000S3yO3f1Q1sQ1tQ1uQ1vQ1DQ1UQ1wQ1xQ19Q10Q1DQ10Q1EQ31Q1zO2Q12Q1{n0100000020000S3zQ1DQ10Q31Q12fGfAO1n0100000020000S3{O3f1Q1~Q20Q21Q22Q1DQ1UQ23Q24Q19Q10Q1DQ10Q1EQ31Q1`O2Q12Q25n0100000020000S3|Q1DQ10Q31Q12fKfEO1n0100000020000S3}O3f1Q28Q3xQ19Q10Q1DQ10Q1EQ31Q1mO2Q12Q25n0100000020000S3~Q3}O3epB012>f0O1Q2_Q3fQ19Q10Q1DQ10Q1EQ31Q2wO2Q12Q25n0100000020000S40Q3}O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1Q2yQ20Q21Q22Q1DQ1UQ23Q24Q19Q10Q1DQ10Q1EQ31Q2zO2Q12Q25n0100000020000S41Q3}O3f1Q28Q3gQ19Q10Q1DQ10Q1EQ31Q31O2Q12Q25n0100000020000S42Q3}O3epB012>f0O1Q2_Q3gQ19Q10Q1DQ10Q1EQ31Q33O2Q12Q25n0100000020000S43Q3}O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1n200212A00001021100011000pB212BpB212ApB012Df0O1Q35Q1tQ1uQ1vQ1DQ1UQ1wQ1xQ19Q10Q3zQ1DQ10Q33Q12fGfAO1n0100000020000S44O3f1Q1~Q20Q21Q22Q1DQ1UQ23Q24Q19Q10Q3|Q1DQ10Q33Q12fKfEO1n0100000020000S45O3f1Q28Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ3bfHQ2GQ2HQ1;Q2IQ2JQ3cfNQ2KQ2Lp-0Q10Q10Q10Q38Q2NQ39Q3:Q10Q3DQ3BO3Q3CO2Q2MQ2NO1O3Q2OQ2NO1Q2dQ10Q2dQ10Q2ff3Q3HO4f3Q2dQ10Q3Ff3Q2PQ10O1O4O4Q2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3RQ10Q3NQ2mO3Q2kQ3SO4Q2[O7S46Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3SQ2oQ3NO4Q2[O7S47Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2|Q2nQ2UO1Q2pQ2SQ10O1Q2TQ2UQ2UQ2Vf5O6O8O8O8Q2\Q2]pB2122pB2123pB2124pB012?pB012EpB012FpB012@p-0Q10Q10Q10Q1<Q1If2f0O2f1O2Q1>f2f3O2Q1=f6pB1000pB1000pB1000pB112?pB112EpB112FpB112@f0Q3efWfRfVfEfMf2O7pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=Q19Q10Q3~Q45O3epB012>f0O1Q2_Q3fQ19Q10Q40Q45O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1Q2yQ20Q21Q22Q1DQ1UQ23Q24Q19Q10Q41Q45O3f1Q28Q3gQ19Q10Q42Q45O3epB012>f0O1Q2_Q3gQ19Q10Q43Q45O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1n200212A00001021100011000pB212BpB212ApB012Df0O1n200212A00001021100011000pB212BpB212ApB012Jf0O1Q3hQ1gQ1hQ1iQ1DQ1UQ1kQ1lQ19Q10Q1DQ10Q1EQ33Q1oO2Q12Q1pn0100000020000Q3yO3f1Q1sQ1tQ1uQ1vQ1DQ1UQ1wQ1xQ19Q10Q1DQ10Q1EQ33Q1zO2Q12Q1{n0100000020000S48Q3{O3f1Q1~Q20Q21Q22Q1DQ1UQ23Q24Q19Q10Q1DQ10Q1EQ33Q1`O2Q12Q25n0100000020000S49Q3}O3f1Q28Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ3bfHQ2GQ2HQ1;Q2IQ2JQ3cfNQ2KQ2Lp-0p-0Q10Q10Q10Q10Q38Q2NQ39Q3:Q10Q3lQ10Q3mQ3DO3Q3BO3S4:Q3CO2Q38Q2NQ39Q3:Q10Q3?Q4:O3Q3CO2Q2MQ2NO1O3O3Q2OQ2NO1Q2dQ10Q2dQ10Q2ff4Q3HO4f4Q3GO4S4;Q2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ3JQ2SQ10O1Q2TQ2UQ2UQ2VQ3KQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2YQ2oQ2mO4Q2[O7S4<Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q2lQ10Q3MQ3MQ15O1O1O2S4=Q2ZQ2mO4Q2[O7O7Q3KQ2SQ10O1Q2TQ2UQ2UQ2VQ3LQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q4=Q2ZQ2YO4Q2[O7S4>O7O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ10Q3RQ10Q3NQ4=O3Q2kQ3SO4Q2[O7S4?Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ47Q2nQ2UO1Q3QO8O8O8Q2\Q2]pB2122pB2123pB2124pB012?pB012EpB012FpB012GpB012@pB012Hp-0p-0Q10Q10Q10Q10Q2:Q1;Q1>Q12f0O2S4@Q3XO2Q1;f4Q3ZO2O2Q1<Q1If3f4O2f2O2Q1>f3f4O2f8pB1000pB1000pB1000pB112?pB112EpB112FpB112GpB112@pB112Hf0Q3eQ3`f;fWfRfVf<fIfMO9pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=Q19Q10Q1DQ10Q1EQ33Q1mO2Q12Q25n0100000020000S4AQ3}O3epB012>f0O1Q2_Q3fQ19Q10Q1DQ10Q1EQ33Q2wO2Q12Q25n0100000020000S4BQ3}O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1Q2yQ20Q21Q22Q1DQ1UQ23Q24Q19Q10Q1DQ10Q1EQ33Q2zO2Q12Q25n0100000020000S4CQ3}O3f1Q28Q3gQ19Q10Q1DQ10Q1EQ33Q31O2Q12Q25n0100000020000S4DQ3}O3epB012>f0O1Q2_Q3gQ19Q10Q1DQ10Q1EQ33Q33O2Q12Q25n0100000020000S4EQ3}O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1n200212A00001021100011000pB212BpB212ApB012Df0O1Q35Q1tQ1uQ1vQ1DQ1UQ1wQ1xQ19Q10Q48Q44O3f1Q1~Q20Q21Q22Q1DQ1UQ23Q24Q19Q10Q49Q45O3f1Q28Q29Q2<Q2=Q10Q2>Q2?Q2BQ2CQ1;Q2DQ2EQ3bfHQ2GQ2HQ1;Q2IQ2JQ3cfNQ2KQ2Lp-0p-0p-0Q10Q10Q10Q10Q38Q2NQ39Q3:Q10Q3nQ3BO3Q3CO2Q38Q2NQ3kQ2MQ2NO1O3O3Q2OQ2NO1Q4;Q2QQ10O1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ3JQ2SQ10O1Q2TQ2UQ2UQ2VQ3KQ2SQ10O1Q2TQ2UQ2UQ2VQ4<Q3LO7Q3KQ2SQ10O1Q2TQ2UQ2UQ2VQ3QQ4>O7O7Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ46Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ4?Q2nQ2UO1Q2iQ2SQ10O1Q2TQ2UQ2UQ2VQ47Q2nQ2UO1Q3VO8O8O8O8Q2\Q2]pB2122pB2123pB2124pB012?pB012EpB012FpB012GpB012@pB012HpB012Ip-0p-0p-0Q10Q10Q10Q10Q2:Q1;Q4@f4O2Q3[O2Q3]Q3oQ1>f4f5O2f:pB1000pB1000pB1000pB1000pB112?pB112EpB112FpB112GpB112@pB112HpB112If0Q3eQ3`Q19Q10f;fVO3f;fWfRfVf<fEfIfMO;pB2125pB0126pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=Q19Q10Q4AQ45O3epB012>f0O1Q2_Q3fQ19Q10Q4BQ45O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1Q2yQ20Q21Q22Q1DQ1UQ23Q24Q19Q10Q4CQ45O3f1Q28Q3gQ19Q10Q4DQ45O3epB012>f0O1Q2_Q3gQ19Q10Q4EQ45O3epB012>f0O1n200212A00000021100011000pB212BpB212ApB012Cf0O1n200212A00001021100011000pB212BpB212ApB012Df0O1n200212A00001021100011000pB212BpB212ApB012Jf0O1n200212A00001021100011000pB212BpB212ApB012Kf0O1n200212A00001021100011000pB212BpB212AQ1:Q10f8O2f3O6Q19Q10Q1DQ10Q1EQ1EQ1GQ1Hf1Q1If6Q1JQ12f5O2O2O2O2Q1MO2Q12Q1On0100000020000Q1Pf6f5f7f1O4O3eQ1Kf5O1g00^]f5f2O2O6Q1NQ10g00`1S4FQ10f8f6Q1Kf5O1Q12O5f1O3g00aDQ10f8f6Q1Kf5O1Q12f1O6O6i2L2HjpB012Li2M1jpB012MQ11Q4FQ10f6f4Q1Kf3O1Q12O5Q1Pf4f3f5O3Q12Q18O4ei2N2HcpB012Ni2O2HlpB012Oi2P2HrpB012Pi2Q3cntpB012Qi2R3ofspB012RpB0120i2S1apB012So").
Qed.

Theorem m_highwater : forall s t l,
  lz_rel s (RD.setD_ls l t) -> RD.ls_windowsize l = 65536 ->
  0 <= RD.ls_strstart l -> 0 <= RD.ls_lookahead l -> RD.ls_strstart l + RD.ls_lookahead l <= 65536 ->
  0 <= RD.ls_highwater l <= 65536 ->
  lz_rel (SLz.fill_window_high s) (RD.setD_ls (RD.fw_highwater l) t)
  /\ nonlz_view (SLz.fill_window_high s) = nonlz_view s.
Proof.
  intros s t l Hl Hws Hss Hla Hroom Hhw.
  pose proof (lzr_hw _ _ Hl) as Ehw. pose proof (lzr_wsz _ _ Hl) as Ews. pose proof (lzr_ss _ _ Hl) as Ess.
  pose proof (lzr_la _ _ Hl) as Ela. pose proof (lzr_win _ _ Hl) as Hrw. pose proof (lzr_wlen _ _ Hl) as Hwl.
  cbn [RD.d_ls RD.setD_ls] in Ehw, Ews, Ess, Ela, Hrw, Hwl. rewrite Hws in Ews, Hrw, Hwl.
  unfold SLz.fill_window_high, RD.fw_highwater.
  change DS.WIN_INIT with 258. unfold RD.WIN_INIT, RC.MAX_MATCH.
  rewrite Ehw, Ews, Ess, Ela, Hws. cbv zeta.
  destruct (Z.ltb_spec (RD.ls_highwater l) 65536);
    [| split; [rewrite <- rt_setD_ls_ls with (b := l); exact Hl | reflexivity]].
  destruct (Z.ltb_spec (RD.ls_highwater l) (RD.ls_strstart l + RD.ls_lookahead l)).
  - set (curr := RD.ls_strstart l + RD.ls_lookahead l).
    set (init := if 258 <? 65536 - curr then 258 else 65536 - curr).
    assert (Hi : 0 <= init <= 258) by (subst init; destruct (Z.ltb_spec 258 (65536 - curr)); lia).
    split; [|reflexivity].
    apply lz_set_high_water; [|reflexivity].
    apply lz_set_window; [exact Hl | apply arr_len_fill |].
    rewrite Hws. apply m_fill_rel; [exact Hrw | exact Hwl | mpow; lia].
  - destruct (Z.ltb_spec (RD.ls_highwater l) (RD.ls_strstart l + RD.ls_lookahead l + 258)).
    + set (init := if 65536 - RD.ls_highwater l <? RD.ls_strstart l + RD.ls_lookahead l + 258 - RD.ls_highwater l
                   then 65536 - RD.ls_highwater l
                   else RD.ls_strstart l + RD.ls_lookahead l + 258 - RD.ls_highwater l).
      assert (Hi : 0 <= init <= 65536)
        by (subst init; destruct (Z.ltb_spec (65536 - RD.ls_highwater l)
              (RD.ls_strstart l + RD.ls_lookahead l + 258 - RD.ls_highwater l)); lia).
      split; [|reflexivity].
      apply lz_set_high_water; [|rewrite ds_high_water__set_window, Ehw; reflexivity].
      apply lz_set_window; [exact Hl | apply arr_len_fill |].
      rewrite Hws. apply m_fill_rel; [exact Hrw | exact Hwl | mpow; lia].
    + split; [exact Hl | reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  fill_window                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem m_fill_window : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t ->
  RD.ls_lookahead (RD.d_ls t) < 262 ->
  dst_rel (SLz.fill_window s) (RD.fill_if true t) pre_out pre_in
  /\ mt_inv (RD.fill_if true t)
  /\ RD.ls_strstart (RD.d_ls (RD.fill_if true t)) + 262 <= 65536
  /\ DEmitDefs.em_view (SLz.fill_window s) = DEmitDefs.em_view s.
Proof.
  intros s t po pi Hd Hm Hla.
  pose proof (m_fw_inv_of_mt t Hm) as Hf.
  pose proof (m_s5_geom s t (proj1 Hd) Hm) as Hg.
  (* Bridge/Risk's half of mt_inv afterwards *)
  assert (Hfill : RD.ds_fill t = RD.fill_if true t)
    by (unfold RD.ds_fill, RD.ds_need; change RC.MIN_LOOKAHEAD with 262; rewrite (proj2 (Z.ltb_lt _ _) Hla); reflexivity).
  pose proof (RK.ms_fill t (mt_ms t Hm)) as (Ms1 & Ms2 & Ms3). rewrite Hfill in Ms1, Ms2, Ms3.
  unfold SLz.fill_window. rewrite (sg_w_size _ Hg). cbv zeta.
  unfold RD.fill_if, RD.fill_window in *. cbv zeta in *. cbn [fst snd] in *.
  assert (Hz : 0 <= Chunk.zlen (RD.zs_in (RD.d_strm t))) by (unfold Chunk.zlen; lia).
  pose proof (fi_la t Hf) as Hla0.
  destruct (m_fw_loop 263 (Z.to_nat (Chunk.zlen (RD.zs_in (RD.d_strm t))) + 2) s t po pi Hd Hf Hla)
    as (L1 & L2 & L3 & L4 & L5 & L6); [lia | lia |].
  cbv zeta in L1, L2, L3, L4, L5, L6.
  set (r0 := RD.fw_loop (Z.to_nat (Chunk.zlen (RD.zs_in (RD.d_strm t))) + 2) (RD.d_cfg t) (RD.d_wrap t)
               (RD.d_ls t) (RD.d_strm t)) in *.
  set (sL := SLz.fill_window_loop 263 s 32768) in *.
  rewrite rt_strm_ls in L1, L2 |- *.
  rewrite rt_strm_ls in Ms1, Ms2, Ms3.
  destruct L2 as [Fc Fw Frb Fws Fss Fla Froom Fins Fwin Fma Fbs Fhw Fslid Finl].
  cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_strm] in Fc, Fw, Frb, Fws, Fss, Fla, Froom,
    Fins, Fwin, Fma, Fbs, Fhw, Fslid, Finl.
  pose proof L1 as L1'. apply m_dst_split in L1' as [Hl1 _].
  destruct (m_highwater sL (RD.setD_strm (snd r0) t) (fst r0) Hl1 Fws Fss Fla Froom Fhw) as [H1 H2].
  destruct (rt_hw_fields (fst r0) Fws Fss Fla Froom Fhw) as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
  split.
  { rewrite <- (rt_setD_ls_ls (RD.fw_highwater (fst r0)) (fst r0)).
    eapply m_lz_step; [exact L1 | exact H2 | rewrite rt_setD_ls_ls; exact H1]. }
  split.
  { destruct Hm as [Hlev Hcfg Hwr Hrb Hms Hfa Hsl Hwin Hma Hml Hbs Hhw Hslid Hinl].
    destruct Fslid as (slid & Z0 & Z1 & Z2 & Z3 & Z4).
    constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_strm];
      rewrite ?W1, ?W2, ?W3, ?W4, ?W5, ?W6, ?W7, ?W8, ?W9; try assumption.
    all: first
      [ intros Hq; first [apply Ms2 | apply Ms3]; first [apply Hfa | apply Hsl]; exact Hq
      | intros i Hi; destruct (W11 i) as [E|E]; rewrite E; [lia | apply Fwin; exact Hi]
      | rewrite L4, L5; exact Hml
      | exists slid; lia ]. }
  split; [cbn [RD.d_ls RD.setD_ls]; rewrite W1; exact L3|].
  rewrite (m_em_of_nonlz sL (SLz.fill_window_high sL) H2). exact L6.
Qed.
