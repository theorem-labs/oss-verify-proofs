(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwStep
  SwDrain SwInit SwSlow G5Chain ZREmitShell ZREmitBody ZREmitBytes
  ZRTreeState ZREvSnap ZRThread Gap7Strict.
Import ListNotations.
Import SymbolIdDeclIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZREmitFace () := "I47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z4onesK47Corelib4Init9Datatypes4list01C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01C46Stdlib6ZArith4ZdivAZ_div_mod_eq_fullC56Stdlib6ZArith6BinInt1Z3mulC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr06C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z7mod_modK46Stdlib9micromega6VarMap1t01C46Stdlib6ZArith4Zdiv?Z_mod_plus_fullC56Stdlib6ZArith6BinInt1Z7div_addC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega=RingMicromega3Op203C56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z=shiftr_shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base2u8C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk4be32".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ==========================================================================
   1.  The run pack — [emitter_shell]'s conjunction, verbatim.
   ========================================================================== *)

Definition ZR_ShellPack (x : list Z) (g : DeflGeom) (sd : DSt)
           (bs : BlockState) (s' : DSt) (evs : list FlushEv) : Prop :=
  defl_init2 (-1) 8 15 8 0 = Some g
  /\ dg_level g = 6
  /\ dg_strategy g = 0
  /\ dg_w_bits g = 15
  /\ GeomOk2 g 15 15
  /\ deflate_slow Z_FINISH sd = (bs, s')
  /\ d_cfg sd = g
  /\ d_wrap sd = 1
  /\ zs_out (d_strm sd) = [120; 156]
  /\ zs_availout (d_strm sd) = zr_deflate_bound 15 (zlen x) - 2
  /\ zs_in (d_strm sd) = x
  /\ zs_done (d_strm sd) = []
  /\ bw_out (ts_bw (d_ts sd)) = []
  /\ bw_valid (ts_bw (d_ts sd)) = 0
  /\ bw_buf (ts_bw (d_ts sd)) = 0
  /\ DsInv g 1 0 (fun _ => False) [] sd
  /\ Forall (EvOk g 1 (zs_done (d_strm s'))) evs
  /\ EvChain evs (ts_bw (d_ts sd)) (zs_out (d_strm sd))
                 (zs_availout (d_strm sd))
                 (ts_bw (d_ts s')) (zs_out (d_strm s'))
                 (zs_availout (d_strm s'))
  /\ zs_done (d_strm s') ++ zs_in (d_strm s') = x
  /\ d_wrap s' = 1
  /\ d_cfg s' = g
  /\ ( (exists evs0 evf,
          evs = evs0 ++ [evf]
          /\ Forall (fun e => fe_last e = 0) evs0
          /\ fe_last evf = 1
          /\ EvTile evs 0 (zlen (zs_done (d_strm s')))
          /\ zs_in (d_strm s') = []
          /\ zs_done (d_strm s') = x
          /\ CkInv 1 (d_strm s')
          /\ zs_totalin (d_strm s') = zlen x
          /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
             \/ (bs = FinishDone /\ 0 <= zs_availout (d_strm s')) ))
     \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0
         /\ Forall (fun e => fe_last e = 0) evs) )
  /\ (bs = FinishDone -> 4 <= zs_availout (d_strm s') ->
      exists body,
        zs_out (d_strm s') = [120; 156] ++ body
        /\ zlen body = (zr_deflate_bound 15 (zlen x) - 2)
                       - zs_availout (d_strm s')
        /\ zr_deflate ZR_DEFAULT_LEVEL 15 x
           = Some ([120; 156] ++ body
               ++ [u8 (Z.shiftr (Z.shiftr (zs_adler (d_strm s')) 16) 8);
                   u8 (Z.land (Z.shiftr (zs_adler (d_strm s')) 16) 255);
                   u8 (Z.shiftr (Z.land (zs_adler (d_strm s')) 65535) 8);
                   u8 (Z.land (Z.land (zs_adler (d_strm s')) 65535) 255)]))
  /\ (exists te, EvTile evs 0 te /\ te <= zlen (zs_done (d_strm s')))
  /\ ZRTreeInv (d_ts sd)
  /\ ZRTreeInv (d_ts s')
  /\ Forall (EvSnapOk g) evs
  /\ dg_max_dist g = 32506.

Lemma emitter_shell_pack : forall x,
  Forall (fun b => 0 <= b < 256) x ->
  exists g sd bs s' evs, ZR_ShellPack x g sd bs s' evs.
Proof.
  intros x Hx.
  destruct (emitter_shell x Hx) as (g & sd & bs & s' & evs & P).
  exists g, sd, bs, s', evs. exact P.
Qed.

(* ==========================================================================
   2.  The two seams.
   ========================================================================== *)

(** The bound seam: the emitted stream fits the bound — the walk exits [FinishDone]
    with the 4 trailer bytes of room.  The bound proof's obligation. *)
Definition ZR_BoundSeam : Prop :=
  forall x g sd bs s' evs,
    Forall (fun b => 0 <= b < 256) x ->
    zlen x < ZR_MAX_INPUT ->
    ZR_ShellPack x g sd bs s' evs ->
    bs = FinishDone /\ 4 <= zs_availout (d_strm s').

(** Walk-threading: the tree-state bundles at every flush event. *)
Definition ZR_ThreadSeam : Prop :=
  forall x g sd bs s' evs,
    Forall (fun b => 0 <= b < 256) x ->
    ZR_ShellPack x g sd bs s' evs ->
    Forall ZR_SpanGuard evs
    /\ Forall (fun e => ZR_DynEntry (d_ts (fe_s e))) evs.

(* ==========================================================================
   3.  Closed arithmetic: the trailer bytes ARE [be32], and the bound is
       at least the fixed overhead.
   ========================================================================== *)

Lemma trailer_bytes_be32 : forall ad,
  [u8 (Z.shiftr (Z.shiftr ad 16) 8);
   u8 (Z.land (Z.shiftr ad 16) 255);
   u8 (Z.shiftr (Z.land ad 65535) 8);
   u8 (Z.land (Z.land ad 65535) 255)] = be32 ad.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZREmitFace ()) [] "p%1p%2p%3p'2g0000S10g000NS11Q10g000lS12f0g001LS13g001iS14g002GS15Q15Q15Q15g002lS16O1O1O1S17O1S18O1S19Q14Q17O1S1:O2O2Q10g003QS1;g003kS1<Q10O1g004KS1=Q10g004kS1>f0Q14Q15Q15Q15Q15Q18O1O1O1O1S1?O1S1@O2S1AQ1=Q10Q1>g005KS1BQ12f1Q19O2S1Cg005iS1DQ1:O1S1EO2Q1@O2Q1=Q10Q1>Q12Q1Bf1Q1DQ19O1S1FO2S1GQ1:O2Q1@O2Q1=Q10Q1>Q1BQ1GQ1EO2Q1@O2g006GS1HQ10O1O3O3S1IO3O3Q1=Q10Q1>g006gS1Jf1Q14Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1?O1O1O1O1O1O1O1O1S1KO1O1O1O1O1O1O1O1O1S1LO2Q1@O2Q1=Q10Q1>Q1Jf1Q14Q1KO1S1MO2S1NQ1@O2S1OQ1=Q10Q1>Q1Jf1Q1@O2S1PQ1@O2Q1=Q10Q1>f1Q1@O2S1QQ1HQ10O1O3O3O3O3S1RO3i201zpB0120Q11Q10Q1>Q12f0Q19O2S1Sg007DS1TQ14Q15Q16O1O1S1UQ1:O2S1VO2Q10Q1;Q1<Q10O1Q1=Q10Q1>Q12f1Q14Q15Q15Q15g007aS1WQ16O1O1O1O1O1S1XO2Q1@O2S1YQ1=Q10Q1AQ1IO3O3Q1RO3pB0120Q11Q10Q1>f0Q1TQ1UQ19O2S1ZO2S1[Q10Q1;Q1<Q10O1Q1=Q10Q1YQ1=Q10Q1>Q1>Q1CQ1VO2Q1@O2S1\Q1=Q10Q1>Q12f0Q1:O2Q1@O2Q1=Q10Q1>Q1Bf0Q1EO2Q1@O2Q1HQ10O1O3O3O3O3Q1RO3pB0120Q11Q10Q1>Q1[Q1VO2Q10Q1;Q1<Q10O1Q1=Q10Q1YQ1=Q10Q1\Q1=Q10Q1>Q12Q1>f1Q1ZO2S1]Q1:O2Q1@O2S1^Q1=Q10Q1AQ1HQ10O1O3O3O3O3Q1RO3pB0120Q11Q10Q1Jf0Q1TQ1UQ1XO2S1_O2Q10Q1;Q1<Q10O1Q1=Q10Q1AQ1=Q10Q1\Q1=Q10Q1^Q1=Q10Q1>Q1>Q1]Q1VO2Q1@O2Q1HQ10O1O3S1`O3S1aO3O3Q1RO3pB0120Q11Q10Q1Jf0Q1ZO2Q10Q1;Q1<Q10O1Q1=Q10Q1>Q1Jf1Q1_O2Q1@O2S1bQ1=Q10Q1>Q1>f0Q1VO2Q1@O2Q1aO3O3Q1RO3pB0120Q11Q10Q1JQ1[Q1VO2Q10Q1;Q1<Q10O1Q1=Q10Q1bQ1=Q10Q1>Q1>Q1Jf1Q1ZO2Q1VO2Q1@O2Q1=Q10Q1AQ1`O3O3O3Q1RO3pB0120g008Ff0Q1MO2Q1;Q10f0Q13g008mS1cQ1MQ1Jf0Q1MO2S1dO2Q1>f0Q1MO2S1eO2O3g009JS1ff1Q1MO2S1gg00:;S1hg00:WS1if1O2Q1hQ1iQ1MO2S1jQ1hQ1iQ1>f3Q1MO2S1kO2pB1000pB1000S1lg00;5S1mf2Q1MO2S1nQ1hQ1if2O2Q1jQ1hQ1iQ1Jf4Q1MO2S1oO2pB1000pB1000S1pg00;fS1qf3Q1MO2S1rg00<GS1sQ1;Q10Q1MQ1iO3S1tO1S1uQ1;Q10f4Q13Q1cQ1MQ1oO2Q1>f4Q1MO2S1vO2O3pB1000S1wg00<`S1xf4Q1MO2S1yg00=GS1zQ1iQ1MO2S1{g00=cS1|Q1hQ1iQ1>f5Q1MO2S1}O2S1~Q1zQ1}Q1MO2O2pB1000S20g00>>S21f5Q1MO2S22Q1zQ1MQ1iO2S23Q1|Q1zQ1MQ1>f6Q1MO2S24O2Q1hQ24Q1iO2O2pB1000S25g00>eS26f6Q1MO2S27Q1tQ1;Q10Q1Jf7Q1MO2S28Q1iO3pB1000S29g00?KS2:f7Q1MO2S2;Q1tQ1;Q10Q1>f8Q1MO2S2<f8O3pB1000S2=Q1Jf8Q1MO2S2>Q10Q1>f9Q1MO2S2?Q10Q10Q10Q10Q1=g00@1S2@g00@]g00AIQ10g00B2Q10g00B[Q10g00C<Q16O1O2g00CZS2AQ10g00DCg00DbS2BO1O2O3Q2AQ10Q2BO2O3g00EAO2Q1HQ2@O1O3Q1<Q2@O1g00EmQ10g00FKS2CQ10f2O2f1Q2CQ10f3O2O4g00FiS2DQ10O1g00GGS2Eg00GkS2FQ10O1g00HVS2Gg00I5S2HQ2Hg00IUS2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2Ig00J5S2JQ2FQ10O1Q2GQ2HQ2HQ2Ig00JYS2KQ2FQ10O1Q2GQ2HQ2HQ2Ig00K=S2LQ10g00KhS2MQ10Q1MO2S2Ng00LKS2OQ2MQ10Q1iO2S2PO4g00M2S2QO7O6g00MRS2RQ2HO1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10g00N4S2SQ10Q15Q16O1O2S2TQ2Og00NWS2UQ10g00O:S2VQ10Q2NQ2SQ10Q1WQ16O1O2S2WO3Q2SQ10Q16O2S2XO3O4Q2QO7S2YO8Q2RQ2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2YQ2RQ2HO1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2XQ2OQ2UQ10Q2TQ2VQ10Q2VQ10g00O]Q10Q2WO2Q2MQ10Q1@O2S2ZO3Q2ZO3O3O4Q2QO7O8O8g00P@Q2FQ10O1Q2IO2S2[g00Pbf0f2g00QTS2\g00QnS2]g00RNS2^O2Q1;Q2]g00Rnf0f2O2Q2^O3dg00SZQ10Q1if1O3O4S2_i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126Q10Q10Q10Q1tg00T9S2`pB1000Q1;Q10f2Q13Q1cQ1Mf3O2f1O2O3S2apB1000Q2aQ1;Q10f2Q13f3Q1cQ1cg00TVS2bf4O1Q1@O2Q1@O2O2O3pB1000pB1000pB1124pB1125pB1126f0f2f;f1f7f:O5i277__arithpB2127i281rpB2128i291qpB2129i2:2H4pB212:i2;2H3pB212;i2<2H2pB212<i2=2H1pB212=i2>2H0pB212>i2?6__sat0pB212?i2@6__sat1pB212@i2A1HpB212AQ1;Q10Q1eQ13f0Q1cQ1cQ2bQ1dO1Q1@O2Q1@O2O2O3g00U3S2cQ1NQ1@Q1gQ1lQ1nQ1pQ1rQ1wQ1yQ20Q22Q25Q27Q29Q2;Q2=Q2>Q10Q2?Q10Q1HQ2@O1Q1<Q2@O1g00UTS2dQ10O1Q2DQ10O1Q2JQ2FQ10O1Q2GQ2HQ2HQ2IQ2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2ZQ2OQ2PO4Q2QO7O6Q2[Q2_pB2121pB2122pB2123Q1;Q10Q1@Q1iO3S2eQ2`pB1000f0pB2127S2fpB2128pB2129pB212;pB212<pB212=pB212>pB212ApB212?pB212@O3Q1;Q10Q1>Q1OQ1@O2Q1OO3Q11Q10Q13f2Q1cQ1cQ2bQ1Jf2Q1MO2S2gO1S2hQ1@O2S2iQ1@O2O2S2jQ10Q1;Q10Q1>Q1Jf0Q1@O2Q1@O2Q1>Q1Jf3Q1@O2Q1@O2S2kO3pB0120Q11Q10Q13Q1Jf2Q1@O2S2lQ2iO2S2mQ10Q1;Q10Q1AQ2kO3pB0120Q11Q10Q1>Q2lQ1@O2S2nQ10Q1;Q10f0Q2kO3pB0120Q2\Q10Q2nO2Q1>Q2mQ1@O2g00V2S2oQ2lQ2hQ1@O3O6Q1JQ2jQ1@O2g00VWf2Q2iQ1@Q1fQ1>Q2gQ1@O2S2pQ1@O2Q1hQ1iQ2pO2Q1hQ1iQ1@O2S2qQ1hQ1iQ1>Q1>Q1oQ1@O2S2rQ1@O2S2sO2pB1000pB1000Q1ff3Q1MO2Q1hQ1if3O2Q1jQ1~pB1000pB1000Q1mf4Q1MO2Q1hQ1if4O2Q1jQ1hQ1iQ1Jf6Q1MO2S2tO2pB1000pB1000Q1fQ1Jf5Q1MO2S2uQ1@O2Q1hQ1iQ2uO2Q2qQ1hQ1iQ1>Q28Q1@O2O2pB1000pB1000Q1qf6Q1MO2Q1uQ1;Q10f7Q13Q1cQ1MQ28O2Q1>f7Q1MO2S2vO2O3pB1000Q1xf7Q1MO2Q1{Q1|Q1hQ1iQ2<O2S2wQ1zQ2<Q1MO2O2pB1000Q21f8Q1MO2Q23Q1|Q1zQ1MQ2?O2Q1hQ2?Q1iO2O2pB1000Q26f9Q1MO2Q1tQ1;Q10Q1Jf:Q1MO2S2xQ1iO3pB1000Q2:f:Q1MO2Q1tQ1;Q10Q1>f;Q1MO2f;O3pB1000Q1Jf;Q1MO2Q10Q1>f<Q1MO2S2yQ10Q1qf1Q1@O2Q1sQ2eO1S2zQ1;Q10f2Q13Q1cQ1@Q2lO2Q1>f2Q1@O2S2{O2O3pB1000Q1xf2Q1@O2Q1zQ1iQ1@O2S2|Q1|Q1hQ1iQ1>f3Q1@O2S2}O2Q1zQ2}Q1@O2O2pB1000Q21f3Q1@O2Q1zQ1@Q1iO2S2~Q1|Q1zQ1@Q1>f4Q1@O2S30O2Q1hQ30Q1iO2O2pB1000Q26f4Q1@O2Q2eQ1;Q10Q1Jf5Q1@O2S31Q1iO3pB1000Q2:f5Q1@O2Q2eQ1;Q10Q1>f6Q1@O2S32f6O3pB1000Q1Jf6Q1@O2Q10Q1>f7Q1@O2Q10Q1qf0Q1@O2Q2zQ1;Q10f1Q13Q1cQ1@Q1PO2Q1QO2O3pB1000Q1xf1Q1@O2Q2|Q1|Q1hQ1iQ2{O2Q1zQ2{Q1@O2O2pB1000Q21f2Q1@O2Q2~Q1|Q1zQ1@Q2}O2Q1hQ2}Q1iO2O2pB1000Q26f3Q1@O2Q2eQ1;Q10Q1Jf4Q1@O2S33Q1iO3pB1000Q2:f4Q1@O2Q2eQ1;Q10Q1>f5Q1@O2S34f5O3pB1000Q31Q10Q32Q10Q2fi2B2r1pB212Bi2C2q1pB212Ci2D3H13pB212Di2E3H12pB212Ei2F3H11pB212Fi2G3H10pB212Gi2H2H9pB212Hi2I2r0pB212Ii2J2q0pB212Ji2K2H8pB212Ki2L2H7pB212Li2M2H6pB212Mi2N2H5pB212NpB212:pB2128pB2129pB212;pB212<pB212=pB212>pB212Ai2O6__sat3pB212Oi2P6__sat4pB212Pi2Q6__sat5pB212Qi2R6__sat6pB212RO4O6Q1>f2Q1MO2S35f1O6Q1;Q10Q1>Q1JQ35Q1@O2Q1@O2Q2nO3Q11Q10Q1>Q1kQ1@O2S36Q10Q1;Q10f0Q30O3pB0120S37Q11Q10Q13f3Q1cQ1cQ2bQ1Jf3Q1MO2O1Q1@O2S38Q1@O2O2S39Q10Q1;Q10Q1AQ30O3pB0120Q11Q10Q2}Q37Q2\Q10Q2}O2Q1>Q39Q1@O2Q2of3Q38Q1@O3O6Q1kf2O6Q1>Q36Q1@O2S3:Q2cQ1kQ1@Q1fQ1JQ1kQ1@O2S3;Q1@O2Q1hQ1iQ3;O2Q2qQ1hQ1iQ1>Q1JQ1}Q1@O2Q1@O2S3<O2pB1000pB1000Q1fQ2rQ1@O2Q1hQ1iQ2rO2Q2qQ1hQ1iQ1>Q1>Q2tQ1@O2Q1@O2O2pB1000pB1000Q1ff5Q1MO2Q1hQ1if5O2Q1jQ1hQ1iQ2vO2pB1000pB1000Q1mf6Q1@O2Q1hQ1if6O2Q2qQ1hQ1iQ1Jf8Q1@O2S3=O2pB1000pB1000Q1mf7Q1MO2Q1hQ1if7O2Q1jQ1hQ1iQ1Jf9Q1MO2O2pB1000pB1000Q1mQ2<Q1@O2Q2wQ2qQ1hQ1iQ1JQ1>f:Q1MO2Q1@O2O2pB1000pB1000Q1fQ1Jf9Q1@O2S3>Q1@O2Q1hQ1iQ3>O2Q2qQ1hQ1iQ1>Q1Jf;Q1@O2S3?Q1@O2O2pB1000pB1000Q1fQ2xQ1@O2Q1hQ1iQ2xO2Q2qQ1hQ1iQ1>Q1Jf<Q1MO2S3@Q1@O2O2pB1000pB1000Q1qf;Q1MO2Q1uQ1;Q10f<Q13Q1cQ1MQ3@O2Q2yO2O3pB1000Q1xf<Q1MO2Q1{Q1|Q1hQ1iQ1>f=Q1MO2S3AO2Q1zQ3AQ1MO2O2pB1000Q21f=Q1MO2Q23Q1|Q1zQ1MQ1>f>Q1MO2S3BO2Q1hQ3BQ1iO2O2pB1000Q26f>Q1MO2Q1tQ1;Q10Q1Jf?Q1MO2Q1iO3pB1000Q2:f?Q1MO2Q1tQ1;Q10Q1>f@Q1MO2f@O3pB1000Q1Jf@Q1MO2Q10Q1>fAQ1MO2Q10Q1qfBQ1@O2Q2zQ1;Q10fCQ13Q1cQ1@Q1JfCQ1@O2S3CO2Q1>fCQ1@O2O2O3pB1000Q1xfCQ1@O2Q2|Q1|Q1hQ1iQ1>fDQ1@O2S3DO2Q1zQ3DQ1@O2O2pB1000Q21fDQ1@O2Q2~Q1|Q1zQ1@Q1>fEQ1@O2S3EO2Q1hQ3EQ1iO2O2pB1000Q26fEQ1@O2Q2eQ1;Q10Q1JfFQ1@O2Q1iO3pB1000Q2:fFQ1@O2Q2eQ1;Q10Q1>fGQ1@O2S3FfGO3pB1000Q1JfGQ1@O2S3GQ10Q1>fHQ1@O2S3HQ10Q1qf7Q1@O2S3IQ2zQ1;Q10f8Q13Q1cQ1@Q3=O2Q1>f8Q1@O2O2O3pB1000S3JQ1xf8Q1@O2S3KQ2|Q1|Q1hQ1iQ1>f9Q1@O2S3LO2Q1zQ3LQ1@O2O2pB1000S3MQ21f9Q1@O2S3NQ2~Q1|Q1zQ1@Q1>f:Q1@O2S3OO2Q1hQ3OQ1iO2O2pB1000S3PQ26f:Q1@O2S3QQ2eQ1;Q10Q3?Q1iO3pB1000S3RQ2:f;Q1@O2S3SQ2eQ1;Q10Q1>f<Q1@O2f<O3pB1000S3TQ1Jf<Q1@O2S3UQ10Q1>f=Q1@O2S3VQ10Q1qf?Q1@O2S3WQ2zQ1;Q10f@Q13Q1cQ1@Q1Jf@Q1@O2O2Q1>f@Q1@O2O2O3pB1000S3XQ1xf@Q1@O2S3YQ2|Q1|Q1hQ1iQ1>fAQ1@O2S3ZO2Q1zQ3ZQ1@O2O2pB1000S3[Q21fAQ1@O2S3\Q2~Q1|Q1zQ1@Q1>fBQ1@O2S3]O2Q1hQ3]Q1iO2O2pB1000S3^Q26fBQ1@O2S3_Q2eQ1;Q10Q3CQ1iO3pB1000S3`Q2:fCQ1@O2S3aQ2eQ1;Q10Q3DfDO3pB1000S3bQ1JfDQ1@O2S3cQ10Q3EQ10Q3WQ3XQ3YQ3[Q3\Q3^Q3_Q3`Q3aQ3bQ3cQ10Q3EQ10Q3IQ3JQ3KQ3MQ3NQ3PQ3QQ3RQ3SQ3TQ3UQ10Q3VQ10Q1qfFQ1@O2Q2zQ1;Q10fGQ13Q1cQ1@Q3GO2Q3FO2O3pB1000Q1xfGQ1@O2Q2|Q1|Q1hQ1iQ3HO2Q1zQ3HQ1@O2O2pB1000Q21fHQ1@O2Q2~Q1|Q1zQ1@Q1>fIQ1@O2S3dO2Q1hQ3dQ1iO2O2pB1000Q26fIQ1@O2Q2eQ1;Q10Q1JfJQ1@O2Q1iO3pB1000Q2:fJQ1@O2Q2eQ1;Q10Q1>fKQ1@O2fKO3pB1000Q1JfKQ1@O2Q10Q1>fLQ1@O2Q10Q2fi2S2r5pB212Si2T2q5pB212Ti2U3H33pB212Ui2V3H32pB212Vi2W3H31pB212Wi2X3H30pB212Xi2Y3H29pB212Yi2Z2r4pB212Zi2[2q4pB212[i2\3H28pB212\i2]3H27pB212]i2^3H26pB212^i2_3H25pB212_i2`3H24pB212`i2a2r3pB212ai2b2q3pB212bi2c3H23pB212ci2d3H22pB212di2e3H21pB212ei2f3H20pB212fi2g3H19pB212gi2h2r2pB212hi2i2q2pB212ii2j3H18pB212ji2k3H17pB212ki2l3H16pB212li2m3H15pB212mi2n3H14pB212npB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212:pB2128pB2129pB212;pB212<pB212=pB212>pB212ApB212PpB212QpB212Ri2o6__sat7pB212oi2p6__sat8pB212pi2q6__sat9pB212qi2r7__sat10pB212ri2s7__sat11pB212sO3O6Q1;Q10Q3:Q2}O3Q11Q10Q2rQ10Q1;Q1<Q10O1Q1=Q10Q1>Q1Jf5Q1LO2Q1@O2S3eQ1=Q10f0Q1=Q10Q3<Q1=Q10Q1>Q1>Q1}Q1@O2Q1@O2Q1HQ10O1O3S3fO3O3O3Q1=Q10Q3eQ1=Q10Q1>Q2uQ1@O2S3gQ1=Q10Q1>Q31Q1@O2S3hQ1=Q10Q34Q1HQ10O1O3O3O3O3S3iO3pB0120Q11Q10Q1>Q33Q1@O2S3jQ10Q1;Q1<Q10O1Q1=Q10Q3eQ1=Q10Q3gQ1=Q10f0Q3fO3O3O3Q3iO3pB0120Q11Q10Q30Q10Q1;Q1<Q10O1Q1=Q10Q3eQ1=Q10Q3gQ1=Q10Q3hQ1=Q10f0Q1HQ10O1O3O3O3O3Q3iO3pB0120Q2\Q1<Q10O1Q1=Q10Q1>Q1Jf4Q1LO2Q1@O2Q1=Q10Q2rQ1=Q10Q3jQ1=Q10Q30Q1HQ10O1O3O3O3O3O2Q1>Q1>Q1vQ1@O2Q1@O2f0O6Q1>Q1JQ1vQ1@O2Q1@O2f1O6Q2sf2O6i2t2E4pB212ti2u2E3pB212ui2v2E2pB212vi2w1EpB212wQ12Q1[Q1:O2g00W8S3kQ1[Q1:Q1HQ2@O1Q1<Q2@O1Q2dQ10O1Q2DQ10O1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2Pg00WaS3lQ2MQ10Q1:O2O4Q2QO7Q2[Q2_pB2121pB2122pB2123Q1hQ1iQ1:O2f0pB2127S3mO3O6Q1SQ3kf0Q19Q1HQ2@O1Q1<Q2@O1Q2dQ10O1Q2DQ10O1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2PQ3lQ2MQ10Q19O2O4Q2QO7Q2[Q2_pB2121pB2122pB2123Q1hQ1iQ19O2f0pB2127S3nO3O6Q12f0Q1XO2Q3kf0Q1XQ1HQ2@O1Q1<Q2@O1Q2dQ10O1Q2DQ10O1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2PQ3lQ2MQ10Q1XO2O4Q2QO7Q2[Q2_pB2121pB2122pB2123Q1hQ1iQ1XO2f0pB2127O3O6Q1BQ1[Q1EO2g00XHS3oQ1[Q1:Q3mO3O6Q1Bf0Q1FO2Q3of0Q19Q3nO3O6Q1BQ1SQ1EO2Q3oQ1SQ1:Q3mO3O6Q12Q1SQ1:O2S3pg00Xkf0Q19Q1:Q3mO4O6Q1;Q1<Q10O1Q1=Q10g00YRS3qQ3pO1Q1=Q10Q3qQ1BQ1SQ14Q1WQ1WQ1WQ1WQ1WQ1WQ1WQ16O1O1O1O1O1O1O1S3rO1S3sO2O1Q1=Q10Q3qQ12Q1Bf0Q14Q1WQ1WQ1WQ1WQ1WQ1WQ1WQ1WQ3rO1O1O1O1O1O1O1O1O1O2S3tQ1:O2O1Q1=Q10Q3qQ1BQ3tQ3sO2O1Q1HQ10O1O3O3O3O3g00Zhf0O1O3ei2x2adpB012xo").
Qed.

Lemma zr_bound_lo : forall n, 0 <= n -> 13 <= zr_deflate_bound 15 n.
Proof.
  intros n Hn.
  unfold zr_deflate_bound.
  change (zr_wraplen 15) with 6.
  pose proof (proj2 (Z.shiftr_nonneg n 12) Hn).
  pose proof (proj2 (Z.shiftr_nonneg n 14) Hn).
  pose proof (proj2 (Z.shiftr_nonneg n 25) Hn).
  lia.
Qed.

(* ==========================================================================
   4.  The face, modulo the seams.
   ========================================================================== *)

Theorem emitter_face_modulo :
  ZR_BoundSeam -> ZR_ThreadSeam ->
  ZRepro_Emitter_default_zlib.
Proof.
  intros HBS HTS x HIx.
  destruct HIx as (Hx & Hcap).
  destruct (emitter_shell_pack x Hx) as (g & sd & bs & s' & evs & P).
  destruct (HBS x g sd bs s' evs Hx Hcap P) as (Hfd & Havo4).
  destruct (HTS x g sd bs s' evs Hx P) as (HSpan & HDyn).
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HO & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile2 & HTIsd & HTIs' & HTIevs & Hmd).
  destruct (Hcond Hfd Havo4) as (body & Eout' & Elenb & Ezr).
  (* the walk ended in the final-block branch *)
  destruct Hout as [HL | HR].
  2: { destruct HR as (Ebs & _ & _). rewrite Hfd in Ebs. discriminate Ebs. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & HT & Ein' & Edone & HK
                  & Hti & _).
  set (ad := zs_adler (d_strm s')).
  exists ([120; 156] ++ body
          ++ [u8 (Z.shiftr (Z.shiftr ad 16) 8);
              u8 (Z.land (Z.shiftr ad 16) 255);
              u8 (Z.shiftr (Z.land ad 65535) 8);
              u8 (Z.land (Z.land ad 65535) 255)]).
  split; [exact Ezr|].
  split.
  { (* the size bound *)
    rewrite !zlen_app.
    change (zlen [120; 156]) with 2.
    match goal with
    | |- context [zlen [?a; ?b; ?c; ?d]] =>
        change (zlen [a; b; c; d]) with 4
    end.
    pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)).
    lia. }
  split.
  { (* every emitted byte is in range *)
    assert (Hout' : Forall (fun b => 0 <= b < 256) (zs_out (d_strm s'))).
    { destruct (evchain_out_bytes _ _ _ _ _ _ _ HC
                  ltac:(unfold BwBytes; rewrite Hbwsd; constructor)
                  ltac:(rewrite Houtsd; apply Forall_forall;
                        intros v Hv; cbn in Hv;
                        destruct Hv as [<-|[<-|[]]]; lia))
        as (HoutS & _).
      exact HoutS. }
    rewrite Eout' in Hout'.
    apply Forall_app in Hout'. destruct Hout' as (Hhd & Hbody).
    apply Forall_app. split; [exact Hhd|].
    apply Forall_app. split; [exact Hbody|].
    apply Forall_forall. intros v Hv. cbn in Hv.
    destruct Hv as [<-|[<-|[<-|[<-|[]]]]]; apply u8_range. }
  (* the frame *)
  unfold ZR_FramedZlib.
  exists 120, 156, body, ad.
  split.
  { (* ZlibFramed *)
    unfold ZlibFramed.
    rewrite <- (trailer_bytes_be32 ad).
    reflexivity. }
  split.
  { (* ZlibHeaderOk; clause 4 (FDICT clear) is 156&32 = 0 *)
    unfold ZlibHeaderOk.
    split; [reflexivity|].
    split; [change (Z.shiftr (u8 120) 4) with 7; lia|].
    split; reflexivity. }
  split.
  { (* BodyDecodesTo *)
    rewrite Ee in HO, HC, HSpan, HDyn.
    exact (proj1 (body_decodes g 1 x sd s' evs0 evf body [120; 156]
             ltac:(rewrite Hlvl; lia) Hx HO HC
             Houtsd Hbwsd Hbvsd Hbufsd
             ltac:(rewrite Havosd;
                   pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)); lia)
             H0s Hl1 ltac:(rewrite <- Ee; exact HT) Edone Eout'
             ltac:(lia)
             HSpan HDyn)). }
  (* TrailerMatchesPayload *)
  unfold TrailerMatchesPayload, adler_init, ad.
  destruct HK as (HK1 & _).
  rewrite (HK1 eq_refl), Edone.
  reflexivity.
Qed.

Print Assumptions emitter_face_modulo.


Definition ZR_SpanSeam : Prop :=
  forall x g sd bs s' evs,
    Forall (fun b => 0 <= b < 256) x ->
    ZR_ShellPack x g sd bs s' evs ->
    Forall ZR_SpanGuard evs.

Definition ZR_StaleSeam : Prop :=
  forall x g sd bs s' evs,
    Forall (fun b => 0 <= b < 256) x ->
    ZR_ShellPack x g sd bs s' evs ->
    Forall (fun ev => ZR_BlfAll (d_ts (fe_s ev))) evs.

Theorem threadseam_from_residuals :
  ZR_SpanSeam -> ZR_StaleSeam -> ZR_ThreadSeam.
Proof.
  intros HS HR x g sd bs s' evs Hx P.
  split; [exact (HS x g sd bs s' evs Hx P)|].
  pose proof (HR x g sd bs s' evs Hx P) as HRes.
  assert (HTIevs : Forall (fun ev => ZRTreeInv (d_ts (fe_s ev))) evs).
  { destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HT & _).
    eapply Forall_impl; [|exact HT].
    intros ev0 HE. exact (proj1 HE). }
  clear P.
  induction evs as [|ev evs IH]; [constructor|].
  inversion HRes as [|? ? HRh HRt]; subst.
  inversion HTIevs as [|? ? HTh HTt]; subst.
  constructor.
  - apply treeinv_dynentry; [exact HTh | exact HRh | apply maxcd_all].
  - apply IH; [exact HRt | exact HTt].
Qed.

Theorem emitter_face_modulo3 :
  ZR_BoundSeam -> ZR_SpanSeam -> ZR_StaleSeam ->
  ZRepro_Emitter_default_zlib.
Proof.
  intros HB HS HR.
  apply emitter_face_modulo; [exact HB|].
  apply threadseam_from_residuals; [exact HS | exact HR].
Qed.

Print Assumptions emitter_face_modulo3.

(* ==========================================================================
   6.  The body slice is consumed to within ONE byte.

   [ZR_FramedZlib] (stated in ZRepro.v) carries the remainder-DISCARDING
   [BodyDecodesTo]; the pump's tail reads need the leftover bounded.  The
   Z_FINISH windup pads by [bw_pad] (< 8 bits) and nothing follows it, so
   the decode leftover of the body slice is exactly that pad —
   [IsValidStreamFor] (DeflateSpec §11).  Same run, same seams; a SIBLING
   theorem because the [ZR_FramedZlib] frame cannot carry the extra conjunct.
   ========================================================================== *)

Definition ZR_BodyValidZlib : Prop :=
  forall x, ZR_Input x ->
    exists enc b0 b1 body ad,
      zr_deflate ZR_DEFAULT_LEVEL 15 x = Some enc
      /\ ZlibFramed enc b0 b1 body ad
      /\ Forall (fun b => 0 <= b < 256) body
      /\ IsValidStreamFor body x.

Theorem bodyvalid_modulo :
  ZR_BoundSeam -> ZR_ThreadSeam ->
  ZR_BodyValidZlib.
Proof.
  intros HBS HTS x HIx.
  destruct HIx as (Hx & Hcap).
  destruct (emitter_shell_pack x Hx) as (g & sd & bs & s' & evs & P).
  destruct (HBS x g sd bs s' evs Hx Hcap P) as (Hfd & Havo4).
  destruct (HTS x g sd bs s' evs Hx P) as (HSpan & HDyn).
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HO & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile2 & HTIsd & HTIs' & HTIevs & Hmd).
  destruct (Hcond Hfd Havo4) as (body & Eout' & Elenb & Ezr).
  destruct Hout as [HL | HR].
  2:{ destruct HR as (Ebs & _ & _). rewrite Hfd in Ebs. discriminate Ebs. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & HT & Ein' & Edone & HK
                  & Hti & _).
  set (ad := zs_adler (d_strm s')).
  exists ([120; 156] ++ body
          ++ [u8 (Z.shiftr (Z.shiftr ad 16) 8);
              u8 (Z.land (Z.shiftr ad 16) 255);
              u8 (Z.shiftr (Z.land ad 65535) 8);
              u8 (Z.land (Z.land ad 65535) 255)]),
         120, 156, body, ad.
  split; [exact Ezr|].
  split.
  { unfold ZlibFramed.
    rewrite <- (trailer_bytes_be32 ad).
    reflexivity. }
  split.
  { (* the body bytes are in range, from the chain *)
    assert (Hout' : Forall (fun b => 0 <= b < 256) (zs_out (d_strm s'))).
    { destruct (evchain_out_bytes _ _ _ _ _ _ _ HC
                  ltac:(unfold BwBytes; rewrite Hbwsd; constructor)
                  ltac:(rewrite Houtsd; apply Forall_forall;
                        intros v Hv; cbn in Hv;
                        destruct Hv as [<-|[<-|[]]]; lia))
        as (HoutS & _).
      exact HoutS. }
    rewrite Eout' in Hout'.
    apply Forall_app in Hout'. destruct Hout' as (_ & Hbody).
    exact Hbody. }
  rewrite Ee in HO, HC, HSpan, HDyn.
  exact (proj1 (proj2 (body_decodes g 1 x sd s' evs0 evf body [120; 156]
           ltac:(rewrite Hlvl; lia) Hx HO HC
           Houtsd Hbwsd Hbvsd Hbufsd
           ltac:(rewrite Havosd;
                 pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)); lia)
           H0s Hl1 ltac:(rewrite <- Ee; exact HT) Edone Eout'
           ltac:(lia)
           HSpan HDyn))).
Qed.

Theorem bodyvalid_modulo3 :
  ZR_BoundSeam -> ZR_SpanSeam -> ZR_StaleSeam ->
  ZR_BodyValidZlib.
Proof.
  intros HB HS HR.
  apply bodyvalid_modulo; [exact HB|].
  apply threadseam_from_residuals; [exact HS | exact HR].
Qed.

Print Assumptions bodyvalid_modulo3.

(* ==========================================================================
   7.  GAP7 strict decode: the body slice passes the MACHINE-accept
   guards at every dynamic header, modulo the two named statements
   (the characterization bridge + the ENOUGH residue).
   ========================================================================== *)

Definition ZR_BodyStrictZlib : Prop :=
  forall x, ZR_Input x ->
    exists enc b0 b1 body ad,
      zr_deflate ZR_DEFAULT_LEVEL 15 x = Some enc
      /\ ZlibFramed enc b0 b1 body ad
      /\ Forall (fun b => 0 <= b < 256) body
      /\ (exists rem, dec_stream_from_strict (bytes_bits body) []
                      = Some (x, rem)
                   /\ (length rem < 8)%nat).

Theorem bodystrict_modulo :
  build_accepts_of_kraft_STMT -> EnoughFits_STMT ->
  ZR_BoundSeam -> ZR_ThreadSeam ->
  ZR_BodyStrictZlib.
Proof.
  intros HBK EFR HBS HTS x HIx.
  destruct HIx as (Hx & Hcap).
  destruct (emitter_shell_pack x Hx) as (g & sd & bs & s' & evs & P).
  destruct (HBS x g sd bs s' evs Hx Hcap P) as (Hfd & Havo4).
  destruct (HTS x g sd bs s' evs Hx P) as (HSpan & HDyn).
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HO & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile2 & HTIsd & HTIs' & HTIevs & Hmd).
  destruct (Hcond Hfd Havo4) as (body & Eout' & Elenb & Ezr).
  destruct Hout as [HL | HR].
  2:{ destruct HR as (Ebs & _ & _). rewrite Hfd in Ebs. discriminate Ebs. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & HT & Ein' & Edone & HK
                  & Hti & _).
  set (ad := zs_adler (d_strm s')).
  exists ([120; 156] ++ body
          ++ [u8 (Z.shiftr (Z.shiftr ad 16) 8);
              u8 (Z.land (Z.shiftr ad 16) 255);
              u8 (Z.shiftr (Z.land ad 65535) 8);
              u8 (Z.land (Z.land ad 65535) 255)]),
         120, 156, body, ad.
  split; [exact Ezr|].
  split.
  { unfold ZlibFramed.
    rewrite <- (trailer_bytes_be32 ad).
    reflexivity. }
  split.
  { (* the body bytes are in range, from the chain *)
    assert (Hout' : Forall (fun b => 0 <= b < 256) (zs_out (d_strm s'))).
    { destruct (evchain_out_bytes _ _ _ _ _ _ _ HC
                  ltac:(unfold BwBytes; rewrite Hbwsd; constructor)
                  ltac:(rewrite Houtsd; apply Forall_forall;
                        intros v Hv; cbn in Hv;
                        destruct Hv as [<-|[<-|[]]]; lia))
        as (HoutS & _).
      exact HoutS. }
    rewrite Eout' in Hout'.
    apply Forall_app in Hout'. destruct Hout' as (_ & Hbody).
    exact Hbody. }
  rewrite Ee in HO, HC, HSpan, HDyn.
  exact (proj2 (proj2 (body_decodes g 1 x sd s' evs0 evf body [120; 156]
           ltac:(rewrite Hlvl; lia) Hx HO HC
           Houtsd Hbwsd Hbvsd Hbufsd
           ltac:(rewrite Havosd;
                 pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)); lia)
           H0s Hl1 ltac:(rewrite <- Ee; exact HT) Edone Eout'
           ltac:(lia)
           HSpan HDyn)) HBK EFR).
Qed.

Theorem bodystrict_modulo3 :
  build_accepts_of_kraft_STMT -> EnoughFits_STMT ->
  ZR_BoundSeam -> ZR_SpanSeam -> ZR_StaleSeam ->
  ZR_BodyStrictZlib.
Proof.
  intros HBK EFR HB HS HR.
  apply (bodystrict_modulo HBK EFR); [exact HB|].
  apply threadseam_from_residuals; [exact HS | exact HR].
Qed.

Print Assumptions bodystrict_modulo3.
