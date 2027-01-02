(* SPDX-License-Identifier: MIT *)
(** * ZReproG6A — the bound fit, part A: the bit ledger.

    The ZReproG6*.v files are
    the deflateBound-fit face at the level>=1 configs.

    This file is the CURRENCY layer:
      * [zbits]    — bit length of the writer's abstract stream;
      * [ceil8]    — the byte-ceiling potential.  The amortized per-block
                     bound ("one flush adds at most [8*span + 40] bits of
                     potential") is stated in [ceil8] because the stored
                     arm byte-aligns before its LEN/NLEN words and the
                     final windup pads to a byte: the ceiling absorbs
                     both pads without per-position case analysis;
      * [tot_bits] — drained output bytes + writer bits: the quantity
                     [flush_pending] conserves EXACTLY (a truncated drain
                     just redistributes bits between the two summands);
      * the per-primitive length equations.

    WHY THERE ARE NO VALUE PREMISES: both branches of [bw_send_bits]
    extend the stream by exactly [length] bits whatever the value sent,
    and the register width stays inside [0, Buf_size] whenever the sent
    width is.  The length layer therefore threads only [bwv] (the width
    window — [bw_wf] minus its value clause), so the accounting walks in
    ZReproG6B/C never owe a code-range or Kraft fact.  The decode side
    (the block files G3Block, G3Static, G3Stored, G3DynB and G3Event) carries [bw_wf]; [bwv_of_wf] is the bridge.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ZReproL0.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproG6A () := "I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3mulK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1ZDmul_le_mono_nonneg_lK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z=mod_pos_boundK46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7div_modC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z?mul_add_distr_lC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A5ceil8I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate3DSt00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A3bwvC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A3zbwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6d_strmC47Corelib4Init5Logic8eq_ind_rI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_flushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate4d_tsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6set_bwC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8ZReproL0<ts_bw_set_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees=tr_flush_bitsC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A;zbits_flushC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A5zbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_validC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk4zlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6zs_outC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7setD_tsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate9setD_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate8setZ_outC47Corelib4Init9Datatypes3appC47Corelib5Lists7ListDef6firstnC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=setZ_availoutC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=setZ_totaloutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_totaloutK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW01C47Corelib5Lists7ListDef5skipnC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5zs_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate7zs_doneI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate3LSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate4d_lsI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate5d_cfgC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6d_wrapC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8ZReproL0;zlen_nonnegC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8Buf_sizeC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init5Logic3and01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8ZReproL08zlen_nilC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A>g6_zlen_firstnC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A=g6_zlen_skipnC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A9zbits_eqnC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A;g6_zlen_appC47Corelib4Init5Logic6eq_symC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=flush_pendingC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A8tot_bits".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  zlen glue (list-level; tiny, local to keep the import cone lean).
   ========================================================================== *)

Lemma g6_zlen_app : forall (l1 l2 : list Z),
  zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros l1 l2. unfold zlen. rewrite length_app. lia. Qed.

Lemma g6_zlen_firstn : forall n (l : list Z),
  0 <= n <= zlen l -> zlen (firstn (Z.to_nat n) l) = n.
Proof.
  intros n l Hn. unfold zlen in *. rewrite length_firstn. lia.
Qed.

Lemma g6_zlen_skipn : forall n (l : list Z),
  0 <= n <= zlen l -> zlen (skipn (Z.to_nat n) l) = zlen l - n.
Proof.
  intros n l Hn. unfold zlen in *. rewrite length_skipn. lia.
Qed.

Lemma g6_zlen1 : forall a : Z, zlen [a] = 1.
Proof. reflexivity. Qed.

Lemma g6_zlen2 : forall a b : Z, zlen [a; b] = 2.
Proof. reflexivity. Qed.

(* ==========================================================================
   2.  ceil8 — the byte-ceiling potential.
   ========================================================================== *)

Definition ceil8 (n : Z) : Z := 8 * ((n + 7) / 8).

Lemma ceil8_ge : forall n, n <= ceil8 n.
Proof.
  intro n. unfold ceil8.
  pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)) as Hm.
  pose proof (Z.div_mod (n + 7) 8 ltac:(lia)) as He. lia.
Qed.

Lemma ceil8_lt : forall n, ceil8 n < n + 8.
Proof.
  intro n. unfold ceil8.
  pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)) as Hm.
  pose proof (Z.div_mod (n + 7) 8 ltac:(lia)) as He. lia.
Qed.

Lemma ceil8_mono : forall a b, a <= b -> ceil8 a <= ceil8 b.
Proof.
  intros a b Hab. unfold ceil8.
  apply Z.mul_le_mono_nonneg_l; [lia|].
  apply Z.div_le_mono; lia.
Qed.

Lemma ceil8_add_mul : forall n k, ceil8 (n + 8 * k) = ceil8 n + 8 * k.
Proof.
  intros n k. unfold ceil8.
  replace (n + 8 * k + 7) with (n + 7 + k * 8) by ring.
  rewrite Z.div_add by lia. ring.
Qed.

Lemma ceil8_aligned : forall n, n mod 8 = 0 -> ceil8 n = n.
Proof.
  intros n H. unfold ceil8.
  rewrite (Z.div_mod n 8) at 2 by lia. rewrite H.
  replace (n + 7) with (8 * (n / 8) + (n mod 8 + 7)) by lia.
  rewrite H.
  replace (8 * (n / 8) + (0 + 7)) with (n / 8 * 8 + 7) by ring.
  rewrite Z.div_add_l by lia.
  replace (7 / 8) with 0 by reflexivity. ring.
Qed.

Lemma ceil8_mod : forall n, (ceil8 n) mod 8 = 0.
Proof.
  intro n. unfold ceil8. rewrite Z.mul_comm. apply Z_mod_mult.
Qed.

Lemma ceil8_nonneg : forall n, 0 <= n -> 0 <= ceil8 n.
Proof. intros n Hn. pose proof (ceil8_ge n). lia. Qed.

(** The huffman-arm step: adding [k] bits moves the ceiling by at most
    [ceil8 k]. *)
Lemma ceil8_add_le : forall n k, 0 <= k -> ceil8 (n + k) <= ceil8 n + ceil8 k.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproG6A ()) [] "p%1p%2p%3p'2g0000S10Q10g000NS11g000jS12f0O2S13g001HQ10g001dS14g002AS15g002_S16Q16Q16g003DS17O1O1S18O1O1S19g003iS1:g004FS1;Q1:f2Q15g004cS1<Q1<Q17O1O1O1S1=O2S1>Q19O2S1?Q1;Q1:f1Q1=O2Q19O2S1@O2S1AO2Q10Q11Q14Q19Q1;Q1:Q1:f3f2O2Q1=O2Q19O2O2f0O2i201zpB0120g005HQ1;Q1:Q1:f2f1O2S1BQ1=O2Q19O2Q1AQ19g0066S1Cg006VS1DO1g007BS1EQ1DO1g007bS1FQ10O1g008@S1GQ10O1g008^S1Hg009BS1IQ10O1g009mS1Jg00:LS1KQ1Kg00:lS1Lg00;LS1MQ10g00<7S1NQ10Q12O2S1Og00<ZS1PQ1NQ10Q19O2S1QO4g00=AS1RO7g00=aQ1IQ10O1Q1LO2S1Sg00>Cf0f2g00?5g00?OS1Tg00?oS1UO2g00@OS1VQ1Tg00@if0f2O2Q1UO3dg00AUQ10Q12f1O3O4S1Wi214__ffpB2121i228__varmappB2122i235__witpB2123Q11Q12Q19O2S1Xf0i247__arithpB2124g00B4S1YQ1>Q19Q1CQ1DO1Q1EQ1DO1Q1FQ10O1Q1GQ10O1Q1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10Q1Og00B[S1ZQ1QO4Q1RO7S1[Q1SQ1WpB2121pB2122pB2123g00CBS1\Q12Q19O2S1]f0pB2124S1^O3g00C^S1_Q11Q12g00D9S1`Q1>Q19O2S1aO2Q1\Q1aQ19O2O2g00DYS1bQ1:f3Q1=O2S1cQ19g00E:S1dQ1cQ19O2Q11Q12Q1cO2Q1XQ11Q12Q1`Q1:f5Q1=O2S1eQ19O2S1fO2pB1000pB1000Q1bQ1:f4Q1=O2S1gQ19O2g00EkQ1VQ10Q19Q12O3S1hO1S1iQ1VQ10Q1eQ1:Q14Q19Q1;Q1eQ19O2S1jO2Q1fO2O3pB1000Q1YQ1eQ19O2Q1]Q1_Q11Q12Q1`Q1:f6Q1=O2S1kQ19O2S1lO2S1mQ1\Q1lQ19O2O2pB1000g00FDS1nQ1kQ19O2Q1\Q19Q12O2S1oQ1_Q1\Q19Q1`Q1:f7Q1=O2S1pQ19O2S1qO2Q11Q1qQ12O2O2pB1000g00FkS1rQ1pQ19O2Q1hQ1VQ10Q1;Q1:f8Q1=O2S1sQ19O2Q12O3pB1000g00GQS1tQ1sQ19O2Q1hQ1VQ10Q1`Q1:f9Q1=O2S1uQ19O2S1vQ1uO3pB1000Q1;Q1uQ19O2S1wQ10Q1`Q1:f:Q1=O2S1xQ19O2S1yQ10Q1_Q13Q1\f0Q19O2S1zQ1if8Q11Q12f2O2S1{Q1\f3Q19O2S1|Q1CQ1DO1Q1EQ1DO1Q1FQ10O1Q1GQ10O1g00H7Q1IQ10O1Q1JQ1KQ1KQ1LQ1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10Q1Qg00H[S1}Q1OO4Q1RO7O6S1~Q1SQ1WpB2121pB2122pB2123Q1hg00IBpB1000S20f0pB2124S21i252H5pB0125i261HpB0126f1f0O2n2001000000121000000i271rpB2127i281qpB2128i292H4pB2129i2:2H3pB212:i2;2H2pB212;i2<2H1pB212<i2=2H0pB212=i2>6__sat0pB212>O3Q1VQ10Q1cQ1:Q14Q19Q1;Q1cQ19O2O2Q1`Q1cQ19O2S22O2O3Q1YQ1cQ19Q1dQ1gQ19O2Q11Q12Q1gO2Q1XQ1mpB1000pB1000g00I_S23Q1eQ19O2Q11Q12Q1eO2S24Q1XQ11Q12Q1;Q1pQ19O2S25O2pB1000pB1000Q1bQ1kQ19O2Q1iQ1VQ10Q1pQ1:Q14Q19Q25O2Q1qO2O3pB1000Q1YQ1pQ19O2Q1]Q1_Q11Q12Q1`Q1sQ19O2S26O2S27Q1\Q26Q19O2O2pB1000Q1nQ1sQ19O2Q1oQ1_Q1\Q19Q1vO2Q11Q1vQ12O2O2pB1000Q1rQ1uQ19O2Q1hQ1VQ10Q1;Q1xQ19O2S28Q12O3pB1000Q1tQ1xQ19O2Q1hQ1VQ10Q1`Q1:f;Q1=O2S29Q19O2S2:Q29O3pB1000Q1;Q29Q19O2S2;Q10Q1`Q1:f<Q1=O2S2<Q19O2S2=Q10Q1_Q13Q1zQ1]f:Q1{Q1|Q1^i2?2H6pB012?pB0126f1f0O2n2001000000121000000pB2127pB2128pB2125pB2129pB212:pB212;pB212<i2@6__sat1pB212@i2A6__sat2pB212AO3Q1_Q11Q12Q22O2Q1\Q22Q19O2O2Q1bQ1gQ19Q1dQ1eQ19O2S2>Q24Q1XQ11Q12Q1qO2pB1000pB1000S2?Q2>Q2?Q23Q1pQ19O2S2@Q11Q12Q1pO2S2AQ1XQ11Q12Q1wO2pB1000pB1000S2BQ1bQ1sQ19O2Q1iQ1VQ10Q1uQ1:Q14Q19Q1wO2Q1vO2O3pB1000Q1YQ1uQ19O2Q1]Q1_Q11Q12Q1yO2S2CQ1\Q1yQ19O2O2pB1000Q1nQ1xQ19O2Q1oQ1_Q1\Q19Q2:O2Q11Q2:Q12O2O2pB1000Q1rQ29Q19O2Q1hQ1VQ10Q1;Q2<Q19O2Q12O3pB1000Q1tQ2<Q19O2Q1hQ1VQ10Q1`Q1:f=Q1=O2S2DQ19O2S2EQ2DO3pB1000Q1;Q2DQ19O2S2FQ10Q1`Q1:f>Q1=O2S2GQ19O2S2HQ10Q1bQ2GQ19O2Q1iQ1VQ10Q1:f?Q1=O2S2IQ1:Q14Q19Q1;Q2IQ19O2S2JO2Q1`Q2IQ19O2S2KO2O3pB1000Q1YQ2IQ19O2Q1]Q1_Q11Q12Q1`Q1:f@Q1=O2S2LQ19O2S2MO2Q1\Q2MQ19O2O2pB1000Q1nQ2LQ19O2Q1oQ1_Q1\Q19Q1`Q1:fAQ1=O2S2NQ19O2S2OO2Q11Q2OQ12O2O2pB1000Q1rQ2NQ19O2Q1hQ1VQ10Q1;Q1:fBQ1=O2S2PQ19O2S2QQ12O3pB1000Q1tQ2PQ19O2Q1hQ1VQ10Q1`Q1:fCQ1=O2S2RQ19O2S2SQ2RO3pB1000Q1;Q2RQ19O2Q10Q1`Q1:fDQ1=O2S2TQ19O2S2UQ10Q1_Q13Q1zQ1ifAQ1{Q1|Q1_Q11Q12f;O2S2VQ1\f;Q19O2S2WQ1ifGQ11Q12f=O2S2XQ1\f>Q19O2S2YQ21i2B3H13pB012BpB0126f1f0O2n2001000000121000000i2C3H12pB012CpB012<f1f0O2n2001000000121000000i2D2r0pB212Di2E2q0pB212Ei2F3H11pB212Fi2G3H10pB212Gi2H2H9pB212Hi2I2H8pB212Ii2J2H7pB212JpB2127pB2128pB212?pB2125pB2129pB212:pB212;pB212Ai2K6__sat3pB212Ki2L6__sat4pB212LO3Q1VQ10Q1gQ1:Q14Q19Q1;Q1gQ19O2O2Q1`Q1gQ19O2O2O3g00JPQ1:Q1:f6f5O2Q1=O2S2ZQ19Q1:Q1:Q1;Q1kQ19O2Q1jO2Q15Q17O1O2S2[Q1dQ1kQ19O2S2\Q11Q12Q1kO2Q1XQ27pB1000pB1000S2]Q2\Q2]Q23Q1sQ19O2S2^Q11Q12Q1sO2S2_Q1XQ11Q12Q28O2pB1000pB1000S2`Q2^Q2`Q1bQ1uQ19O2Q1iQ1VQ10Q1xQ1:Q14Q19Q28O2Q1yO2O3pB1000Q1YQ1xQ19O2Q1]Q1_Q11Q12Q2:O2Q1\Q2:Q19O2O2pB1000Q1nQ29Q19O2Q1oQ1_Q1\Q19Q2=O2Q11Q2=Q12O2O2pB1000Q1rQ2<Q19O2Q1hQ1VQ10Q2FQ12O3pB1000Q1tQ2DQ19O2Q1hQ1VQ10Q2HQ2GO3pB1000Q1;Q2GQ19O2S2aQ10Q2KQ10Q1bQ2NQ19O2Q1iQ1VQ10Q2PQ1:Q14Q19Q2QO2Q1`Q2PQ19O2S2bO2O3pB1000Q1YQ2PQ19O2Q1]Q1_Q11Q12Q2SO2Q1\Q2SQ19O2O2pB1000Q1nQ2RQ19O2Q1oQ1_Q1\Q19Q2UO2Q11Q2UQ12O2O2pB1000Q1rQ2TQ19O2Q1hQ1VQ10Q1;Q1:fEQ1=O2S2cQ19O2S2dQ12O3pB1000Q1tQ2cQ19O2Q1hQ1VQ10Q1`Q1:fFQ1=O2S2eQ19O2S2fQ2eO3pB1000Q1;Q2eQ19O2Q10Q1`Q1:fGQ1=O2S2gQ19O2Q10Q1_Q11Q12f7O2Q1\f7Q19O2S2hQ1]fCQ11Q12f9O2S2iQ1\f:Q19O2Q1_Q11Q12f4O2Q1\f4Q19O2Q1]fIQ11Q12f6O2Q2hQ1^i2M3H14pB012MpB0126f1f0O2n2001000000121000000pB012BpB012<f1f0O2n2001000000121000000pB212DpB212EpB212CpB212FpB212GpB212HpB212IpB2127pB2128pB212JpB212?pB2125pB2129pB212:pB212KpB212Li2N6__sat5pB212Ni2O6__sat6pB212OQ2\Q2]Q2@Q2BQ1dQ1pQ19O2S2jQ2AQ1XQ11Q12Q1vO2pB1000pB1000S2kQ2^Q2`Q1bQ1xQ19O2Q1iQ1VQ10Q29Q1:Q14Q19Q2;O2Q2:O2O3pB1000Q1YQ29Q19O2Q1]Q1_Q11Q12Q2=O2Q1\Q2=Q19O2O2pB1000Q1nQ2<Q19O2Q1oQ1_Q1\Q19Q2EO2Q11Q2EQ12O2O2pB1000Q1rQ2DQ19O2Q1hQ1VQ10Q2aQ12O3pB1000Q1tQ2GQ19O2Q1hQ1VQ10Q2KQ2IO3pB1000Q2JQ10Q2MQ10Q1bQ2LQ19O2Q1iQ1VQ10Q2NQ1:Q14Q19Q1;Q2NQ19O2O2Q2OO2O3pB1000Q1YQ2NQ19O2Q1]Q1_Q11Q12Q2bO2Q1\Q2bQ19O2O2pB1000Q1nQ2PQ19O2Q1oQ1_Q1\Q19Q2SO2Q11Q2SQ12O2O2pB1000Q1rQ2RQ19O2Q1hQ1VQ10Q1;Q2TQ19O2S2lQ12O3pB1000Q1tQ2TQ19O2Q1hQ1VQ10Q1`Q2cQ19O2S2mQ2cO3pB1000Q2dQ10Q2fQ10Q1_Q13Q1zQ1\Q1:Q1:fIfHO2Q1=O2Q14Q19Q1:Q1:f9f2O2S2nQ15Q17O1O2O2O2fCQ1{Q1|Q1_Q2VQ2WQ1\Q1:Q1:fMfLO2Q1=O2Q14Q19Q1:Q1:f=f6O2S2oQ15Q17O1O2O2O2fIQ2XQ2Yp-0p-0Q10Q10Q10Q10Q10Q10g00K<Q1Dg00K\g00LHS2pQ10g00M1S2qQ10g00MZS2rQ2rQ2rQ2rQ2rg00N9S2sO1O1S2tO1S2uO1S2vO1O2Q2pQ10Q2qQ10Q2vO2Q2pQ10Q2qQ10Q2uO2Q2pQ10Q2qQ10Q2tO2Q2qQ10Q2sO2O3O3O3O3g00NXO2Q1CQ1DO1O3Q1EQ1DO1g00ODS2wQ10Q2wQ10g00ObS2xQ10f4O2f2Q2xQ10f6O2O4f1Q2wQ10Q2xQ10f5O2f3Q1FQ10O1O4O4Q1GQ10O1g00P@S2yQ1IQ10O1Q1JQ1KQ1KQ1LQ2yQ1IQ10O1Q1JQ1KQ1KQ1LQ1[g00PdS2zQ1KO1g00QFS2{Q1IQ10O1Q1JQ1KQ1KQ1Lg00QjS2|Q1IQ10O1Q1JQ1KQ1KQ1Lf8O6Q1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10g00RNS2}Q10Q16Q1<Q17O1O1O2S2~Q1ZQ1QO4Q1RO7O7O8Q2zQ1KO1Q2yQ1IQ10O1Q1JQ1KQ1KQ1LQ2yQ1IQ10O1Q1JQ1KQ1KQ1LQ1~Q2zQ1KO1Q1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10g00S1S30Q10Q2}Q10Q16Q17O1O2S31Q1NQ10Q1=O2S32O3Q1}Q30Q10g00STS33Q10Q1QQ2}Q10Q18O2S34O3Q2~O3O4Q1RO7O8Q2zQ1KO1Q2yQ1IQ10O1Q1JQ1KQ1KQ1LQ2yQ1IQ10O1Q1JQ1KQ1KQ1LQ1[Q2zQ1KO1Q2{Q1IQ10O1Q1JQ1KQ1KQ1LQ2|Q1IQ10O1Q1JQ1KQ1KQ1Lf9O6Q1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10Q2}Q10Q1<Q16Q17O1O1O2S35Q1ZQ1QO4Q1RO7O7O8Q2zQ1KO1Q2yQ1IQ10O1Q1JQ1KQ1KQ1LQ2yQ1IQ10O1Q1JQ1KQ1KQ1LQ1~Q2zQ1KO1Q1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10Q30Q10Q2}Q10Q17O2S36Q32O3Q1}Q30Q10Q33Q10Q1QQ2}Q10Q1<Q17O1O2S37O3Q35O3O4Q1RO7O8Q2zQ1KO1Q2yQ1IQ10O1Q1JQ1KQ1KQ1LQ1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10Q1OQ1PQ31O4Q1RO7Q2zQ1KO1Q1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10Q30Q10Q30Q10Q36Q31O3Q32O3Q1ZQ33Q10Q1QQ30Q10Q30Q10Q37Q34O3Q1NQ10Q15Q17O1O2S38O3O3O4Q1RO7O8O8O8O8O8Q1SQ1WpB2121pB2122pB2123i2P4__x1pB012Pi2Q4__x2pB012Qi2R4__x3pB012Ri2S4__x4pB012Si2T4__x5pB012Ti2U4__x6pB012Ui2V4__p1pB012Vi2W4__p2pB012Wp-0p-0Q10Q10Q10Q10Q10Q10Q1]Q1_f7Q1\f6Q19O2O2pB1000Q20Q1VQ10Q1cQ1:Q14Q19f5O2f7O2O3pB1000Q1]Q1_f:Q2hO2pB1000Q20Q1VQ10Q1gQ1:Q14Q19f6O2f8O2O3pB1000Q11Q12f5O2Q1\Q1:Q1:f5f6O2Q1=O2Q14Q19Q1:Q1:f7f8O2Q15Q17O1O2O2O2pB1000pB1000pB1000pB1000pB1000pB112PpB112QpB112RpB112SpB112TpB112UpB112VpB112Wf0Q11Q12f@O2Q2if9f@f:fAfPfQf>f?fEfFfOO=pB2124pB012MpB0126f1f0O2n2001000000121000000pB012BpB012<f1f0O2n2001000000121000000pB212DpB212EpB212CpB212FpB212GpB212HpB212IpB2127pB2128pB212JpB212?pB2125pB2129pB212:pB212KpB212LpB212NpB212OO5Q1\Q1;Q2ZQ19O2Q2[O2Q2jQ2kQ2^Q2`Q1dQ1sQ19O2Q2_Q1XQ2CpB1000pB1000Q23Q1uQ19O2Q11Q12Q1uO2Q1XQ11Q12Q2;O2pB1000pB1000Q23Q1:Q1:f;f:O2Q1=O2S39Q19O2Q11Q12Q39O2Q1XQ11Q12Q1;Q1:Q1:f=f<O2Q1=O2S3:Q19O2S3;O2pB1000pB1000Q1bQ1:Q1:f<f;O2Q1=O2Q19O2Q1iQ1VQ10Q3:Q1:Q14Q19Q3;O2Q1`Q3:Q19O2O2O3pB1000Q1YQ3:Q19O2Q1]Q1_Q11Q12Q1`Q1:Q1:f>f=O2Q1=O2S3<Q19O2S3=O2Q1\Q3=Q19O2O2pB1000Q1nQ3<Q19O2Q1oQ1_Q1\Q19Q1`Q1:Q1:f?f>O2Q1=O2S3>Q19O2S3?O2Q11Q3?Q12O2O2pB1000Q1rQ3>Q19O2Q1hQ1VQ10Q1;Q1:Q1:f@f?O2Q1=O2S3@Q19O2Q12O3pB1000Q1tQ3@Q19O2Q1hQ1VQ10Q1`Q1:Q1:fAf@O2Q1=O2S3AQ19O2Q3AO3pB1000Q1;Q3AQ19O2Q10Q1`Q1:Q1:fBfAO2Q1=O2Q19O2Q10Q1bQ2RQ19O2Q1iQ1VQ10Q2TQ1:Q14Q19Q2lO2Q2UO2O3pB1000Q1YQ2TQ19O2Q1]Q1_Q11Q12Q2mO2Q1\Q2mQ19O2O2pB1000Q1nQ2cQ19O2Q1oQ1_Q1\Q19Q2fO2Q11Q2fQ12O2O2pB1000Q1rQ2eQ19O2Q1hQ1VQ10Q1;Q2gQ19O2Q12O3pB1000Q1tQ2gQ19O2Q1hQ1VQ10Q1`Q1:fHQ1=O2S3BQ19O2Q3BO3pB1000Q1;Q3BQ19O2Q10Q1`Q1:fIQ1=O2S3CQ19O2Q10Q1bQ3CQ19O2Q1iQ1VQ10Q1:fJQ1=O2S3DQ1:Q14Q19Q1;Q3DQ19O2O2Q1`Q3DQ19O2O2O3pB1000Q1YQ3DQ19O2Q1]Q1_Q11Q12Q1`Q1:fKQ1=O2S3EQ19O2S3FO2Q1\Q3FQ19O2O2pB1000Q1nQ3EQ19O2Q1oQ1_Q1\Q19Q1`Q1:fLQ1=O2S3GQ19O2S3HO2Q11Q3HQ12O2O2pB1000Q1rQ3GQ19O2Q1hQ1VQ10Q1;Q1:fMQ1=O2S3IQ19O2Q12O3pB1000Q1tQ3IQ19O2Q1hQ1VQ10Q1`Q1:fNQ1=O2S3JQ19O2Q3JO3pB1000Q1;Q3JQ19O2Q10Q1`Q1:fOQ1=O2Q19O2Q10Q1_Q13Q1zQ11f@Q2nO2fLQ1{Q1|Q1_Q2VQ2WQ11fDQ2oO2fRQ2XQ2YQ10Q10Q10Q1CQ1DO1Q1EQ1DO1Q2wQ10Q2xQ10f2O2f1Q2xQ10f3O2O4Q1GQ10O1Q2yQ1IQ10O1Q1JQ1KQ1KQ1LQ1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10Q36Q1ZQ30Q10Q30Q10Q31Q37O3S3KQ38O3O4Q1RO7Q2zQ1KO1Q1HQ1IQ10O1Q1JQ1KQ1KQ1LQ1MQ10Q36Q1PQ3KO4Q1RO7O8Q1SQ1WpB2121pB2122pB2123pB012PpB012QpB012RQ10Q10Q10Q1\f0Q1:Q1:f1f2O2Q15Q17O1O2O2Q11f1Q1:f2f3O2O2pB1000pB112PpB112QpB112Rf0f:fAfHfSO4pB2124i2X3H19pB012XpB0126f1f0O2n2001000000121000000i2Y3H18pB012YpB012<f1f0O2n2001000000121000000i2Z2r1pB212Zi2[2q1pB212[i2\3H17pB212\i2]3H16pB212]i2^3H15pB212^pB212MpB212BpB212DpB212EpB212CpB212FpB212GpB212HpB212IpB2127pB2128pB212JpB212?pB2125pB2129pB212:pB212KpB212LpB212NpB212Oi2_6__sat7pB212_i2`3HltpB212`pB212;pB212<pB212=pB2126O5Q1:Q14Q19Q1?O2Q14Q19Q1@O2O2g00T7Q19Q1?Q1@O3O6Q11g00T`S3LQ1BO1Q1:Q3Lf2O1Q3Lf1O1O2O2ei2a2HkpB012ai2b1kpB012bi2c1npB012co").
Qed.

(* ==========================================================================
   3.  zbits — the stream length — and the width window.
   ========================================================================== *)

Definition zbits (b : BW) : Z := Z.of_nat (length (bw_stream b)).

(** [bw_wf] minus its value clause: all the length layer ever needs. *)
Definition bwv (b : BW) : Prop := 0 <= bw_valid b <= Buf_size.

Lemma bwv_of_wf : forall b, bw_wf b -> bwv b.
Proof. intros b [Hw _]. exact Hw. Qed.

Lemma zbits_eqn : forall b, 0 <= bw_valid b ->
  zbits b = 8 * zlen (bw_out b) + bw_valid b.
Proof.
  intros b Hv. unfold zbits, bw_stream, zlen.
  rewrite length_app, bytes_bits_length.
  rewrite Nat2Z.inj_add, Nat2Z.inj_mul.
  change (Z.of_nat 8) with 8.
  pose proof (zwrite_length (bw_valid b) (bw_buf b) Hv) as Hz.
  lia.
Qed.

Lemma zbits_nonneg : forall b, 0 <= zbits b.
Proof. intro b. unfold zbits. lia. Qed.

(* ==========================================================================
   4.  Per-primitive length equations.
   ========================================================================== *)

Lemma zbits_put_byte : forall v b, 0 <= bw_valid b ->
  zbits (bw_put_byte v b) = zbits b + 8 /\ bw_valid (bw_put_byte v b) = bw_valid b.
Proof.
  intros v b Hv.
  split; [|reflexivity].
  rewrite (zbits_eqn (bw_put_byte v b)) by exact Hv.
  rewrite (zbits_eqn b) by exact Hv.
  cbn [bw_put_byte bw_out bw_valid].
  rewrite g6_zlen_app, g6_zlen1. lia.
Qed.

Lemma zbits_put_short : forall w b, 0 <= bw_valid b ->
  zbits (bw_put_short w b) = zbits b + 16
  /\ bw_valid (bw_put_short w b) = bw_valid b.
Proof.
  intros w b Hv. unfold bw_put_short.
  destruct (zbits_put_byte w b Hv) as [H1 V1].
  destruct (zbits_put_byte (Z.shiftr (u16 w) 8) (bw_put_byte w b)
              ltac:(rewrite V1; exact Hv)) as [H2 V2].
  rewrite H2, H1, V2, V1. split; [lia | reflexivity].
Qed.

(** THE key primitive fact: both branches add exactly [n] bits, no value
    premise; and the width window is self-preserving. *)
Lemma zbits_send_bits : forall v n b,
  bwv b -> 0 <= n <= Buf_size ->
  zbits (bw_send_bits v n b) = zbits b + n /\ bwv (bw_send_bits v n b).
Proof.
  intros v n b [Hv0 Hv16] [Hn0 Hn16].
  assert (HB : Buf_size = 16) by reflexivity.
  unfold bw_send_bits. cbv zeta.
  destruct (Z.ltb_spec (Buf_size - n) (bw_valid b)) as [Hg|Hg].
  - (* spill: the merged short goes out, the register keeps the excess *)
    destruct (zbits_put_short
                (u16 (Z.lor (bw_buf b) (Z.shiftl (u16 v) (bw_valid b)))) b
                Hv0) as [Hs _].
    split.
    + rewrite zbits_eqn by (cbn [bw_valid]; lia).
      rewrite (zbits_eqn b Hv0).
      cbn [bw_out bw_valid].
      rewrite bw_put_short_out, g6_zlen_app, g6_zlen2. lia.
    + unfold bwv. cbn [bw_valid]. lia.
  - split.
    + rewrite zbits_eqn by (cbn [bw_valid]; lia).
      rewrite (zbits_eqn b Hv0).
      cbn [bw_out bw_valid]. lia.
    + unfold bwv. cbn [bw_valid]. lia.
Qed.

Lemma zbits_send_code : forall c t b,
  bwv b -> 0 <= t_len t c <= Buf_size ->
  zbits (send_code c t b) = zbits b + t_len t c /\ bwv (send_code c t b).
Proof.
  intros c t b Hb Hl. unfold send_code.
  apply zbits_send_bits; assumption.
Qed.

(** [bi_flush]: length-preserving, register drops below a byte. *)
Lemma zbits_flush : forall b, bwv b ->
  zbits (bw_flush b) = zbits b
  /\ bwv (bw_flush b)
  /\ 0 <= bw_valid (bw_flush b) < 8.
Proof.
  intros b [Hv0 Hv16].
  assert (HB : Buf_size = 16) by reflexivity.
  unfold bw_flush.
  destruct (Z.eqb_spec (bw_valid b) 16) as [E16|E16].
  - destruct (zbits_put_short (bw_buf b) b Hv0) as [_ _].
    repeat split; try (unfold bwv; cbn [bw_valid]; lia).
    rewrite zbits_eqn by (cbn [bw_valid]; lia).
    rewrite (zbits_eqn b Hv0).
    cbn [bw_out bw_valid].
    rewrite bw_put_short_out, g6_zlen_app, g6_zlen2. lia.
  - destruct (Z.leb_spec 8 (bw_valid b)) as [E8|E8].
    + repeat split; try (unfold bwv; cbn [bw_valid]; lia).
      rewrite zbits_eqn by (cbn [bw_valid]; lia).
      rewrite (zbits_eqn b Hv0).
      cbn [bw_out bw_valid].
      rewrite bw_put_byte_out, g6_zlen_app, g6_zlen1. lia.
    + repeat split; lia.
Qed.

(** [bi_windup]: pads to the ceiling, empties the register. *)
Lemma zbits_windup : forall b, bwv b ->
  zbits (bw_windup b) = ceil8 (zbits b)
  /\ bw_valid (bw_windup b) = 0
  /\ bwv (bw_windup b)
  /\ 8 * zlen (bw_out (bw_windup b)) = ceil8 (zbits b).
Proof.
  intros b [Hv0 Hv16].
  assert (HB : Buf_size = 16) by reflexivity.
  assert (Hz : zbits b = 8 * zlen (bw_out b) + bw_valid b)
    by (apply zbits_eqn; exact Hv0).
  assert (Hwind : zbits (bw_windup b)
                  = 8 * zlen (bw_out (bw_windup b))
                  /\ bw_valid (bw_windup b) = 0).
  { unfold bw_windup. cbv zeta.
    split; [|reflexivity].
    rewrite zbits_eqn by (cbn [bw_valid]; lia).
    cbn [bw_out bw_valid]. lia. }
  destruct Hwind as [Hw0 Hval0].
  assert (Hout : zbits (bw_windup b)
                 = 8 * zlen (bw_out b)
                   + (if Z.ltb 8 (bw_valid b) then 16
                      else if Z.ltb 0 (bw_valid b) then 8 else 0)).
  { unfold bw_windup. cbv zeta.
    rewrite zbits_eqn by (cbn [bw_valid]; lia).
    cbn [bw_out bw_valid].
    destruct (Z.ltb_spec 8 (bw_valid b)) as [E8|E8].
    - rewrite bw_put_short_out, g6_zlen_app, g6_zlen2. lia.
    - destruct (Z.ltb_spec 0 (bw_valid b)) as [E0|E0].
      + rewrite bw_put_byte_out, g6_zlen_app, g6_zlen1. lia.
      + lia. }
  assert (Hceil : ceil8 (zbits b)
                  = 8 * zlen (bw_out b)
                    + (if Z.ltb 8 (bw_valid b) then 16
                       else if Z.ltb 0 (bw_valid b) then 8 else 0)).
  { rewrite Hz.
    replace (8 * zlen (bw_out b) + bw_valid b)
      with (bw_valid b + 8 * zlen (bw_out b)) by ring.
    rewrite ceil8_add_mul.
    destruct (Z.ltb_spec 8 (bw_valid b)) as [E8|E8];
      [|destruct (Z.ltb_spec 0 (bw_valid b)) as [E0|E0]].
    - assert (Hd1 : 2 <= (bw_valid b + 7) / 8)
        by (apply Z.div_le_lower_bound; lia).
      assert (Hd2 : (bw_valid b + 7) / 8 < 3)
        by (apply Z.div_lt_upper_bound; lia).
      unfold ceil8. lia.
    - assert (Hd1 : 1 <= (bw_valid b + 7) / 8)
        by (apply Z.div_le_lower_bound; lia).
      assert (Hd2 : (bw_valid b + 7) / 8 < 2)
        by (apply Z.div_lt_upper_bound; lia).
      unfold ceil8. lia.
    - unfold ceil8.
      replace (bw_valid b) with 0 by lia.
      replace ((0 + 7) / 8) with 0 by reflexivity. ring. }
  refine (conj _ (conj Hval0 (conj _ _))).
  - rewrite Hout, <- Hceil. reflexivity.
  - unfold bwv. rewrite Hval0, HB. lia.
  - rewrite <- Hw0, Hout, <- Hceil. reflexivity.
Qed.

(** TSt-level wrappers. *)
Lemma zbits_tr_flush_bits : forall ts, bwv (ts_bw ts) ->
  zbits (ts_bw (tr_flush_bits ts)) = zbits (ts_bw ts)
  /\ bwv (ts_bw (tr_flush_bits ts))
  /\ 0 <= bw_valid (ts_bw (tr_flush_bits ts)) < 8.
Proof.
  intros ts Hb. unfold tr_flush_bits. rewrite ts_bw_set_bw.
  exact (zbits_flush (ts_bw ts) Hb).
Qed.

(* ==========================================================================
   5.  tot_bits — what flush_pending conserves.
   ========================================================================== *)

Definition zbw (s : DSt) : BW := ts_bw (d_ts s).

Definition tot_bits (s : DSt) : Z :=
  8 * zlen (zs_out (d_strm s)) + zbits (zbw s).

Theorem flush_pending_acct : forall s,
  bwv (zbw s) ->
  0 <= zs_availout (d_strm s) ->
  tot_bits (flush_pending s) = tot_bits s
  /\ bwv (zbw (flush_pending s))
  /\ zs_availout (d_strm (flush_pending s))
     = zs_availout (d_strm s)
       - (zlen (zs_out (d_strm (flush_pending s)))
          - zlen (zs_out (d_strm s)))
  /\ zlen (zs_out (d_strm s)) <= zlen (zs_out (d_strm (flush_pending s)))
  /\ 0 <= zs_availout (d_strm (flush_pending s))
  /\ (zlen (bw_out (bw_flush (zbw s))) <= zs_availout (d_strm s) ->
      bw_out (zbw (flush_pending s)) = []
      /\ bw_valid (zbw (flush_pending s)) = bw_valid (bw_flush (zbw s)))
  /\ zs_in (d_strm (flush_pending s)) = zs_in (d_strm s)
  /\ zs_done (d_strm (flush_pending s)) = zs_done (d_strm s)
  /\ d_ls (flush_pending s) = d_ls s
  /\ d_cfg (flush_pending s) = d_cfg s
  /\ d_wrap (flush_pending s) = d_wrap s.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproG6A ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2g00V0S10g00WLS11g00XZS12f0O1O1g000NS13g000jS14g00YhS15g00[JS16f1O1O1O2g00\gS17g00]ES18g00^aS19g00`AS1:g00a[S1;f2O1O1S1<O1S1=Q18g00@OS1>Q18f0Q19Q1:Q1;f3O1O1S1?O1S1@O3i201bpB0120g00?5S1AQ18Q1=O2Q1:g00c6S1BQ1=Q1;f2O1O2O1g00dQS1CQ1=Q1;f2O1O2O6Q1>Q18Q1:g00egS1DQ1;f2O1O1S1EO1S1FQ1=O3S1GeQ1Gg00gIQ1?f2O2g00C^S1HQ1>g0000S1Ig00h_S1JQ1@O1Q1JQ1?O1O3Q1HQ11Q1@O1Q1HQ13Q14g00ioS1KQ1@O1S1LO2g00CBS1MQ1Lg002Ag002_S1NQ1NQ1Ng003DS1OO1O1S1PO1O1S1QO2O2O2O2Q1HQ1>Q1IQ1JQ19Q1:Q1;f4O1O1S1RO1S1SO1Q1JQ1RO1O3Q1HQ11Q1SO1Q1HQ13Q14Q1KQ1SO1S1TO2Q1MQ1TQ1QO2O2O2Q1HQ1>Q1Ig003iS1Ug001dS1VQ1Qg00kOS1Wg00lhS1XQ16g00?OS1YQ10g00nES1ZQ1YQ1Ig00nbS1[Q15Q16f5O1O1S1\Q1Wg00o?S1]Q1:Q1DQ1;f5O1O1S1^O1S1_O1S1`O1S1aO2Q1\Q1an0100000020000S1bQ14O2g010]S1cQ1^f5O2g012;S1dg013[S1eg015:S1fQ1IQ1XQ16f5O1O1S1gg015WS1hQ1Ig0166S1iQ1bO1S1jQ1`O3O3g016VS1kg018:S1lQ1\Q1bO2g018WS1mQ1Ug01:;S1nQ16f5O1O1Q1bO2Q16f5O1O2O2O2Q1cQ1Bg01;]S1og01=9S1pQ1IQ1jQ1`O3g01=WS1qQ1_O1Q1KQ1_O1O3Q1^O2f5O2O2n0100000020001S1rO1S1sO1O1S1tO2Q1JQ1:Q1;Q1rO1O1S1uO1O2Q1UQ1VQ1QQ1WQ1gO1S1vO2Q1JQ1:Q1;f5O1O1S1wO1O2O3Q1HQ11Q1uO1Q1HQ1>Q1IQ15Q1sO1S1xQ1lQ1\Q1lQ1tQ1vO2O2O3Q1HQ13Q1vQ1tO2Q1HQ13Q14Q1xO2Q1HQ13Q1WQ1]Q19Q1wO1O1O1Q1\O2Q1HQ1>g007BS1yQ1IO1Q1]Q1:Q1;Q1YQ10Q1ZQ1YQ1IQ1[Q15Q16f6O1O1S1zQ1WQ1]Q1:Q1DQ1;f6O1O1S1{O1S1|O1S1}O1S1~O2Q1zQ1~n0100000020000S20Q14O2Q1cQ1{f6O2Q1dQ1eQ1fQ1IQ1XQ16f6O1O1Q1hQ1IQ1iQ20O1S21Q1}O3O3Q1kQ1lQ1zQ20O2Q1mQ1UQ1nQ16f6O1O1Q20O2Q16f6O1O2O2O2Q1cQ1BQ1oQ1pQ1IQ21Q1}O3Q1qQ1|O1Q1KQ1|O1O3Q1{O2f6O2O2n0100000020001O1O1S22O1g0066S23Q1IO1O3Q1>Q1IQ1KQ22O1Q1KQ19Q1:Q1;f6O1O1S24O1S25O1O3O2pB1000Q1HQ1>Q1yQ1IO1g01?5S26Q1sO1Q26Q16f5O1O1O3Q1HQ1>Q1yQ1IO1g01@QS27Q1sO1Q27Q16f5O1O1O3Q1HQ1>g01AoS28g01CKS29Q1rO1Q29f5O1O3Q1HQ1>g01DfS2:g01FES2;Q1rO1Q2;f5O1O3Q1>Q1Ig01GaS2<Q1rO1Q2<f5O1O3O2O2O2O2O2O2O2O2O2O2f0Q1>Q1IQ1JQ25O1Q1JQ24O1O3Q1HQ11Q19Q1:Q1;f7O1O1O1S2=O1Q1HQ13Q14Q1KQ2=O1S2>O2Q1MQ2>Q1QO2O2O2Q1HQ11Q19Q1:Q1;f8O1O1O1S2?O1Q1HQ13Q14Q1KQ2?O1S2@O2Q1MQ2@Q1QO2O2Q1HQ1>Q1IQ1UQ1VQ1QQ1WQ1XQ16Q1YQ10Q1ZQ1YQ1IQ1[Q15Q16f9O1O1S2AQ1WQ1]Q1:Q1DQ1;f9O1O1S2BO1S2CO1S2DO1S2EO2Q2AQ2En0100000020000S2FQ14O2Q1cQ2Bf9O2Q1dQ1eQ1fQ1IQ1XQ16f9O1O1S2GQ1hQ1IQ1iQ2FO1S2HQ2DO3O3Q1kQ1lQ2AQ2FO2Q1mQ1UQ1nQ16f9O1O1Q2FO2Q16f9O1O2O2O2Q1cQ1BQ1oQ1pQ1IQ2HQ2DO3Q1qQ2CO1Q1KQ2CO1O3Q2BO2f9O2O2n0100000020001S2IO1S2JO1O1S2KO2Q1JQ1:Q1;Q2IO1O1S2LO1O2Q1UQ1VQ1QQ1WQ2GO1S2MO2Q1JQ1:Q1;f9O1O1S2NO1O2O3Q1HQ11Q2LO1Q1HQ1>Q1IQ15Q2JO1S2OQ1lQ2AQ1lQ2KQ2MO2O2O3Q1HQ13Q2MQ2KO2Q1HQ13Q14Q2OO2Q1HQ13Q1WQ1]Q19Q2NO1O1O1Q2AO2Q1HQ1>Q1yQ1IO1Q1]Q1:Q1;Q1YQ10Q1ZQ1YQ1IQ1[Q15Q16f:O1O1S2PQ1WQ1]Q1:Q1DQ1;f:O1O1S2QO1S2RO1S2SO1S2TO2Q2PQ2Tn0100000020000S2UQ14O2Q1cQ2Qf:O2Q1dQ1eQ1fQ1IQ1XQ16f:O1O1Q1hQ1IQ1iQ2UO1S2VQ2SO3O3Q1kQ1lQ2PQ2UO2Q1mQ1UQ1nQ16f:O1O1Q2UO2Q16f:O1O2O2O2Q1cQ1BQ1oQ1pQ1IQ2VQ2SO3Q1qQ2RO1Q1KQ2RO1O3Q2QO2f:O2O2n0100000020001O1O1S2WO1Q23Q1IO1O3Q1>Q1IQ1KQ2WO1Q1KQ19Q1:Q1;f:O1O1O1S2XO1O3O2pB1000Q1HQ1>Q1yQ1IO1Q26Q2JO1Q26Q16f9O1O1O3Q1HQ1>Q1yQ1IO1Q27Q2JO1Q27Q16f9O1O1O3Q1HQ1>Q28Q29Q2IO1Q29f9O1O3Q1HQ1>Q2:Q2;Q2IO1Q2;f9O1O3Q1>Q1IQ2<Q2IO1Q2<f9O1O3O2O2O2O2O2O2O2O2O2O2f0Q11Q2XO1Q1HQ13Q14Q1KQ19Q1:Q1;f;O1O1O1O1S2YO2Q1MQ2YQ1QO2O2g01I>Q1]Q1:Q1DQ1;f<O1O1O1O1S2ZO1Q13Q14Q1WQ2ZO1O2Q1]Q1:Q1DQ1;f=O1O1O1O1Q1yQ1IO1Q1Wf0O1Q1IQ1YQ1IQ1[Q15Q16f?O1O1S2[f0O2Q2[f0n0100000020000Q1Ig01JSS2\Q15Q16f@O1O1S2]f1O2g01K5S2^Q1MQ2]f1O2Q13f1Q2]O2Q1[Q2]f1O2O3Q1[Q15Q16fAO1O1f2O2Q1YQ2^Q1MQ15Q16fBO1O1S2_f3O2Q13f3Q2_O2Q1YQ1If1Q15Q16fDO1O1S2`f5n0100000020000Q1IQ1HQ13Q14Q1YQ1If2Q15Q16fEO1O1S2af6n0100000020000S2bO2Q13Q2bf6O2O2i213lenpB2121f1Q1MQ15Q16fCO1O1S2cf4O2Q2`Q1IQ1AQ1IQ2aO2Q1>Q1If0Q2aO3S2deQ2dQ1AQ1IQ1Wf8O1O2Q1>Q1If7Q1Wf8O1O3S2eeS2fQ2eQ1HQ13Q14Q1KQ19Q1:Q1;fGO1O1O1O1S2gO2S2hQ1MQ2gQ1QO2S2iQ1HQ13Q14Q15Q16fHO1O1S2jO2Q13Q2jf9O2O2f;Q13Q14Q1KQ19Q1:Q1;fIO1O1S2kO1S2lO1O2S2mQ1MQ1KQ19Q1:Q1;fJO1O1S2nO1S2oO1S2pQ1QO2S2qQ1IQ1IQ23g006VS2rO1Q1yQ2rO1g00ODS2sQ1Ig00ObS2tQ1If2O2S2uf1g007bS2vQ1IO1O4S2wg008@S2xQ1IO1g00P@S2yg009BS2zQ1IO1g009mS2{g00:LS2|Q2|g00:lS2}g008^S2~Q2zQ1IO1Q2{Q2|Q2|Q2}g00;LS30Q1Ig00RNS31Q1IQ1OO2S32g00B[Q31Q1IQ1NQ1OO1O2S33O4g00=AS34O7S35g00PdS36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1Ig00<7S37Q1IQ14O2S38g00<ZS39Q32O4Q34O7S3:Q36Q2|O1g00QFS3;Q2zQ1IO1Q2{Q2|Q2|Q2}Q3:Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ32Q39Q33O4Q34O7O7O8O8g00=aQ2zQ1IO1Q2}O2S3<g00>Cf0f2Q1AQ1Yg00?oS3=O2Q1>Q1Yg00@if0f2O2Q3=O3dg00AUQ1IQ14f1O3O4S3>i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126Q1IQ1IQ1Mf0f1O2S3?Q13Q14f1O2S3@Q1HQ13Q14f2O2S3AQ13f2f3O2O2pB1000pB1000pB1125pB1126f0f=Q15Q16fLO1O1S3Bf8fJO4i277__arithpB2127i282H1pB0128i292H0pB0129f1f0O2n2001000000121000000i2:8heq_len0pB212:i2;7heq_lenpB212;pB2121i2<1HpB012<f0O1Q13f4Q2cO2f5Q1IQ1AQ1If6O2Q1>Q1If0f6O3S3CeQ3CQ2fQ2eQ1HQ2hQ2iQ1HQ13Q14f9O2Q13f9f9O2O2f;Q2mQ2qQ1IQ23Q2rO1Q1yQ2rO1Q2tQ1If1O2S3DQ2xQ1IO1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q3:Q36Q2|O1Q3;Q2zQ1IO1Q2{Q2|Q2|Q2}Q3:Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ32Q39Q32O4Q34O7S3EO7S3FO8Q3<Q3>pB2122pB2123pB2124pB0125Q1IQ13Q14f0O2S3GQ1HQ3@Q13f1f1O2O2pB1000pB1125f0f=f?O2pB2127pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB2121pB012<f0O1n200212000000021100011000i2=2b0pB212=pB2120Q1HQ3GQ13f0f1O2O2S3HeQ3HQ17Q18Q19Q1:Q1;fAO1O1S3IO1Q18Q1>Q1IQ1Jf0O1Q1JQ1:Q1;fBO1O1S3JO1O3pB0120f:Q1:Q1DQ1;fAO1O1O1S3Kf>O6Q1>Q1IQ1JQ3KO1Q1JQ3IO1O3Q17Q18Q19Q3JO1Q18Q1HQ13Q14Q1Kf0O1O2Q13Q1Kf0O1g01KYS3LO2O2pB0120f7Q1:Q1DQ1;fBO1O1O1S3Mf?O6Q1HQ13Q14Q1KQ3MO1S3NO2Q13Q3NQ3LO2O2Q17Q18Q19Q1:Q1;fCO1O1O1S3OQ18Q1>Q1IQ1WQ1]f0O1O1Q1WQ1]Q19Q1:Q1;fDO1O1O1O1O1O3pB0120Q1AQ1IQ1WQ1]Q3OO1O1S3PO2Q1:Q1DQ1;fCO1O1O1f@O6Q1>Q1If4Q3PO3S3QeQ3QQ13f5Q2`O2S3RQ2\Q2af6O2Q2^Q1MQ2af6O2Q13f6Q2aO2Q1[Q2af6O2O3Q1[Q15Q16fFO1O1f7O2Q1YQ2^Q1MQ15Q16fGO1O1S3Sf8O2Q13f8Q3SO2Q1YQ1If1Q15Q16fIO1O1S3Tf:n0100000020000Q1IQ1HQ3GQ13f0f;O2O2S3UQ1>Q1IQ1YQ1If3Q15Q16fKO1O1S3Vf<n0100000020000f<O3i2>4HlenpB112>pB2121f1Q1MQ2jf9O2Q3TQ1IQ3UQ1AQ1IQ3VO2Q1>Q1If1Q3VO3S3WeQ3WQ1AQ1IQ1Wf>O1O2Q1>Q1If=Q1Wf>O1O3S3XeS3YQ3XQ1HQ13Q14Q1KQ19Q1:Q1;fMO1O1S3ZO1S3[O1S3\O2S3]Q1MQ3\Q1QO2S3^Q1>Q1IQ15Q16fNO1O1S3_f?O3fAQ13Q14Q1KQ19Q1:Q1;fOO1O1S3`O1S3aO1S3bO2S3cQ1MQ1KQ19Q1:Q1;fPO1O1O1O1S3dQ1QO2S3eQ1IQ1IQ23Q2rO1Q1yQ2rO1Q2wQ2xQ1IO1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q35Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ33Q39Q32O4Q34O7S3fQ36Q2|O1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ32g00H[S3gQ33O4Q34O7O8O8Q3<Q3>pB2122pB2123pB2124pB0125pB0126Q1IQ1IQ3?Q13f2f1O2Q1>Q1If2f3O3pB1000pB1000pB1125pB1126f0fCQ15Q16fRO1O1S3hf9f=O4pB2127pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB012>pB2121i2?2HcpB012?f0O1Q13f9Q2jO2f:Q1IQ3UQ1AQ1If<O2pB012>pB2121pB012?f0O1n200212000000021100010000f6O1pB212=pB2120Q1>Q1If5f6O3S3iepB012<Q3RQ3ipB1000g01M9f5Q14O2g01M[S3jQ1>Q1If5Q14O3Q1Zf5Q14O2O2Q1Zf6Q14O2Q1YQ3jQ1>Q1If7Q14O3Q1HQ1>Q1IQ1UQ1VQ1QQ1WQ1XQ16Q1YQ10f1Q1cQ1DQ1;fIO1O1S3kfIO2S3lQ1dQ1eQ1fQ1IQ1XQ16fIO1O1S3mQ1hQ1IQ1if9O1f;O3S3nO3S3oQ1kQ1lQ3Tf9O2S3pQ1mQ1UQ1nQ16fIO1O1f9O2Q16fIO1O2O2O2Q1cQ1BQ1oQ1pQ1IQ1if9O1f;O3Q1qQ1:Q3kO1S3qO1Q1KQ3qO1O3S3rQ3kO2S3sfIO2O2S3tn0100000020001S3uO1S3vO1O1S3wO2Q1JQ1:Q1;Q3uO1O1S3xO1O2Q1UQ1VQ1QQ1WQ3mO1S3yO2S3zQ1JQ2kO1S3{O2S3|O3Q1HQ11Q3xO1Q1HQ1>Q1IQ15Q3vO1S3}Q1lQ3TQ1lQ3wQ3yO2O2O3Q1HQ13Q3yQ3wO2Q1HQ13Q14Q3}O2Q1HQ13Q1WQ1]Q2lO1O1Q3TO2S3~Q1HQ1>Q1yQ1IO1Q1]Q1:Q1;Q1YQ10f2Q1cQ1DQ1;fJO1O1S40fJO2S41Q1dQ1eQ1fQ1IQ1XQ16fJO1O1S42Q1hQ1IQ1if:O1f<O3O3S43Q1kQ1lQ15Q16fJO1O1S44f:O2S45Q1mQ1UQ1nQ16fJO1O1f:O2Q16fJO1O2O2O2Q1cQ1BQ1oQ1pQ1IQ1if:O1f<O3S46Q1qQ1:Q40O1S47O1Q1KQ47O1S48O3S49Q40O2fJO2O2S4:n0100000020001O1O1S4;O1Q23Q1IO1O3Q1>Q1IQ1KQ4;O1Q2pO3O2pB1000Q1HQ1>Q1yQ1IO1Q26Q3vO1Q26Q16fIO1O1S4<O3Q1HQ1>Q1yQ1IO1Q27Q3vO1Q27Q16fIO1O1S4=O3Q1HQ1>Q28Q29Q3uO1Q29fIO1O3Q1HQ1>Q2:Q2;Q3uO1Q2;fIO1O3Q1>Q1IQ2<Q3uO1Q2<fIO1O3O2O2O2O2O2O2O2O2O2O2f1Q1>Q1If8Q14O3S4>g01N>S4?Q1>Q1IQ1UQ3zQ1JQ3qO1S4@O2Q3|O3Q1HQ11Q3qO1S4AQ1HQ1>Q1IQ3TQ1lQ3TQ1lQ3yQ3yO2O2O3S4BQ1HQ13Q3yQ3yO2S4CQ1HQ13Q14Q3TO2S4DQ1HQ3~Q1HQ1>Q1yQ1IO1Q1]Q47O1Q23Q1IO1O3Q1>Q1IQ48Q2pO3O2pB1000S4EQ1HQ1>Q1yQ1IO1Q4<Q4<O3S4FQ1HQ1>Q1yQ1IO1Q4=Q4=O3S4GQ1HQ1>Q28Q29fIO1Q29fIO1O3S4HQ1HQ1>Q2:Q2;fIO1Q2;fIO1O3S4IQ1>Q1IQ2<fIO1Q2<fIO1O3S4JO2S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2Q17Q1IQ3{Q1IQ1>Q1IQ1UQ1VQ1QQ1WQ42O1S4SO2S4Tf0O2Q1UQ4TQ1JQ2nO1O2S4UO3i2@1zpB012@Q1AQ1IQ3|O2Q4@f7O6Q4?Q4AQ4Rf6Q4?Q4BQ4QQ1AQ1IQ1YQ1IQ1[Q3Tf:O2Q3Tf:n0100000020000S4VO2Q1>Q1If9Q4VO3S4WeS4XQ4WQ1AQ1IQ1Wf<O1O2Q1>Q1If;Q1Wf<O1O3S4YeS4ZQ4YQ1HQ13Q14Q1KQ19Q1:Q1;fKO1O1O1S4[O1S4\O2S4]Q1MQ4\Q1QO2S4^Q1>Q1IQ3BQ1lQ3BQ1lQ1WQ1XQ16fLO1O1S4_O1S4`Q4`O2O2O3f?Q3]Q1MQ1KQ19Q1:Q1;fNO1O1O1O1S4aQ1QO2S4bQ1IQ1IQ23Q2rO1Q1yQ2rO1Q2wQ2xQ1IO1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ32Q3gg01NYS4cQ1IQ32Q4cQ1IQ33Q33O3O3O4Q34O7Q3<Q3>pB2122pB2123pB2124pB0125pB0126Q1IQ1IQ1>Q1If0Q1lf0Q1lf1f1O2O2O3pB1125pB1126f0Q1WQ1XQ16fPO1O1O1S4dQ15Q16fPO1O1S4eO2pB2127pB0129pB012<f1f0O2n2001000000121000000pB212:pB212;Q4?Q4CQ4PQ4XQ4WQ4ZQ4YQ1HQ4]Q4^Q13Q4`Q4`O2f?Q3]Q4bQ1IQ23Q2rO1Q1yQ2rO1Q3DQ2xQ1IO1Q3EQ3<Q3>pB2122pB2123pB2124pB0125Q1IQ13f0f0O2pB1125f0Q4dO1pB2127pB0129pB012<f1f0O2n2001000000121000000pB212:pB212;Q4?Q4DQ4OfGQ4?Q4EQ4NQ3~Q17Q1IQ1WQ1]Q2oO1O1S4fQ1IQ13f0Q3VO2pB012@f0f;f6O6Q13f;Q44O2Q4?Q1>Q1yQ1IO1Q1]Q1:Q1DQ1;fKO1O1O1S4gO1Q23Q1IO1O3Q1>Q1IQ1KQ4gO1S4hQ4\O3f6f0O1Q1>Q1If;f<O3Q1AQ1IQ1YQ1IQ1[Q3Bf=O2S4iQ3Bf=n0100000020000S4jO2Q1>Q1If<Q4jO3S4keS4lQ4kQ1AQ1IQ1Wf?O1O2Q1>Q1If>Q1Wf?O1O3S4meS4nQ4mQ1HQ13Q14Q4aO2S4oQ4bQ1>Q1If@Q14O3fBQ13Q14Q3dO2S4pQ1MQ1KQ19Q1:Q1;fQO1O1O1O1S4qQ1QO2S4rf=f7O1Q1>Q1IfBfCO3Q1IQ1Ig00K<S4sQ2rg00K\S4tg00LHS4uQ1Ig01O<S4vQ1Ig01OeQ1Ig01PFQ1OO1O2S4wg00M1S4xQ1Ig00MZS4yQ4yQ4yg00N9S4zO1O1S4{O1S4|O2S4}O3Q4uQ1IQ4xQ1IQ4{O2S4~Q4xQ1IQ4zO2S50O3S51O3g00NXS52O2Q23Q2rO1O3Q1yQ2rO1Q2sQ1IQ2sQ1IQ2vQ1IO1f2Q2uO4f1Q2vQ1IO1O4Q2xQ1IO1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ31Q1IQ1Ng004cS53Q1OO1O1O2S54Q3gQ32O4Q34O7S55Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ54Q3gQ38O4Q34O7S56Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q3:Q36Q2|O1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ32Q3gQ38O4Q34O7O8O8O8Q3<Q3>pB2122pB2123pB2124pB0125pB0126Q1IQ1IQ1>Q1If1f0O3S57Q1>Q1If2Q14O3S58Q3AQ1>Q1If3Q14O3S59pB1000pB1000pB1000pB1125pB1126f0fDfEf8f;fGO5pB2127i2A6Hcase2pB212ApB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<Q1>Q1If<Q14O3g01PdS5:Q1]Q1:Q1DQ1;fLO1O1O1S5;O1f0O2i2B1EpB212BQ17Q18Q4[Q18Q1>Q1IQ1Kf0O1Q1KQ19Q1:Q1;fLO1O1S5<O1S5=O1O3pB0120Q1AQ1IQ4\O2Q4gfHO6O4i2C3HlepB212CpB012CQ4?Q4FQ4MQ1AQ1yQ1IO1Q4<O2Q4?Q4GQ4LQ1AQ1yQ1IO1Q4=O2Q4?Q4HQ4KQ1AQ28Q29fIO1O2Q4?Q4IQ4JQ1AQ2:Q2;fIO1O2Q1AQ1IQ2<fIO1O2O4O4O4O4O4O4O4O4O4O4Q1HQ1>Q1IQ1UQ1VQ1QQ1WQ1XQ16Q3lO1S5>O1O1S5?O2Q1JQ1:Q1;Q3lO1O1S5@O1O2Q3|O3Q1HQ11Q5@O1Q1HQ1>Q1IQ15Q5>O1S5AQ1lQ3TQ1lQ5?Q3yO2O2O3Q1HQ13Q3yQ5?O2Q1HQ13Q14Q5AO2Q1HQ3~Q1HQ1>Q1yQ1IO1Q1]Q1:Q1;Q41O1O1S5BO1Q23Q1IO1O3Q1>Q1IQ1KQ5BO1Q2pO3O2pB1000Q1HQ1>Q1yQ1IO1Q26Q5>O1Q4<O3Q1HQ1>Q1yQ1IO1Q27Q5>O1Q4=O3Q1HQ1>Q28Q29Q3lO1Q29fIO1O3Q1HQ1>Q2:Q2;Q3lO1Q2;fIO1O3Q1>Q1IQ2<Q3lO1Q2<fIO1O3O2O2O2O2O2O2O2O2O2O2ei2D2E0pB012Df0O1g00EkS5CQ4>O1Q17Q18Q3rQ18Q1HQ1>Q1IQ1UQ1VQ1QQ1WQ43O1S5DO2Q1Jf0O1O2Q4UO3Q1HQ11f0O1Q1HQ1>Q1IQ45Q1lQ44Q1lQ5DQ4SO2O2O3Q1HQ13Q4SQ5DO2Q1HQ13Q14Q45O2Q1HQ13Q4fQ44O2Q1HQ1>Q1yQ1IO1Q1]f1O1Q23Q1IO1O3Q1>Q1IQ1Kf1O1Q4\O3O2pB1000Q1HQ1>Q1yQ1IO1Q26Q16fJO1O1S5EQ5EO3Q1HQ1>Q1yQ1IO1Q27Q16fJO1O1S5FQ5FO3Q1HQ1>Q28Q29fJO1Q29fJO1O3Q1HQ1>Q2:Q2;fJO1Q2;fJO1O3Q1>Q1IQ2<fJO1Q2<fJO1O3O2O2O2O2O2O2O2O2O2O2pB0120g01R6f9f;f8O3Q1>Q1IQ1WQ3nO1f9O3g01SOS5Gf:f<f9O3Q1>Q1IQ1WQ46O1Q1lf;f:O2O3g01TgS5HQ4gQ1AQ1IQ1YQ1IQ1[Q3Vf<O2Q3Vf<n0100000020000S5IO2Q1>Q1If;Q5IO3S5JeQ5JQ3YQ3XQ1HQ3]Q3^Q13Q14Q1KQ1:Q1DQ1;fNO1O1O1O1O2fAQ3cQ3ep-0Q1IQ23Q2rO1Q1yQ2rO1Q3DQ2xQ1IO1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q3;Q2zQ1IO1Q2{Q2|Q2|Q2}Q3:g00QjS5KQ2zQ1IO1Q2{Q2|Q2|Q2}f3O6O7Q36Q2|O1Q3:O8Q3<Q3>pB2122pB2123pB2124pB0125i2E4__p1pB012ES5Lp-0Q1IQ1HQ3Gf1O2Q3@pB1000pB1125pB112ES5Mf0Q13Q1KQ1:Q1DQ1;fRO1O1O1O1S5NQ3LO2Q5Nf?O3pB2127pB0129pB012<f1f0O2n2001000000121000000pB212:pB212;O2Q1>Q1IQ1JQ4gO1Q1UQ1VQ1Qf<O2Q4hO2O3Q4?Q1>Q1IQ1UQ1VQ1QQ1WQ1fQ1IQ4_Q1hQ1IQ1if<O1f>O3S5OO3O1S5PO2S5QQ1JQ1oQ1pQ1IQ1if<O1f>O3S5RQ1qQ5;O1Q1KQ5;O1O3S5SO1S5TO2Q1UQ1VQ1QQ4`O2Q1JQ5<O1O2S5UO3Q1HQ11Q5SO1S5VQ1HQ1>Q1IQ1lQ3Bf<O2S5WQ1lQ3BQ1lQ5PQ4`O2O2O3S5XQ1HQ13Q4`Q5PO2S5YQ1HQ13Q14Q5WO2S5ZQ1HQ13Q1WQ1]Q5=O1O1Q3BO2S5[Q1HQ1>Q1yQ1IO1Q1pQ1IQ1if=O1f?O3S5\Q23Q1IO1O3Q1>Q1IQ1KQ1:Q1DQ1;fMO1O1O1O1S5]Q3\O3O2pB1000S5^Q1HQ1>Q1yQ1IO1Q26Q16fLO1O1S5_Q5_O3S5`Q1HQ1>Q1yQ1IO1Q27Q16fLO1O1S5aQ5aO3S5bQ1HQ1>Q28Q29fLO1Q29fLO1O3S5cQ1HQ1>Q2:Q2;fLO1Q2;fLO1O3S5dQ1>Q1IQ2<fLO1Q2<fLO1O3S5eO2S5fO2S5gO2S5hO2S5iO2S5jO2S5kO2S5lO2S5mO2Q17Q1IQ1UQ1VQ1QQ1WQ1]Q5SO1O1O2Q1KQ5SO1S5nO2S5oQ1IQ1>Q1IQ1UQ1VQ1QQ1WQ1fQ1IQ1XQ16fMO1O1S5pQ1hQ1IQ1if=O1f?O3O3O1O2f0O2Q1UQ1VQ1QQ1WQ5pO1S5qO2Q1JQ3ZO1O2S5rO3pB012@Q17Q1IQ1UQ4`Q1WQ5OO1S5sO2S5tQ1IQ1>Q1IQ1UQ1VQ1Qf0O2S5uQ1UQ1VQ1QQ1WQ5\O1O2Q5]O2S5vO2Q5rO3pB012@Q17Q1If<Q1IQ1>Q1IQ1UQ1VQ1QQ1UQ5qf0O2S5wO2Q5vO2Q5rO3pB012@Q17Q1IQ1lf=f<O2Q1IQ1>Q1IQ1UQ1VQ1QQ1UQ5qf=O2O2Q1UQ5uQ5]O2O2Q5rO3pB012@Q4lQ4kQ4nQ4mQ1HQ4oQ4bQ1>Q1IQ1UQ1VQ1QQ1UQ1WQ1XQ16fOO1O1O1S5xf?O2S5yO2Q1UQ1VQ1QQ1lf@f?O2O2Q1KQ1:Q1DQ1;fOO1O1O1S5zO1S5{O2O2Q1UQ1VQ1QQ5xO2Q1JQ3`O1O2O3fBQ4pQ4rp-0Q1IQ1IQ1IQ1IQ1IQ1IQ4sQ2rQ4tQ4uQ1IQ4vQ1IQ4wQ4xQ1IQ4yQ4|O1O2S5|O3Q51O3Q52O2Q4sQ2rQ4tQ4uQ1IQ5|Q4uQ1IQ4vQ1IQ4wQ4~O3Q50O3O3Q52O2Q23Q2rO1O3O3Q1yQ2rO1Q2sQ1IQ2sQ1IQ2tQ1If4O2f2Q2vQ1IO1O4f1Q2sQ1IQ2sQ1IQ2tQ1If6O2f5Q2vQ1IO1O4f3Q2vQ1IO1O4O4Q2xQ1IO1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ31Q1IQ53Q1PO1O2S5}Q3gg00S1S5~Q1Ig00STS60Q1IQ37Q1IQ1QO2S61Q31Q1IQ53Q1OO1O2S62O3Q31Q1IQ1PO2S63O3O4Q34O7Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}g00H7S64Q2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ33Q3gQ38O4Q34O7O6Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ5}Q3gQ31Q1IQ53Q1NQ1OO1O1O2S65O4Q34O7Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q3;Q2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ38Q39Q33O4Q34O7S66Q5KQ2zQ1IO1Q2{Q2|Q2|Q2}f8O6O7Q36Q2|O1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ5~Q1IQ60Q1IQ61Q5~Q1IQ32Q33O3S67O3Q5~Q1IQ60Q1IQ61Q4cQ1IQ62Q33O3O3Q63O3O3Q3gQ5~Q1IQ60Q1IQ61Q32O3Q65O3O4Q34O7O8O8O8O8Q3<Q3>pB2122pB2123pB2124pB0125pB0126i2F4__x3pB012Fi2G4__x4pB012Gi2H4__x5pB012Hi2I4__x6pB012IpB012Ep-0Q1IQ1IQ1IQ1IQ1IQ1IQ1>Q1If5Q1UQ1VQ1Qf2O2f3O2O3Q58g00IBS68pB1000Q1>Q1If7f6O3Q1HQ13Q14f4O2S69f9O2Q1>Q1IQ1UQ1VQ1QQ1Uf4f5O2O2Q1UQ1VQ1QQ1lf6f5O2O2f7O2O2Q1UQ1VQ1Qf4O2f8O2O3pB1000pB1000pB1000pB1000pB1125pB1126pB112FpB112GpB112HpB112IpB112Ef0Q13fCfDO2S6:Q1JQ1:Q1DQ1;fSO1O1O1S6;O1Q1JQ1:Q1;fSO1O1S6<O1Q1KQ6;O1S6=fDfCQ1WQ1XQ16fSO1O1O1S6>f7f:fAfBO;pB2127pB0129pB012<f1f0O2n2001000010121000000pB212:pB212;Q1WQ5RO1f1O6Q5sf2O6Q5Pg01V;Q4_Q5OO2S6?O6Q1>Q1IQ1UQ5QQ5oO2Q5UO3eQ5TQ5HQ5SQ4lQ4kQ4nQ4mQ1HQ4oQ4bQ13Q14Q5{O2fBQ4pQ4rQ5LQ5Mf0Q13Q6=Q3LO2Q6=f@O3pB2127pB0129pB012<f1f0O2n2001000000121000000pB212:pB212;Q13Q14Q5nO2S6@eO2O6Q4?Q5VQ5mf9Q1HQ6@Q13Q5nQ3LO2O2eQ5VeQ4?Q5XQ5lQ17Q1IQ5tQ1IQ1>Q1IQ1lQ15Q16fMO1O1S6Af=O2S6BQ1lQ6AQ1lf0Q5qO2O2O3pB012@Q17Q1If<Q1IQ1>Q1IQ6BQ1lQ6AQ1lQ5wQ5qO2O2O3pB012@Q4lQ4kQ4nQ4mQ1HQ4oQ4bQ1>Q1IQ1lQ15Q16fOO1O1S6Cf?O2Q1lQ6CQ1lQ5yQ5xO2O2O3fBQ4pQ4rQ1IQ1IQ1IQ23Q2rO1Q1yQ2rO1Q2sQ1IQ2uf1Q2tQ1If3O2S6DO4Q2xQ1IO1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ4cQ1IQ32Q33O3S6EQ3gQ4cQ1IQ32Q4cQ1IQ5~Q1IQ62Q33O3Q62O3O3O4Q34O7Q3<Q3>pB2122pB2123pB2124pB0125pB0126pB012FQ1IQ1IQ1IQ1>Q1IQ1lf0f1O2Q1lf0Q1lQ1Uf2f1O2f2O2O2O3pB1125pB1126pB112Ff0Q6>fCQ15Q16fSO1O1O3pB2127pB0129pB012<f1f0O2n2001000000121000000pB212:pB212;Q5sf2O6Q5PQ6?O6Q4?Q5YQ5kQ17Q1IQ5tQ1IQ13Q5qf0O2pB012@Q17Q1If<Q1IQ13Q5qQ5wO2pB012@Q4lQ4kQ4nQ4mQ1HQ4oQ4bQ13Q5xQ5yO2fBQ4pQ4rp-0Q1IQ1IQ23Q2rO1Q1yQ2rO1Q2wQ2xQ1IO1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q3;Q2zQ1IO1Q2{Q2|Q2|Q2}Q66Q5KQ2zQ1IO1Q2{Q2|Q2|Q2}f4O6O7Q36Q2|O1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ32Q39Q67O4Q34O7O8Q3<Q3>pB2122pB2123pB2124pB0125pB0126pB012Ep-0Q1IQ1IQ1HQ3@f2O2Q13f1Q1Uf1f2O2O2pB1000pB1125pB1126pB112Ef0Q6:fCQ6>fBO4pB2127pB0129pB012<f1f0O2n2001000000121000000pB212:pB212;Q5sf2O6Q5PQ6?O6Q4?Q5ZQ5jQ2\Q3Bf=O2Q2^Q1MQ3Bf=O2Q13f=Q3BO2Q4iO3Q1[Q6Af>O2Q1YQ2^Q1MQ3_f?O2Q13f?Q3_O2Q1YQ1If1Q4efAn0100000020000Q1IQ1HQ3GQ13f0fBO2O2S6FQ13fCQ3hO2Q1>Q1If2fDO3pB1000S6GQ5CQ58O1S6HQ1>Q1IQ1WQ1hQ1IQ1if3O1fFO3O1f3O3S6IQ1>Q1IQ1WQ1pQ1IQ1if4O1fGO3O1Q1lfFf4O2O3S6JQ13Q14Q1lQ15Q16fVO1O1S6KQ1YQ1If7Q6KfGn0100000020000O2O2i2J5HrestpB112Ji2K6HmovedpB112KpB112DpB112ApB112>pB2121f1Q1MQ6Cf@O2Q4eQ1IQ6FQ6GQ6HQ6IQ6JQ1AQ1IQ6KO2Q1>Q1If5Q6KO3S6LeQ6LQ1AQ1IQ1WfIO1O2Q1>Q1IfHQ1WfIO1O3S6MeS6NQ6MQ1HQ13Q14Q1KQ19Q1:Q1;fXO1O1O1O1S6OO2S6PQ1MQ6OQ1QO2S6QQ13Q14Q1lQ15Q16fYO1O1S6RQ6RO2O2fLQ13Q14Q1KQ19Q1:Q1;fZO1O1O1O1O2S6SQ1MQ1KQ19Q1:Q1;f[O1O1O1O1Q1QO2S6TQ1IQ23Q2rO1Q1yQ2rO1Q3DQ2xQ1IO1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ38Q39Q4cQ1IQ32Q32O3S6UO4Q34O7Q3<Q3>pB2122pB2123pB2124pB0125Q1IQ13Q14Q1lf0f0O2S6VO2pB1125f0Q15Q16f]O1O1O1pB2127pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB012JpB012KpB012DpB012ApB012>pB2121pB012<f0O1Q13f@Q6CO2fAQ1IQ6FQ6GQ6HQ6IQ6JQ1AQ1IfGO2Q1>Q1If5fGO3S6WeQ6WQ6NQ6MQ1HQ6PQ6QQ13Q14Q1lQ6RfJO2O2fLQ6SQ6Tf9f<O1Q1>Q1If;fMO3p-0Q1IQ1IQ1IQ23Q2rO1Q1yQ2rO1Q2sQ1IQ2sQ1IQ2vQ1IO1f2Q6DO4f1Q2vQ1IO1O4Q2xQ1IO1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q3fQ36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q64Q2zQ1IO1Q2{Q2|Q2|Q2}Q56O6Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q3;Q2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ38Q39Q54O4Q34O7Q5KQ2zQ1IO1Q2{Q2|Q2|Q2}f5O6S6XO7Q36Q2|O1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ38Q39Q6EO4Q34O7O8O8O8Q3<Q3>pB2122pB2123pB2124pB0125pB0126pB012FpB012Ep-0Q1IQ1IQ1IQ13f1f0O2Q59Q68pB1000Q1HQ69f5O2Q13Q14Q1lf3f4O2O2pB1000pB1000pB1000pB1125pB1126pB112FpB112Ef0Q13f=fOO2f=fOQ15Q16f^O1O1f>f:f<O7pB2127pB212ApB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB012JpB012KpB012DpB012ApB012>pB2121pB012<f0O1n200212000001021100011000f=f9f5f4f3O5pB212=pB2120Q5ZeQ4?Q5^Q5iQ5[Q17Q1IQ1WQ1]Q3[O1O1Q1IQ13f0Q3_O2pB012@f0f>f9O6Q13f>Q6AO2f9f0O1Q1>Q1If>f?O3Q4?Q1>Q1yQ1IO1Q1pQ1IQ1if?O1fAO3Q23Q1IO1O3Q1>Q1IQ5{Q3bO3S6YQ17Q1If@Q1IQ1>Q1yQ1IO1Q1pQ1IQ1if0O1fBO3Q23Q1IO1O3pB0121g01WQQ1yQ1IO1Q1pQ1IQ1if@O1fAO3S6ZQ23Q1IO1Q5:Q6ZQ17Q1IQ1lQ1WfAO1f@O2S6[Q1IQ1>Q1If0Q14O3pB012@Q1AQ1IQ1YQ1IQ1[Q6Cf@O2Q6Cf@n0100000020000S6\O2Q1>Q1If?Q6\O3S6]eS6^Q6]Q1AQ1IQ1WfBO1O2Q1>Q1IfAQ1WfBO1O3S6_eS6`Q6_Q1HQ13Q14Q4qO2S6aQ4rQ1>Q1IQ1lQ1WfDO1Q1WfDO1O2Q14O3fEQ13Q14Q1KQ19Q6<O1O1O2S6bQ1MQ1KQ19Q1:Q1;fTO1O1O1O1Q1QO2S6cf@f7O1Q1>Q1IfEfFO3S6dQ1IQ23Q2rO1Q1yQ2rO1Q3DQ2xQ1IO1Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ6UQ3gQ38O4Q34O7Q3<Q3>pB2122pB2123pB2124pB0125Q1IQ1>Q1IQ6VQ14O3pB1125f0Q1WfIO1O1pB2127pB212ApB0129pB012<f1f0O2n2001000000121000000pB212:pB212;Q1>Q1IQ6[Q14O3eQ1WQ6ZO1Q5Gf@fAQ6^Q6]Q6`Q6_Q1HQ6aQ4rQ1HQ13Q14Q1WfDO1O2Q13Q1WfDO1Q1WfDO1O2O2fEQ6bQ6cf@f7O1Q6dp-0Q1IQ1IQ1IQ4sQ2rQ4tQ4uQ1IQ5|Q4uQ1IQ4}Q51O3O3Q52O2Q23Q2rO1O3Q1yQ2rO1Q2sQ1IQ2sQ1IQ2vQ1IO1f3Q2uO4f1Q2sQ1IQ2vQ1IO1f3Q6DO4O4Q2xQ1IO1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q55Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ31Q1IQ53Q53Q1OO1O1O2S6eQ3gQ54O4Q34O7Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q64Q2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ6eQ3gQ38O4Q34O7O6Q36Q2|O1Q2yQ2zQ1IO1Q2{Q2|Q2|Q2}Q3;Q2zQ1IO1Q2{Q2|Q2|Q2}Q2~Q2zQ1IO1Q2{Q2|Q2|Q2}Q30Q1IQ38Q39Q6eO4Q34O7Q6XO7Q36Q2|O1Q3FO8O8O8O8Q3<Q3>pB2122pB2123pB2124pB0125pB0126pB012FpB012Ep-0Q1IQ1IQ1IQ57Q1>Q1If3f2O3Q1>Q1If4Q14O3Q68pB1000Q1HQ13Q14f5O2f6O2Q1HQ69Q13f4f4O2O2pB1000pB1000pB1000pB1000pB1125pB1126pB112FpB112Ef0Q13fGfHO2fGfHQ1WfIO1f6f8f>fFO8pB2127pB212ApB0129pB012<f1f0O2n2001000000121000000pB212:pB212;Q1HQ13Q14f@O2Q13f@Q1WfAO1O2O2eO3O6O2O4Q1>Q1yQ1IO1Q23Q1IO1Q6ZO3g001HQ1yQ1IO1Q23Q1IO1Q1yQ1IO1Q1>Q1yQ1IO1f0Q23Q1IO1O3i2L1lpB012LQ1AQ1yQ1IO1Q23Q1IO1O2Q1pQ1IQ1ifAO1fBO3f0O6pB212<f?f0O6Q17Q18Q3aQ18Q1>Q1IQ1Kf0O1Q3dO3pB0120Q1AQ1IQ3bO2Q5zfLO6Q6YeO4i2M4ElenpB212MpB212CpB012CQ4?Q5`Q5hQ1AQ1yQ1IO1Q5_O2Q4?Q5bQ5gQ1AQ1yQ1IO1Q5aO2Q4?Q5cQ5fQ1AQ28Q29fLO1O2Q4?Q5dQ5eQ1AQ2:Q2;fLO1O2Q1AQ1IQ2<fLO1O2O4O4O4O4O4O4O4O4O4O4i2N3Hz2pB212NpB212JpB212KQ1HQ1>Q1IQ1UQ1VQ1QQ1WQ3oO1S6fO2Q1JQ3rO1O2Q3|O3Q1HQ11Q3rO1Q1HQ1>Q1IQ3pQ1lQ3TQ1lQ6fQ3yO2O2O3Q1HQ13Q3yQ6fO2Q1HQ13Q14Q3pO2Q1HQ3~Q1HQ1>Q1yQ1IO1Q1]Q49O1Q23Q1IO1O3Q1>Q1IQ1KQ49O1Q2pO3O2pB1000Q4NO2O2O2O2O2O2eQ1:Q3sO1Q1CQ3rQ3kO2O6Q1HQ1>Q1IQ1UQ1VQ1QQ1WQ1XQ16Q3tO1S6gO1O1S6hO2Q1JQ1:Q1;Q3tO1O1S6iO1O2Q3|O3Q1HQ11Q6iO1Q1HQ1>Q1IQ15Q6gO1S6jQ1lQ3TQ1lQ6hQ3yO2O2O3Q1HQ13Q3yQ6hO2Q1HQ13Q14Q6jO2Q1HQ3~Q1HQ1>Q1yQ1IO1Q1]Q1:Q1;Q4:O1O1S6kO1Q23Q1IO1O3Q1>Q1IQ1KQ6kO1Q2pO3O2pB1000Q1HQ1>Q1yQ1IO1Q26Q6gO1Q4<O3Q1HQ1>Q1yQ1IO1Q27Q6gO1Q4=O3Q1HQ1>Q28Q29Q3tO1Q29fIO1O3Q1HQ1>Q2:Q2;Q3tO1Q2;fIO1O3Q1>Q1IQ2<Q3tO1Q2<fIO1O3O2O2O2O2O2O2O2O2O2O2epB012Df0O1i2O1ri2P1ei2Q1nn10212012O01021112P1112QpB2120pB212OpB212Ai2R9Hpd_flushpB212Ri2S4HvfbpB212Si2T4HzfbpB212TpB212>pB2121i2U4len0pB212Ui2V2pdpB212Vi2W4Hpd0pB212Wi2X4Hfv8pB012Xi2Y3HfvpB012Yf1f0O2n2001000010121000000pB012<i2Z3HfzpB012Zf1f0O2n2001000010121000000i2[1apB212[i2\3HfbpB212\Q1HQ1>Q1IQ1UQ1VQ1QQ1WQ1XQ16Q1YQ10Q1ZQ1YQ1IQ1[Q15Q16f2O1O1S6lQ1WQ1]Q1FO1S6mO1S6nO2Q6lQ6nn0100000020000S6oQ14O2Q1cQ1Ef2O2Q1dQ1eQ1fQ1IQ1XQ16f2O1O1S6pQ1hQ1IQ1iQ6oO1S6qQ6mO3O3Q1kQ1lQ6lQ6oO2Q1mQ1UQ1nQ16f2O1O1Q6oO2Q16f2O1O2O2O2Q1cQ1BQ1oQ1pQ1IQ6qQ6mO3Q1qQ1FO1Q1KQ1FO1O3Q1EO2f2O2O2n0100000020001S6rO1S6sO1O1S6tO2Q1JQ1:Q1;Q6rO1O1S6uO1O2Q1UQ1VQ1QQ1WQ6pO1S6vO2Q1JQ1<O1O2S6wO3Q1HQ11Q6uO1Q1HQ1>Q1IQ15Q6sO1S6xQ1lQ6lQ1lQ6tQ6vO2O2O3Q1HQ13Q6vQ6tO2Q1HQ13Q14Q6xO2Q1HQ13Q1WQ1]Q1=O1O1Q6lO2S6yQ1HQ1>Q1yQ1IO1Q1]Q1:Q1;Q1YQ10Q1ZQ1YQ1IQ1[Q15Q16f3O1O1S6zQ1WQ1]Q1:Q1DQ1;f3O1O1S6{O1S6|O1S6}O1S6~O2Q6zQ6~n0100000020000S70Q14O2Q1cQ6{f3O2Q1dQ1eQ1fQ1IQ1XQ16f3O1O1Q1hQ1IQ1iQ70O1S71Q6}O3O3Q1kQ1lQ6zQ70O2Q1mQ1UQ1nQ16f3O1O1Q70O2Q16f3O1O2O2O2Q1cQ1BQ1oQ1pQ1IQ71Q6}O3Q1qQ6|O1Q1KQ6|O1O3Q6{O2f3O2O2n0100000020001O1O1S72O1Q23Q1IO1O3Q1>Q1IQ1KQ72O1Q1LO3O2pB1000Q1HQ1>Q1yQ1IO1Q26Q6sO1Q26Q16f2O1O1S73O3Q1HQ1>Q1yQ1IO1Q27Q6sO1Q27Q16f2O1O1S74O3Q1HQ1>Q28Q29Q6rO1Q29f2O1O3Q1HQ1>Q2:Q2;Q6rO1Q2;f2O1O3Q1>Q1IQ2<Q6rO1Q2<f2O1O3O2O2O2O2O2O2O2O2O2O2eQ1HQ1>Q1IQ1UQ1VQ1QQ1WQ1XQ16g01WmS75f2O1O1S76O1O1S77O2Q1JQ1:Q1;Q75f2O1O1O1S78O1O2Q6wO3Q1HQ11Q78O1Q1HQ1>Q1IQ15Q76O1S79Q1lQ6lQ1lQ77Q6vO2O2O3S7:Q1HQ13Q6vQ77O2S7;Q1HQ13Q14Q79O2S7<Q1HQ6yQ1HQ1>Q1yQ1IO1Q1]Q1:Q1;Q75f3O1O1O1S7=O1Q23Q1IO1O3Q1>Q1IQ1KQ7=O1Q1LO3O2pB1000Q1HQ1>Q1yQ1IO1Q26Q76O1Q73O3Q1HQ1>Q1yQ1IO1Q27Q76O1Q74O3Q1HQ1>Q28Q29Q75f2O1O1Q29f2O1O3Q1HQ1>Q2:Q2;Q75f2O1O1Q2;f2O1O3Q1>Q1IQ2<Q75f2O1O1Q2<f2O1O3O2O2O2O2S7>O2O2O2O2O2O2eQ1HQ1>Q1Ig01YQS7?Q75f2O1O1Q7?f2O1O3Q1HQ11Q12Q75f2O1O1O1Q1HQ7:Q1HQ7;Q1HQ7<Q1HQ13Q1WQ1]Q19Q12f2O1O1O1O1Q6lO2Q1HQ1>Q1yQ1IO1Q1]Q12Q75f3O1O1S7@O1Q23Q1IO1O3Q1>Q1IQ1KQ7@O1Q1KQ19Q12f3O1O1O1O3O2pB1000Q7>O2O2O2O2O2O2ei2]4HavopB012]i2^2HbpB012^i2_1spB012_o").
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions flush_pending_acct.
Print Assumptions zbits_windup.
Print Assumptions zbits_send_bits.
Print Assumptions ceil8_add_le.
