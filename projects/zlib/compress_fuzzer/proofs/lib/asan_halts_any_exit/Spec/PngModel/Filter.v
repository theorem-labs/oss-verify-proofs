(* SPDX-License-Identifier: MIT *)

(** * Spec.PngModel.Filter — transcription of libpng-1.6.43's row filters.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends only on
    [Spec.PngModel.Base] and Stdlib.

    Sources ([libpng-1.6.43/]):

    - [pngrutil.c:3930-3946]  [png_read_filter_row_sub]
    - [pngrutil.c:3948-3962]  [png_read_filter_row_up]
    - [pngrutil.c:3964-3988]  [png_read_filter_row_avg]
    - [pngrutil.c:3990-4038]  [png_read_filter_row_paeth_1byte_pixel]
    - [pngrutil.c:4041-4102]  [png_read_filter_row_paeth_multibyte_pixel]
    - [pngrutil.c:4104-4128]  [png_init_filter_functions]
    - [pngrutil.c:4130-4145]  [png_read_filter_row]
    - [pngwutil.c:2278-2537]  [png_setup_{sub,up,avg,paeth}_row{,_only}]
    - [pngwutil.c:2548-2734]  [png_write_find_filter]
    - [pngwutil.c:1930-1975]  [png_write_start_row]'s filter-set narrowing
    - [pngwutil.c:824-831]    [png_write_IHDR]'s [do_filter] default

    ** Which variants the delivered binary reaches

    [png_init_filter_functions] ([pngrutil.c:4104]) installs
    [png_read_filter_row_paeth_1byte_pixel] when [bpp == 1] and
    [png_read_filter_row_paeth_multibyte_pixel] otherwise; BOTH are in the
    binary as local symbols (0x2623c size 0xa4 and 0x262e0 size 0xd0), so
    both are transcribed.  [PNG_FILTER_OPTIMIZATIONS] ([pngrutil.c:4118])
    is a configure-time hook for arm / intel / mips / powerpc / loongarch
    only — riscv64 has none and the binary has no such symbol, so the
    generic C above is what runs.  [PNG_USE_ABS] is defined nowhere in the
    tree, so the [? :] arms of [pa]/[pb]/[pc] are the compiled ones; they
    are numerically [abs] either way.

    ** Bug-for-bug item: two different Paeth formulations in one library

    The WRITE side ([pngwutil.c:2478] and the identical [:2528]) uses the
    textbook predictor
      [p = (pa <= pb && pa <= pc) ? a : (pb <= pc) ? b : c].
    The READ side ([pngrutil.c:4020-4032] and [:4064-4076]) uses an
    optimised running minimum instead:
      [if (pb < pa) { pa = pb; a = b; }   if (pc < pa) a = c;]
    — note [pa] is overwritten, so the second test is against [min pa pb].
    Both are transcribed ([paeth_spec], [paeth_opt]) and
    [paeth_opt_eq_spec] proves them equal; that equality is exactly what
    the round-trip obligation consumes.  A third quirk: the 1-byte-pixel
    reader keeps [a] and [c] in REGISTERS across trips and masks [a] only
    at the top of the next trip ([pngrutil.c:4008]); [rf_paeth1_dec]
    proves that register-carrying loop equal to the uniform body.

    ** Bug-for-bug item: the encoder's early-out leaves [try_row] partial

    Each [png_setup_*_row] breaks as soon as its running sum exceeds
    [lmins] ([pngwutil.c:2309], [:2356], [:2412], [:2489]), leaving the
    rest of [try_row] holding whatever the PREVIOUS candidate wrote.  That
    is safe only because a broken-out sum is [> lmins = mins], so the
    filter cannot then be selected: [setup_complete] is that argument, and
    it is why the heuristic's sums never need a semantic meaning.  Note also that the PAETH arm of
    [png_write_find_filter] ([pngwutil.c:2727-2735]) omits the
    [mins = sum] its three siblings perform — harmless only because PAETH
    is tried last.  Transcribed as written ([ff_step]'s [upd_mins]).

    ** Row 0

    [png_write_start_row] allocates [prev_row] with [png_calloc]
    ([pngwutil.c:1974]) and the reader zero-fills its own, so row 0's
    previous row is all zeros.  A [list Z] shorter than the row (in
    particular [[]]) models that exactly: [nthz] reads 0 past the end
    ([nthz_nil]).  The round-trip theorem is stated for an ARBITRARY
    [prev], so row 0 is the [prev = []] instance.

    Validated against the release binary. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Filter () := "I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3absC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3ltbI47Corelib4Init9Datatypes4bool00K47Corelib4Init5Logic2eq01I47Corelib4Init5Logic2eq00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebK47Corelib4Init9Datatypes4bool01C47Corelib4Init5Logic9False_indI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z8abs_specI47Corelib4Init5Logic2or00K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3oppK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z6leb_gtK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z6ltb_geK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K47Corelib7Numbers7BinNums1Z02K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr06C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6Filter9paeth_optC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6Filter:paeth_spec".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** Constants *)

(** [png.h:1475-1480]: the byte stored in the filter position. *)
Definition PF_NONE  : Z := 0.
Definition PF_SUB   : Z := 1.
Definition PF_UP    : Z := 2.
Definition PF_AVG   : Z := 3.
Definition PF_PAETH : Z := 4.
Definition PF_LAST  : Z := 5.

(** [png.h:1463-1470]: the bitmask in [png_ptr->do_filter]. *)
Definition FB_NONE  : Z := 8.
Definition FB_SUB   : Z := 16.
Definition FB_UP    : Z := 32.
Definition FB_AVG   : Z := 64.
Definition FB_PAETH : Z := 128.
Definition FB_ALL   : Z := 248.   (* PNG_ALL_FILTERS *)

(** [size_t] on riscv64. *)
Definition PNG_SIZE_MAX : Z := 18446744073709551615.

(** ** Row access

    A row is a [list Z] of bytes.  Reading before the start of a row, or
    past its end, yields 0 — which is what libpng's separate
    "first [bpp] bytes" loops compute (see [pred_*_first]) and what a
    [png_calloc]ed previous row holds. *)
Definition nthz (l : list Z) (i : Z) : Z :=
  if Z.ltb i 0 then 0 else nth (Z.to_nat i) l 0.

Lemma nthz_neg : forall l i, i < 0 -> nthz l i = 0.
Proof. intros l i H; unfold nthz; now rewrite (proj2 (Z.ltb_lt i 0) H). Qed.

Lemma nthz_nil : forall i, nthz [] i = 0.
Proof. intro i; unfold nthz; destruct (Z.ltb i 0); [reflexivity | now destruct (Z.to_nat i)]. Qed.

Lemma nthz_cons0 : forall v l, nthz (v :: l) 0 = v.
Proof. reflexivity. Qed.

Lemma nthz_nonneg : forall l i, (forall x, In x l -> 0 <= x) -> 0 <= nthz l i.
Proof.
  intros l i H; unfold nthz; destruct (Z.ltb i 0); [lia|].
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length l)) as [Hlt|Hge].
  - apply H, nth_In, Hlt.
  - rewrite nth_overflow by exact Hge; lia.
Qed.

(** ** The Paeth predictor, in libpng's two formulations *)

(** [pngwutil.c:2464-2478] — the write side, i.e. the textbook PNG
    predictor with ties favouring a, then b. *)
Definition paeth_spec (a b c : Z) : Z :=
  let p  := b - c in
  let q  := a - c in
  let pa := Z.abs p in
  let pb := Z.abs q in
  let pc := Z.abs (p + q) in
  if andb (Z.leb pa pb) (Z.leb pa pc) then a
  else if Z.leb pb pc then b else c.

(** [pngrutil.c:4013-4032] — the read side's running-minimum form. *)
Definition paeth_opt (a b c : Z) : Z :=
  let p   := b - c in
  let q   := a - c in
  let pa  := Z.abs p in
  let pb  := Z.abs q in
  let pc  := Z.abs (p + q) in
  let pa' := if Z.ltb pb pa then pb else pa in   (* if (pb < pa) pa = pb; *)
  let a'  := if Z.ltb pb pa then b  else a  in   (*              a  = b;  *)
  if Z.ltb pc pa' then c else a'.                (* if (pc < pa) a  = c;  *)

Lemma paeth_opt_eq_spec : forall a b c, paeth_opt a b c = paeth_spec a b c.
Proof.
  ltac2:(KReplay.run1 (kr_t_Filter ()) [] "p%1p%2p%3p%4p%5p'2g0000S10Q10Q10g000NS11g000kS12f1f0O2O1Q10Q11Q12f3f1O2O1Q10Q11g001HS13Q12f3f2O2Q12f4f2O2O2O1Q10g001eS14f1f2O2g002BS15g002bS16Q15f0O2S17g003<S18Q15Q14f2f3O2f0O3Q15Q18Q15Q14f4f5O2f0O3S19Q18Q10Q15Q10Q14f4Q15Q10f1f5f6n0100000020000O2f7Q15Q10f1f8f9n0100000020000n0100000020000Q15Q10g003VS1:g0044S1;f6f5O2Q1;f6f4O2O2f9Q15Q10Q1;f5f4O2f8f7n0100000020000n0100000020000O3i202E1pB1120f1Q18Q15Q14f3f4O2S1<g004QS1=O3Q1<Q15Q17Q19Q15Q18Q15Q14f6f7O2f0O3S1>Q18Q10Q15Q10f1f:f;n0100000020000Q15Q10Q1:Q1;f9f8O2Q1;f9f7O2O2f<Q15Q10Q1;f8f7O2f;f:n0100000020000n0100000020000S1?O3i212E2pB1121f1Q18Q15Q14f5f6O2S1@Q1=O3S1AQ14f6f8O2S1BQ15Q17Q18Q15Q14f7f9O2S1Cf0O3S1DQ15Q18Q15Q14f9f;O2f0O3S1EQ18Q10f=Q15Q10Q1:Q1;f<f;O2S1FQ1;f<f:O2O2f?Q15Q10Q1;f;f:O2S1Gf>f=n0100000020000n0100000020000S1HO3i222E3pB1122f1Q18Q15Q14f8f:O2S1IQ1=O3S1JQ1GQ15Q17Q18Q15Q1Ff0O3S1KQ15Q18Q15Q1;f>f=O2S1Lf0O3S1MQ18Q10f@Q15Q10Q1:f1Q1;f?f=O2S1NO2fBQ15Q10Q1LfAf@n0100000020000n0100000020000S1OO3i232E4pB1123S1Pf1Q18Q15Q1;f=f<O2S1QQ1=O3S1RQ1;f>f<O2S1SQ15Q17Q18Q15Q1Nf0O3S1TQ15Q18Q15Q1;fAf?O2f0O3S1UQ18Q10fCQ15Q10Q1:Q1=f1O2fEQ15Q10Q1;fAf@O2S1VfDfCn0100000020000S1Wn0100000020000S1XO3i242E5pB1124S1Yf1Q18Q15Q1;f@f>O2S1ZQ1=O3S1[Q1;f@f?O2S1\Q15Q17Q18Q15Q1Vf0O3S1]Q15Q18Q15Q1;fCfBO2f0O3S1^Q18Q10fFQ15Q10Q1:Q1=Q1=O2S1_fHQ15Q10f1fGfFn0100000020000S1`n0100000020000S1aO3i252E6pB1125S1bf1Q18Q15Q1;fBfAO2S1cQ1=O3S1dg0051S1eQ18Q10fEfGO3S1fQ10Q10g005PS1gQ18Q15Q14f1f0O2S1hQ1=O3g005kS1if2f1O2S1jpB1000S1kQ1if1f0O2S1lQ18Q15Q14f2f1O2S1mQ1=O3S1npB1000Q1nQ1if3f2O2pB1000g006Gf1f0O2f1n2001000000120000000i261mpB0126i271npB0127S1oQ10Q10Q1kpB1126pB1127S1pf0fCfEf:O3S1qQ1ifCfEO2S1rQ1oQ1pf0fEfFf?O3S1sQ1ifEfFO2S1tQ1oQ1pf0fHfIfDO3S1uQ1ifHfIO2S1vQ10Q10Q1gQ18Q15Q1;f1f0O2S1wQ1=O3g006gS1xf2f1O2pB1000S1yQ1xf1f0O2S1zQ18Q15Q1;f2f1O2S1{Q1=O3S1|pB1000Q1|Q1xf3f2O2pB1000g007Cf1f0O2f1n2001000000120000000pB0126pB0127S1}Q10Q10Q1ypB1126pB1127S1~f0fJfIf7O3S20Q1xfJfIO2S21Q1}Q1~f0fMfKf<O3S22Q1xfMfKO2S23Q1}Q1~f0fOfNfAO3S24Q1xfOfNO2S25Q16Q10Q11Q13Q12fRfQO2Q12fSfQO2O2O1S26O2Q18Q10fNQ26O3S27eS28Q27Q16Q10Q11Q12fTfRO2O1S29O2Q18Q10fPQ29O3S2:eS2;Q2:Q16Q10Q11Q12fTfSO2O1S2<O2Q18Q10fRQ2<O3S2=eS2>Q2=g007cS2?Q12fUfTO2S2@O1S2Ag008ES2BQ1gQ1xg008_S2CQ2@O2Q18Q10Q11Q2@O1S2DQ2@O3O2Q1gQ1iQ2@Q2CO2Q18Q10Q2Dg009=S2EQ2@O1O3O2O2S2FQ11Q12fVfUO2O1S2GQ10Q2?Q12fXfVO2S2HO1S2IQ2BQ1gQ1xQ2CQ2HO2Q18Q10Q11Q2HO1S2JQ2HO3O2Q1gQ1iQ2HQ2CO2Q18Q10Q2JQ2EQ2HO1O3O2O2S2KQ11Q12fYfWO2O1S2LQ10Q2?Q13Q12fYfXO2Q12fZfXO2O2S2MO1S2NQ2BQ1gQ1xQ2CQ2MO2Q18Q10Q11Q2MO1S2OQ2MO3O2Q1gQ1iQ2MQ2CO2Q18Q10Q2OQ2EQ2MO1O3O2O2S2PQ11Q13Q12fZfYO2Q12f[fYO2O2O1S2QQ10p-0Q10Q10g009ZS2Rg00::S2SO1g00:fS2TQ2SO1g00;FS2UQ10g00;dS2VQ10f2O2S2Wf1g00<BS2XQ10O1O4S2Yg00<`S2ZQ10O1g00=>S2[g00=bS2\Q10O1g00>MS2]g00>lS2^Q2^g00?LS2_g00?lS2`Q2\Q10O1Q2]Q2^Q2^Q2_g00@PS2aQ10g00A;S2bQ10g00A^S2cg00BCS2dO1O2S2eg00BhS2fQ2bQ10Q2dO2S2gO4g00COS2hO7g00CoS2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2gg00DQS2jQ2eO4Q2hO7Q2iQ2^O1g00E8S2kQ2\Q10O1Q2]Q2^Q2^Q2_f4O6S2lO8O8g00E\Q2\Q10O1Q2_O2S2mg00F>f0f2Q16Q15Q1=O2Q18Q15g00G0f0f2O2Q1=O3dg00G\Q10Q2Cf1O3O4S2ni284__ffpB2128i298__varmappB2129i2:5__witpB212:i2;4__x1pB012;i2<4__x2pB012<i2=4__p1pB012=S2op-0Q10Q10Q1zQ1if1f2O2S2pf4pB1000pB1000pB112;pB112<pB112=S2qf0g00H;S2rfZfYf:f@O5i2>7__arithpB212>i2?2z9pB212?i2@2H9pB212@i2A2z8pB212Ai2B2H8pB212Bi2C2z7pB212Ci2D2H7pB212Di2E5heq_xpB212Ei2F5heq_ypB212Fi2G5heq_zpB212GpB2123i2H1HpB212HpB2124pB212HpB2125pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q18Q10fEQ15Q10Q1_fGfFn0100000020000S2sO3S2tepB0125Q18Q15Q1cg00HXS2uO3S2vQ1eQ1fQ1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ1oQ1pQ1uQ1vQ1}Q1~f0fKfIf:O3S2wQ1xfKfIO2S2xQ1}Q1~f0fMfLf?O3S2yQ1xfMfLO2S2zQ10Q10Q1gQ18Q15Q1wQ2uO3Q2ppB1000S2{Q1if0f1O2Q18Q15Q1{Q2uO3S2|pB1000Q2|Q1if2f3O2pB1000g00I8f1f0O2f1n2001000000120000000i2I1ypB012Ii2J1xpB012JS2}Q10Q10Q2{pB112IpB112JS2~f0fNfMf;O3S30Q1ifMfNO2S31Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q2oQ2qf0Q2rfZfYf<f@O5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GS32pB2125pB212HpB2123pB212HpB2124pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q18Q10fEQ15Q10Q1_fGfEn0100000020000S33O3S34epB0125i2K1bn0112K00020101f0O1pB2125i2L2b0pB212LpB0124Q18Q15Q1ZQ2uO3S35Q1\Q15Q17Q1]Q15Q1^Q18Q10fFQ15Q10Q1:Q1=Q2uO2S36fHQ1`n0100000020000S37O3pB1125S38f1Q1dQ1eQ18Q10fEfFO3S39Q1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ1oQ1pQ1uQ1vQ1}Q1~Q20Q21Q1}Q1~Q2yQ2zQ2}Q2~f0fOfMf>O3S3:Q1ifMfOO2S3;Q32pB2124pB212HpB2123pB212HpB2125pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q18Q10fEQ15Q10Q36fGfFn0100000020000S3<O3S3=epB0125Q2vQ16Q10fEO2S3>Q18Q10fEQ15Q10Q36fGfEn0100000020000S3?O3epB0125S3@n0112K00020100f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123Q18Q15Q1QQ2uO3S3AQ1SQ15Q17Q1TQ15Q1UQ18Q10fCQ15Q10Q1:Q2uf1O2fEQ1Wn0100000020000S3BO3pB1124S3Cf1Q1[Q1\Q15Q17Q1]Q15Q1^Q18Q10fFQ15Q10Q1:Q2uQ1=O2S3DfHQ1`n0100000020000S3EO3pB1125S3Ff1Q1dQ1eQ39Q1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ1oQ1pQ1uQ1vQ1}Q1~Q20Q21Q1}Q1~Q22Q23Q2}Q2~Q24Q1ifNfOO2S3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10p-0Q10Q10Q2RQ2SO1Q2TQ2SO1Q2UQ10Q2VQ10f1O2f2Q2WO4S3HQ2ZQ10O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2eQ2fQ2bQ10g00IXS3IQ2dO1O2S3JO4Q2hO7S3KQ2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q3JQ2jQ2eO4Q2hO7S3LQ2iQ2^O1Q2lO8O8Q2mQ2npB2128pB2129pB212:pB012;pB012<pB012=S3Mp-0Q10Q10Q1xf0f1O2S3NQ1jf4pB1000pB1000pB112;pB112<pB112=S3Of0Q2rfXfZf<fDO5S3PpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q18Q10fEQ15Q10Q3DfGfFn0100000020000S3QO3S3RepB0125Q2vQ3>Q18Q10fEQ15Q10Q3DfGfEn0100000020000S3SO3epB0125S3Tn0112K00020100f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q1^Q18Q10fFQ15Q10Q1:Q2uQ2uO2S3UfHQ1`n0100000020000S3VO3pB1125S3Wf1Q1dQ1eQ39Q1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ1oQ1pQ1uQ1vQ1}Q1~Q20Q21Q2}Q2~Q22Q1ifKfMO2S3XQ2}Q2~Q24Q3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10p-0Q10Q10Q2RQ2SO1Q2TQ2SO1Q2UQ10Q2XQ10O1f1Q2WO4S3YQ2ZQ10O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2gQ2fQ3JO4Q2hO7S3ZQ2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q3JQ2jQ2gO4Q2hO7S3[Q2iQ2^O1Q2lO8O8Q2mQ2npB2128pB2129pB212:pB012;pB012<pB012=S3\Q3Of0Q2rfXfYf>fBO5S3]pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q18Q10fEQ15Q10Q3UfGfFn0100000020000S3^O3S3_epB0125Q2vQ3>Q18Q10fEQ15Q10Q3UfGfEn0100000020000S3`O3epB0125S3an0112K00020100f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123n0112K00020101f0O1pB2123pB212LpB0122Q18Q15Q1IQ2uO3S3bQ1GQ15Q17Q1KQ15Q1Pf1Q1RQ1SQ15Q17Q1TQ15Q1Yf1Q1[Q1\Q15Q17Q1]Q15Q1bf1Q1dQ1eQ1fQ1oQ1pf0fCfDf=O3S3cQ1ifCfDO2S3dQ1oQ1pf0fFfGfBO3S3eQ1ifFfGO2S3fQ10Q10Q1gQ18Q15Q1hQ2uO3Q1xf1f2O2S3gpB1000S3hQ3NQ18Q15Q1mQ2uO3S3ipB1000Q3iQ1xf2f3O2pB1000g00J=f1f0O2f1n2001000000120000000pB012IpB012JS3jQ10Q10Q3hpB112IpB112JS3kf0fGfIf>O3S3lQ1xfIfGO2S3mQ1}Q1~Q20Q21Q1}Q1~Q22Q23Q1}Q1~Q24Q25Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q2oQ2qf0Q2rfZfYf:fBO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HS3npB2122pB212HpB2120pB212HpB2121pB212HO2Q2tepB0125Q2vQ1eQ1fQ1oQ1pQ3cQ3dQ1oQ1pQ3eQ3fQ3jQ3kQ3lQ3mQ1}Q1~Q2wQ2xQ1}Q1~Q2yQ2zQ2}Q2~Q30Q31Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q2oQ2qf0Q2rfZfYf<fBO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GS3opB2125pB212HpB2123pB212HpB2124pB212HS3ppB2122pB212HpB2120pB212HpB2121pB212HO2Q34epB0125n0112K00020101f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q38f1Q1dQ1eQ39Q1oQ1pQ3cQ3dQ1oQ1pQ3eQ3fQ3jQ3kQ3lQ3mQ1}Q1~Q20Q21Q1}Q1~Q2yQ2zQ2}Q2~Q3:Q3;Q3opB2124pB212HpB2123pB212HpB2125pB212HpB2122pB212HpB2120pB212HpB2121pB212HO2Q3=epB0125Q3@n0112K00020100f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123Q3AQ1SQ15Q17Q1TQ15Q3Cf1Q1[Q1\Q15Q17Q1]Q15Q3Ff1Q1dQ1eQ39Q1oQ1pQ3cQ3dQ1oQ1pQ3eQ3fQ3jQ3kQ3lQ3mQ1}Q1~Q20Q21Q1}Q1~Q22Q23Q2}Q2~Q24Q3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q3\Q3Of0Q2rfXfYf>fDO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HpB2122pB212HpB2120pB212HpB2121pB212HO2Q3RepB0125Q3Tn0112K00020100f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q3Wf1Q1dQ1eQ39Q1oQ1pQ3cQ3dQ1oQ1pQ3eQ3fQ3jQ3kQ3lQ3mQ1}Q1~Q20Q21Q2}Q2~Q22Q3XQ2}Q2~Q24Q3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10p-0Q10Q10Q2RQ2SO1Q2TQ2SO1Q3HQ2ZQ10O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q3LQ2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q3KQ2iQ2^O1Q2lO8O8Q2mQ2npB2128pB2129pB212:pB012;pB012<pB012=S3qp-0Q10Q10Q1lQ3gf4pB1000pB1000pB112;pB112<pB112=S3rf0Q2rfXfZf<f@O5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HpB2122pB212HpB2120pB212HpB2121pB212HO2Q3_epB0125Q3an0112K00020100f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123n0112K00020101f0O1pB2123pB212LpB0122n0112K00020101f0O1pB2122pB212LpB0121Q18Q15Q1@Q2uO3S3sQ1BQ15Q17Q1DQ15Q1EQ18Q10f>Q1HO3pB1122f1Q1JQ1GQ15Q17Q1KQ15Q1MQ18Q10fAQ1OO3pB1123S3tf1Q1RQ1SQ15Q17Q1TQ15Q1UQ18Q10fDQ1XO3pB1124S3uf1Q1[Q1\Q15Q17Q1]Q15Q1^Q18Q10fGQ1aO3pB1125S3vf1Q1dQ1eQ18Q10fFfGO3S3wQ1oQ1pQ1qQ1rQ1oQ1pQ3eQ3fQ3jQ3kf0fGfHfAO3S3xQ1xfHfGO2S3yQ3npB2121pB212HpB2120pB212HpB2122pB212HO2Q18Q10fFQ2sO3S3zepB0125Q2vQ1eQ3wQ1oQ1pQ1qQ1rQ1oQ1pQ3eQ3fQ3jQ3kQ3xQ3yQ3ppB2121pB212HpB2120pB212HpB2122pB212HO2Q18Q10fFQ33O3S3{epB0125n0112K00020101f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q1^Q18Q10fGQ37O3pB1125S3|f1Q1dQ16Q10fFO2S3}Q18Q10fFQ3<O3epB0125S3~Q2vQ1eQ18Q10fFfEO3S40Q1oQ1pQ1qQ1rQ1oQ1pQ3eQ3fQ3jQ3kQ3xQ3yQ1}Q1~f0fKfJf=O3S41Q1xfKfJO2S42Q2}Q2~f0fLfKf9O3S43Q1ifKfLO2S44Q2}Q2~Q3:Q3;Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q2oQ2qf0Q2rfZfYf>fBO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2124pB212HpB2125pB212HpB2123pB212HpB2121pB212HpB2120pB212HpB2122pB212HO2Q18Q10fFQ3?O3S45epB0125n0112K00020001f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123Q3AQ1SQ15Q17Q1TQ15Q1UQ18Q10fDQ3BO3pB1124S46f1Q1[Q1\Q15Q17Q1]Q15Q1^Q18Q10fGQ3EO3pB1125S47f1Q1dQ3}Q18Q10fFQ3QO3epB0125S48Q2vQ1eQ40Q1oQ1pQ1qQ1rQ1oQ1pQ3eQ3fQ3jQ3kQ3xQ3yQ1}Q1~Q2wQ2xQ2}Q2~Q43Q44Q2}Q2~Q24Q3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q3MQ3Of0Q2rfXfZf>fDO5S49pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2125pB212HpB2124pB212HpB2121pB212HpB2120pB212HpB2122pB212HO2Q18Q10fFQ3SO3S4:epB0125n0112K00020001f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q1^Q18Q10fGQ3VO3pB1125S4;f1Q1dQ3}Q18Q10fFQ3^O3epB0125S4<Q2vQ1eQ40Q1oQ1pQ1qQ1rQ1oQ1pQ3eQ3fQ3jQ3kQ3xQ3yQ2}Q2~Q20Q1ifIfJO2S4=Q2}Q2~Q22Q3XQ2}Q2~Q24Q3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10p-0Q10Q10Q2RQ2SO1Q2TQ2SO1Q3YQ2ZQ10O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q3[Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q3ZQ2iQ2^O1Q2lO8O8Q2mQ2npB2128pB2129pB212:pB012;pB012<pB012=S4>Q3rf0Q2rfXfYf>f@O5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HpB2121pB212HpB2120pB212HpB2122pB212HO2Q18Q10fFQ3`O3S4?epB0125n0112K00020001f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123n0112K00020101f0O1pB2123pB212LpB0122Q3bQ1GQ15Q17Q1KQ15Q3tf1Q1RQ1SQ15Q17Q1TQ15Q3uf1Q1[Q1\Q15Q17Q1]Q15Q3vf1Q1dQ1eQ3wQ1oQ1pf0fDfEf@O3S4@Q1ifDfEO2S4AQ3jQ3kf0fEfGf<O3S4BQ1xfGfEO2S4CQ3jQ3kQ3xQ3yQ1}Q1~Q20Q21Q1}Q1~Q22Q23Q1}Q1~Q24Q25Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q2oQ2qf0Q2rfZfYf:fDO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HpB2121pB212HpB2122pB212HpB2120pB212HO2Q3zepB0125Q2vQ1eQ3wQ1oQ1pQ4@Q4AQ3jQ3kQ4BQ4CQ3jQ3kQ3xQ3yQ1}Q1~Q2wQ2xQ1}Q1~Q2yQ2zQ2}Q2~Q30Q31Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q2oQ2qf0Q2rfZfYf<fDO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2125pB212HpB2123pB212HpB2124pB212HpB2121pB212HpB2122pB212HpB2120pB212HO2Q3{epB0125n0112K00020101f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q3|f1Q3~Q2vQ1eQ40Q1oQ1pQ4@Q4AQ3jQ3kQ4BQ4CQ3jQ3kQ3xQ3yQ1}Q1~Q41Q42Q2}Q2~Q43Q44Q2}Q2~Q3:Q3;Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q2oQ2qf0Q2rfZfYf>fDO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2124pB212HpB2125pB212HpB2123pB212HpB2121pB212HpB2122pB212HpB2120pB212HO2Q45epB0125n0112K00020001f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123Q3AQ1SQ15Q17Q1TQ15Q46f1Q1[Q1\Q15Q17Q1]Q15Q47f1Q48Q2vQ1eQ40Q1oQ1pQ4@Q4AQ3jQ3kQ4BQ4CQ3jQ3kQ3xQ3yQ1}Q1~Q2wQ2xQ2}Q2~Q43Q44Q2}Q2~Q24Q3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q4>Q3rf0Q2rfXfYf<f@O5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2125pB212HpB2124pB212HpB2121pB212HpB2122pB212HpB2120pB212HO2Q4:epB0125n0112K00020001f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q4;f1Q4<Q2vQ1eQ40Q1oQ1pQ4@Q4AQ3jQ3kQ4BQ4CQ3jQ3kQ3xQ3yQ2}Q2~Q20Q4=Q2}Q2~Q22Q3XQ2}Q2~Q24Q3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q3qQ3rf0Q2rfXfZf<fBO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HpB2121pB212HpB2122pB212HpB2120pB212HO2Q4?epB0125n0112K00020001f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123n0112K00020101f0O1pB2123pB212LpB0122n0112K00020101f0O1pB2122pB212LpB0121n0112K00020101f0O1pB2121pB212LpB0120Q18Q15Q1<Q2uO3Q1<Q15Q17Q19Q15Q1>Q18Q10Q15Q10Q1Cf:f<n0100000020000Q1?O3pB1121f1Q1AQ1BQ15Q17Q1DQ15Q1EQ18Q10Q15Q10f1f=f?n0100000020000Q1HO3pB1122S4Df1Q1JQ1GQ15Q17Q1KQ15Q1Pf1Q1RQ1SQ15Q17Q1TQ15Q1Yf1Q1[Q1\Q15Q17Q1]Q15Q1bf1Q1dQ1eQ1fQ1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ3jQ3kQ1uQ1xfIfHO2S4EQ1}Q1~Q20Q21Q1}Q1~Q22Q23Q1}Q1~Q24Q25Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q3\Q3OQ3PpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HpB2124pB212HpB2125pB212HpB2120pB212HS4FpB2121pB212HpB2122pB212HO2Q2tepB0125Q2vQ1eQ1fQ1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ3jQ3kQ1uQ4EQ1}Q1~Q2wQ2xQ1}Q1~Q2yQ2zQ2}Q2~Q30Q31Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q3\Q3OQ49pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2125pB212HpB2123pB212HpB2124pB212HpB2120pB212HS4GpB2121pB212HpB2122pB212HO2Q34epB0125n0112K00020101f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q38f1Q1dQ1eQ39Q1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ3jQ3kQ1uQ4EQ1}Q1~Q20Q21Q1}Q1~Q2yQ2zQ2}Q2~Q3:Q3;Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q3MQ3OQ3]pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2124pB212HpB2123pB212HpB2125pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q3=epB0125Q3@n0112K00020100f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123Q3AQ1SQ15Q17Q1TQ15Q3Cf1Q1[Q1\Q15Q17Q1]Q15Q3Ff1Q1dQ1eQ39Q1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ3jQ3kQ1uQ4EQ1}Q1~Q20Q21Q1}Q1~Q22Q23Q2}Q2~Q24Q3GQ28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10p-0Q10Q10Q2RQ2SO1Q2TQ2SO1Q2YQ2ZQ10O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2eQ2jQ2gO4Q2hO7Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2gQ2fQ2eO4Q2hO7S4HQ2iQ2^O1Q2lO8O8Q2mQ2npB2128pB2129pB212:pB012;pB012<pB012=Q3rf0Q2rfYfZf:f@O5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2123pB212HS4IpB2124pB212HpB2125pB212HpB2120pB212HS4JpB2121pB212HpB2122pB212HO2Q3RepB0125Q3Tn0112K00020100f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q3Wf1Q1dQ1eQ39Q1oQ1pQ1qQ1rQ1oQ1pQ1sQ1tQ3jQ3kQ1uQ4EQ1}Q1~Q20Q21Q2}Q2~Q22Q3XQ4IpB2124pB212HS4KpB2125pB212HpB2120pB212HS4LpB2121pB212HpB2122pB212HO2Q3_epB0125Q3an0112K00020100f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123n0112K00020101f0O1pB2123pB212LpB0122Q3bQ1GQ15Q17Q1KQ15Q1MQ18Q10fBQ1OO3pB1123S4Mf1Q1RQ1SQ15Q17Q1TQ15Q1UQ18Q10fEQ1XO3pB1124S4Nf1Q1[Q1\Q15Q17Q1]Q15Q1^Q18Q10fHQ1aO3pB1125f1Q1dQ16Q10fGO2S4OQ18Q10fGQ2sO3epB0125Q2vQ4OQ18Q10fGQ33O3epB0125n0112K00020000f0O1pB2125pB212LpB0124S4PQ35Q1\Q15Q17Q1]Q15Q1^Q18Q10fHQ37O3pB1125S4Qf1Q1dQ1eQ18Q10fGfFO3S4RQ1oQ1pQ3cQ3dQ3jQ3kQ4BQ4CQ3jQ3kQ1uQ4EQ1}Q1~Q20Q21Q1}Q1~Q2yQ2zQ2}Q2~Q3:Q3;Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q4>Q3rf0Q2rfXfZf:fBO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2124pB212HS4SpB2123pB212HpB2125pB212HpB2120pB212HpB2122pB212HpB2121pB212HO2Q18Q10fGQ3<O3S4TepB0125Q2vQ1eQ18Q10fGfEO3S4UQ1oQ1pQ3cQ3dQ3jQ3kQ4BQ4CQ3jQ3kQ1uQ4EQ1}Q1~Q41Q42Q2}Q2~Q43Q44Q4SpB2125pB212HpB2123pB212HpB2120pB212HpB2122pB212HpB2121pB212HO2Q18Q10fGQ3?O3S4VepB0125n0112K00020101f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123Q3AQ1SQ15Q17Q1TQ15Q1UQ18Q10fEQ3BO3pB1124S4Wf1Q1[Q1\Q15Q17Q1]Q15Q1^Q18Q10fHQ3EO3pB1125S4Xf1Q1dQ1eQ4RQ1oQ1pQ3cQ3dQ3jQ3kQ4BQ4CQ4JpB2122pB212HpB2121pB212HO2Q18Q10fGQ3QO3S4YepB0125Q2vQ1eQ4UQ1oQ1pQ3cQ3dQ3jQ3kQ4BQ4CQ3jQ3kQ1uQ4EQ1}Q1~Q2wQ2xQ2}Q2~Q43Q44Q4IpB2125pB212HpB2124pB212HpB2120pB212HS4ZpB2122pB212HpB2121pB212HO2Q18Q10fGQ3SO3S4[epB0125n0112K00020101f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q1^Q18Q10fHQ3VO3pB1125S4\f1Q1dQ1eQ4RQ1oQ1pQ3cQ3dQ3jQ3kQ4BQ4CQ4LpB2122pB212HpB2121pB212HO2Q18Q10fGQ3^O3S4]epB0125Q2vQ1eQ4UQ1oQ1pQ3cQ3dQ3jQ3kQ4BQ4CQ3jQ3kQ1uQ4EQ2}Q2~Q20Q4=Q4KpB2125pB212HpB2120pB212HS4^pB2122pB212HpB2121pB212HO2Q18Q10fGQ3`O3S4_epB0125n0112K00020101f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123n0112K00020101f0O1pB2123pB212LpB0122n0112K00020101f0O1pB2122pB212LpB0121Q3sQ1BQ15Q17Q1DQ15Q4Df1Q1JQ1GQ15Q17Q1KQ15Q1Pf1Q1RQ1SQ15Q17Q1TQ15Q1Yf1Q1[Q1\Q15Q17Q1]Q15Q1bf1Q1dQ1eQ1fQ1oQ1pQ1qQ1rQ3jQ3kQ1sQ1xfFfEO2S4`Q4FpB2121pB212HpB2122pB212HO2Q2tepB0125Q2vQ1eQ1fQ1oQ1pQ1qQ1rQ3jQ3kQ1sQ4`Q4GpB2121pB212HpB2122pB212HO2Q34epB0125n0112K00020101f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q38f1Q1dQ1eQ39Q1oQ1pQ1qQ1rQ3jQ3kQ1sQ4`Q3jQ3kQ1uQ4EQ1}Q1~Q20Q21Q1}Q1~Q2yQ2zQ2}Q2~Q3:Q3;Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10g00J]S4aQ2Sg00K=S4bg00KiS4cQ10g00LRS4dQ10g00M;Q10g00M\Q2dO1O2S4eg00N:S4fQ10g00NcS4gQ4gQ4gQ4gQ4gQ4gQ4gQ4gQ4gQ4gg00OBS4hO1O1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1O2S4qO3Q4cQ10Q4fQ10Q4pO2S4rQ4cQ10Q4fQ10Q4mO2S4sQ4cQ10Q4fQ10Q4lO2S4tQ4cQ10Q4dQ10Q4eQ4fQ10Q4jO2S4uO3Q4fQ10Q4gQ4hO1O2S4vO3O3O3O3O3g00OaS4wO2Q4aQ2SQ4bQ4cQ10Q4qQ4cQ10Q4dQ10Q4eQ4fQ10Q4nO2S4xO3Q4cQ10Q4sQ4cQ10Q4tQ4cQ10Q4dQ10Q4eQ4fQ10Q4kO2S4yO3S4zQ4cQ10Q4fQ10Q4iO2S4{Q4vO3O3O3O3O3O3Q4wO2Q4aQ2Sg00PMQ4cQ10Q4rQ4cQ10Q4xQ4cQ10Q4dQ10Q4eQ4sO3Q4cQ10Q4dQ10Q4eQ4tO3S4|Q4cQ10Q4yQ4fQ10Q4hO2S4}O3O3O3O3O3Q4bQ4cQ10g00Q9S4~Q10g00QbS50Q10g00RKS51Q3IQ2dO1O1O2Q4}O3Q4cQ10Q4dQ10Q4eQ4rO3Q4cQ10Q4dQ10Q4eQ4fQ10Q4oO2O3Q4cQ10Q4~Q10Q50Q10Q51Q2cQ2dO1O1O2S52Q4xO3Q4cQ10Q4~Q10Q52Q4sO3Q4cQ10Q4|Q4cQ10Q4zQ4cQ10Q4uQ4~Q10Q52Q4{O3O3O3O3O3O3O3O3O3Q4wO2O2Q4aQ2SQ4bQ4cQ10Q4{Q4cQ10Q4vQ4}O3O3Q4wO2S53Q4aQ2SQ53Q4aQ2SQ53Q4aQ2SQ53Q4aQ2SQ53Q2RQ2SO1O3O3O3O3O3O3O3O3Q2TQ2SO1Q2UQ10Q2UQ10Q2UQ10Q2VQ10f8O2f4Q2XQ10O1O4f2Q2VQ10f6O2O4f1Q2UQ10Q2UQ10Q2VQ10f9O2f5Q2XQ10O1O4f3Q2VQ10f7O2O4O4Q2ZQ10O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_g00RiS54Q2\Q10O1Q2]Q2^Q2^Q2_g00SMS55Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10g00T1Q10Q2CO2S56Q2fg00TTQ10g00U7S57Q10Q2bQ10Q3IQ3IQ2dO1O1O2Q2bQ10Q2cQ2cQ2cQ2dO1O1S58O1O2S59O3S5:Q57Q10Q2bQ10Q3IQ58O1O2Q59O3S5;O3S5<O4Q2hO7Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2bQ10Q58O2S5=g00UZS5>Q5<O4Q2hO7O7Q55Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q5<Q2jQ56O4Q2hO7Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q5=Q5>g00VAS5?Q10Q5<O2O4Q2hO7O7O7Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q54Q2\Q10O1Q2]Q2^Q2^Q2_Q55Q2\Q10O1Q2]Q2^Q2^Q2_Q2kQ2\Q10O1Q2]Q2^Q2^Q2_f;O6Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2bQ10Q3IQ2cQ2dO1O1O2S5@Q5>Q5;O4Q2hO7O7Q55Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q5;Q2jQ56O4Q2hO7Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q5@Q5>Q5?Q10Q5;O2O4Q2hO7O7O7Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q54Q2\Q10O1Q2]Q2^Q2^Q2_Q55Q2\Q10O1Q2]Q2^Q2^Q2_Q2kQ2\Q10O1Q2]Q2^Q2^Q2_f<O6Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2bQ10Q2cQ3IQ2dO1O1O2S5AQ5>Q5:O4Q2hO7O7Q55Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q5:Q2jQ56O4Q2hO7Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q5AQ5>Q5?Q10Q5:O2O4Q2hO7O7O7Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2gQ5>Q5AO4Q2hO7Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q2eQ5>Q5@O4Q2hO7Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q2`Q2\Q10O1Q2]Q2^Q2^Q2_Q2aQ10Q3JQ5>Q5=O4Q2hO7Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q3KQ2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q3[Q2iQ2^O1Q2[Q2\Q10O1Q2]Q2^Q2^Q2_Q4HQ2iQ2^O1Q2kQ2\Q10O1Q2]Q2^Q2^Q2_f=O6O8O8O8O8O8O8O8O8O8Q2mQ2npB2128pB2129pB212:pB012;pB012<i2M4__x3pB012Mi2N4__x4pB012Ni2O4__x5pB012Oi2P4__x6pB012Pi2Q4__x7pB012Qi2R4__x8pB012Ri2S4__x9pB012SpB012=i2T4__p2pB012Ti2U4__p3pB012Up-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q2BQ1gQ1xQ2CQ13Q12f6f7O2Q12f8f7O2O2S5BO2Q18Q10f3Q5BO3O2Q1gQ1iQ5BQ2CO2Q18Q10f3Q2EQ5BO1O3O2O2Q2BQ1gf:Q18Q10f5Q12f9f8O2S5CO3O2Q1gQ1iQ5CQ2CO2Q18Q10f5Q2EQ5CO1O3O2O2Q2BQ1gf<Q18Q10f7Q12f8f9O2S5DO3O2Q1gQ1iQ5DQ2CO2Q18Q10f7Q2EQ5DO1O3O2O2Q18Q10f3f8O3Q18Q10f5f8O3Q18Q10f7f8O3Q1xf7f8O2Q1if9f7O2Q1xf8f9O2fDpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112MpB112NpB112OpB112PpB112QpB112RpB112SpB112=pB112TpB112Uf0Q2rQ1xQ2CQ12f\f[O2O2Q1xQ2CQ12f]f[O2O2f]f[f\f5f3f1fXfYfZf2f4f6f7f8f9f>f:f<OEpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2124pB212HpB2123pB212HpB2125pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q3=epB0125Q3@n0112K00020100f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123Q3AQ1SQ15Q17Q1TQ15Q3Cf1Q1[Q1\Q15Q17Q1]Q15Q3Ff1Q1dQ1eQ39Q1oQ1pQ1qQ1rQ3jQ3kQ1sQ4`Q4JpB2121pB212HS5EpB2122pB212HO2Q3RepB0125Q3Tn0112K00020100f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q3Wf1Q1dQ1eQ39Q1oQ1pQ1qQ1rQ3jQ3kQ1sQ4`Q4LpB2121pB212HS5FpB2122pB212HO2Q3_epB0125Q3an0112K00020100f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123n0112K00020101f0O1pB2123pB212LpB0122Q3bQ1GQ15Q17Q1KQ15Q4Mf1Q1RQ1SQ15Q17Q1TQ15Q4Nf1Q4PQ35Q1\Q15Q17Q1]Q15Q4Qf1Q1dQ1eQ4RQ3jQ3kQ1qQ1xfEfCO2S5GQ3jQ3kQ1sQ4`Q3jQ3kQ1uQ4EQ1}Q1~Q20Q21Q1}Q1~Q2yQ2zQ2}Q2~Q3:Q3;Q28Q27Q2;Q2:Q2>Q2=Q2AQ2FQ2GQ10Q2IQ2KQ2LQ10Q2NQ2PQ2QQ10Q4>Q3rf0Q2rfXfZf:fDO5pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB2124pB212HS5HpB2123pB212HpB2125pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q4TepB0125Q2vQ1eQ4UQ3jQ3kQ1qQ5GQ3jQ3kQ1sQ4`Q3jQ3kQ1uQ4EQ1}Q1~Q41Q42Q2}Q2~Q43Q44Q5HpB2125pB212HpB2123pB212HpB2120pB212HpB2121pB212HpB2122pB212HO2Q4VepB0125n0112K00020101f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123Q3AQ1SQ15Q17Q1TQ15Q4Wf1Q1[Q1\Q15Q17Q1]Q15Q4Xf1Q1dQ1eQ4RQ3jQ3kQ1qQ5GQ5EpB2122pB212HO2Q4YepB0125Q2vQ1eQ4UQ3jQ3kQ1qQ5GQ3jQ3kQ1sQ4`Q4ZpB2121pB212HpB2122pB212HO2Q4[epB0125n0112K00020101f0O1pB2125pB212LpB0124Q35Q1\Q15Q17Q1]Q15Q4\f1Q1dQ1eQ4RQ3jQ3kQ1qQ5GQ5FpB2122pB212HO2Q4]epB0125Q2vQ1eQ4UQ3jQ3kQ1qQ5GQ3jQ3kQ1sQ4`Q4^pB2121pB212HpB2122pB212HO2Q4_epB0125n0112K00020101f0O1pB2125pB212LpB0124n0112K00020101f0O1pB2124pB212LpB0123n0112K00020101f0O1pB2123pB212LpB0122n0112K00020101f0O1pB2122pB212LpB0121n0112K00020101f0O1pB2121pB212LpB0120n0112K00020101f0O1pB2120pB212Li2V1zpB212VpB212IpB212JQ18Q10g00Vdf2f1f0O3g00XCf2f1f0O3O3ei2W1cpB012WpB012Ki2X1apB012Xo").
Qed.

(** ** The five predictors, uniformly

    [pred f a b c] is the value libpng subtracts (encode) or adds (decode)
    at one byte, with [a] the byte [bpp] to the left of the current one,
    [b] the byte above, [c] the byte above-left.  The C's [/2] in AVG is on
    a non-negative sum, so it is [Z]'s [/]. *)
Definition pred (f a b c : Z) : Z :=
  if Z.eqb f PF_NONE then 0
  else if Z.eqb f PF_SUB then a
  else if Z.eqb f PF_UP then b
  else if Z.eqb f PF_AVG then (a + b) / 2
  else paeth_spec a b c.

Lemma pred_none  : forall a b c, pred PF_NONE  a b c = 0. Proof. reflexivity. Qed.
Lemma pred_sub   : forall a b c, pred PF_SUB   a b c = a. Proof. reflexivity. Qed.
Lemma pred_up    : forall a b c, pred PF_UP    a b c = b. Proof. reflexivity. Qed.
Lemma pred_avg   : forall a b c, pred PF_AVG   a b c = (a + b) / 2. Proof. reflexivity. Qed.
Lemma pred_paeth : forall a b c, pred PF_PAETH a b c = paeth_spec a b c. Proof. reflexivity. Qed.

(** libpng runs the first [bpp] bytes of SUB / AVG / PAETH through separate
    loops ([pngrutil.c:3944] vs [:3956], [:3971] vs [:3980], [:4046] vs
    [:4059]; [pngwutil.c:2288] vs [:2298], [:2392] vs [:2402], [:2455] vs
    [:2465]).  Those loops are the general body with [a = c = 0]; only the
    Paeth instance is non-obvious. *)
Lemma pred_sub_first : forall b, pred PF_SUB 0 b 0 = 0.
Proof. reflexivity. Qed.

Lemma pred_avg_first : forall b, pred PF_AVG 0 b 0 = b / 2.
Proof. intro b; change (pred PF_AVG 0 b 0) with ((0 + b) / 2); f_equal; lia. Qed.

Lemma pred_paeth_first : forall b, 0 <= b -> pred PF_PAETH 0 b 0 = b.
Proof.
  intros b Hb; change (pred PF_PAETH 0 b 0) with (paeth_spec 0 b 0).
  unfold paeth_spec.
  rewrite !Z.sub_0_r, Z.abs_0, Z.add_0_r, (Z.abs_eq b) by exact Hb.
  destruct (Z.eq_dec b 0) as [->|Hne]; [reflexivity|].
  replace (Z.leb b 0) with false by (symmetry; apply Z.leb_gt; lia).
  replace (Z.leb 0 b) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

(** ** Encode and decode

    [pre] is the reversed prefix of the ORIGINAL row (encode reads its left
    neighbour from the unfiltered row, [pngwutil.c:2302] [*lp]); [out] is
    the reversed prefix of the DECODED row (decode reads its left
    neighbour from the already-unfiltered output, [pngrutil.c:3943]
    [*(rp-bpp)]).  [nthz _ (bpp - 1)] on a reversed prefix is exactly
    [x[i - bpp]], and it is 0 while fewer than [bpp] bytes exist — which is
    libpng's first loop. *)
Fixpoint enc_go (f bpp : Z) (prev : list Z) (i : Z) (pre : list Z)
                (l : list Z) {struct l} : list Z :=
  match l with
  | [] => []
  | x :: r =>
      u8 (x - pred f (nthz pre (bpp - 1)) (nthz prev i) (nthz prev (i - bpp)))
      :: enc_go f bpp prev (i + 1) (x :: pre) r
  end.

Fixpoint dec_go (f bpp : Z) (prev : list Z) (i : Z) (out : list Z)
                (l : list Z) {struct l} : list Z :=
  match l with
  | [] => []
  | y :: r =>
      let v := u8 (y + pred f (nthz out (bpp - 1)) (nthz prev i) (nthz prev (i - bpp))) in
      v :: dec_go f bpp prev (i + 1) (v :: out) r
  end.

(** The encoder's [png_setup_*_row_only] and the decoder's
    [pp->read_filter[filter-1]], as functions of whole rows. *)
Definition filter_model (f bpp : Z) (prev row : list Z) : list Z :=
  enc_go f bpp prev 0 [] row.

Definition unfilter_model (f bpp : Z) (prev row : list Z) : list Z :=
  dec_go f bpp prev 0 [] row.

(** [pngrutil.c:4130-4145] [png_read_filter_row]: filter bytes outside
    [1 .. PNG_FILTER_VALUE_LAST-1] leave the row untouched. *)
Definition png_read_filter_row (bpp filter : Z) (prev row : list Z) : list Z :=
  if andb (Z.ltb PF_NONE filter) (Z.ltb filter PF_LAST)
  then unfilter_model filter bpp prev row
  else row.

(** The named decoder entry points, for citation. *)
Definition png_read_filter_row_sub (bpp : Z) (row : list Z) : list Z :=
  dec_go PF_SUB bpp [] 0 [] row.
(** [bpp] is unused by the UP predictor — the C function has no such
    parameter ([pngrutil.c:3949]) — but is kept so that every entry point
    has the same shape. *)
Definition png_read_filter_row_up (bpp : Z) (prev row : list Z) : list Z :=
  dec_go PF_UP bpp prev 0 [] row.
Definition png_read_filter_row_avg (bpp : Z) (prev row : list Z) : list Z :=
  dec_go PF_AVG bpp prev 0 [] row.
Definition png_read_filter_row_paeth_multibyte_pixel (bpp : Z) (prev row : list Z) : list Z :=
  dec_go PF_PAETH bpp prev 0 [] row.

(** BUG-FOR-BUG: the 1-byte-pixel Paeth reader NEVER reads
    [row_info->pixel_depth] ([pngrutil.c:3990-4038] has no [bpp] local at
    all) — it hard-codes a one-byte pixel.  It is correct only because
    [png_init_filter_functions] ([pngrutil.c:4110-4116]) installs it solely
    when [bpp == 1].  Called with a wider pixel it silently unfilters as if
    [bpp = 1]; the differential harness reproduces exactly that (its
    injected [bpp2-rb2-*] cases), so the model must NOT take a [bpp]. *)
Definition png_read_filter_row_paeth_1byte_pixel (prev row : list Z) : list Z :=
  dec_go PF_PAETH 1 prev 0 [] row.

(** ** [png_read_filter_row_paeth_1byte_pixel] ([pngrutil.c:3990-4038])

    Transcribed with its two register carries: [a] holds the PREVIOUS
    output byte UNMASKED (it is masked at [:4008], at the top of the next
    trip) and [c] holds the previous [prev_row] byte ([:4033] [c = b]). *)
Fixpoint rf_p1_go (a c : Z) (prev : list Z) (i : Z) (l : list Z) {struct l} : list Z :=
  match l with
  | [] => []
  | y :: r =>
      let a0 := Z.land a 255 in            (* :4008 [a &= 0xff] *)
      let b  := nthz prev i in             (* :4009 [b = *prev_row++] *)
      let w  := paeth_opt a0 b c in        (* :4011-4032 *)
      let a' := w + y in                   (* :4036 [a += *row] *)
      u8 a' :: rf_p1_go a' b prev (i + 1) r
  end.

(** :3995-3999, the first pixel: [c = *prev_row++; a = *row + c;]. *)
Definition rf_paeth1 (prev row : list Z) : list Z :=
  match row with
  | [] => []
  | y :: r => let c := nthz prev 0 in
              let a := y + c in
              u8 a :: rf_p1_go a c prev 1 r
  end.

(** ** Elementary facts *)

Lemma land255_u8 : forall a, 0 <= a -> Z.land a 255 = u8 a.
Proof.
  intros a Ha; unfold u8.
  replace 255 with (Z.ones 8) by reflexivity.
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma u8_bounds : forall a, 0 <= u8 a < 256.
Proof. intro a; unfold u8; apply Z.mod_pos_bound; lia. Qed.

Lemma paeth_spec_nonneg :
  forall a b c, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= paeth_spec a b c.
Proof.
  intros a b c Ha Hb Hc; unfold paeth_spec.
  destruct (andb _ _); [exact Ha|]. destruct (Z.leb _ _); [exact Hb|exact Hc].
Qed.

(** [dec_go] undoes [enc_go]: the two threads carry the SAME accumulator,
    so the predictors coincide byte by byte and the [u8]s cancel. *)
Lemma dec_enc_go :
  forall l f bpp prev i pre,
    Forall (fun x => 0 <= x < 256) l ->
    dec_go f bpp prev i pre (enc_go f bpp prev i pre l) = l.
Proof.
  induction l as [|x r IH]; intros f bpp prev i pre HF; [reflexivity|].
  inversion HF as [|x' r' Hx HR]; subst.
  cbn [enc_go dec_go].
  set (P := pred f (nthz pre (bpp - 1)) (nthz prev i) (nthz prev (i - bpp))).
  replace (u8 (u8 (x - P) + P)) with x.
  2:{ unfold u8. rewrite Zplus_mod_idemp_l.
      replace (x - P + P) with x by lia. symmetry; apply Z.mod_small; lia. }
  f_equal. now apply IH.
Qed.

(** The direct obligation of the round-trip DAG, for every filter type and
    every previous row (row 0 is the [prev = []] instance). *)
Theorem unfilter_filter_id :
  forall f bpp prev row,
    Forall (fun x => 0 <= x < 256) row ->
    unfilter_model f bpp prev (filter_model f bpp prev row) = row.
Proof. intros; unfold unfilter_model, filter_model; now apply dec_enc_go. Qed.

Corollary unfilter_filter_id_row0 :
  forall f bpp row,
    Forall (fun x => 0 <= x < 256) row ->
    unfilter_model f bpp [] (filter_model f bpp [] row) = row.
Proof. intros; now apply unfilter_filter_id. Qed.

(** Filter NONE is the identity on a byte row, so [png_write_find_filter]'s
    [best_row = row_buf] default really is [filter_model PF_NONE]. *)
Lemma enc_go_none :
  forall l bpp prev i pre, Forall (fun x => 0 <= x < 256) l ->
    enc_go PF_NONE bpp prev i pre l = l.
Proof.
  induction l as [|x r IH]; intros bpp prev i pre HF; [reflexivity|].
  inversion HF as [|x' r' Hx HR]; subst. cbn [enc_go].
  change (pred PF_NONE (nthz pre (bpp - 1)) (nthz prev i) (nthz prev (i - bpp)))
    with 0.
  rewrite Z.sub_0_r, u8_id by lia.
  f_equal. now apply IH.
Qed.

Lemma filter_model_none :
  forall bpp prev row, Forall (fun x => 0 <= x < 256) row ->
    filter_model PF_NONE bpp prev row = row.
Proof. intros; unfold filter_model; now apply enc_go_none. Qed.

(** The 1-byte Paeth reader's register carries are the uniform body's
    accumulators. *)
Lemma rf_p1_go_dec :
  forall l a c prev i out,
    (forall x, In x prev -> 0 <= x) ->
    (forall x, In x l -> 0 <= x) ->
    0 <= a ->
    Z.land a 255 = nthz out 0 ->
    c = nthz prev (i - 1) ->
    rf_p1_go a c prev i l = dec_go PF_PAETH 1 prev i out l.
Proof.
  induction l as [|y r IH]; intros a c prev i out Hp Hl Ha Hout Hc; [reflexivity|].
  assert (Hy : 0 <= y) by (apply Hl; now left).
  assert (Hb : 0 <= nthz prev i) by (apply nthz_nonneg; exact Hp).
  assert (Hc0 : 0 <= c) by (subst c; apply nthz_nonneg; exact Hp).
  assert (Ha0 : 0 <= Z.land a 255) by (apply Z.land_nonneg; now left).
  assert (Hw : 0 <= paeth_spec (nthz out 0) (nthz prev i) c)
    by (apply paeth_spec_nonneg; [rewrite <- Hout; exact Ha0 | exact Hb | exact Hc0]).
  cbn [rf_p1_go dec_go].
  rewrite paeth_opt_eq_spec, Hout.
  replace (pred PF_PAETH (nthz out (1 - 1)) (nthz prev i) (nthz prev (i - 1)))
     with (paeth_spec (nthz out 0) (nthz prev i) c)
     by (rewrite Hc; replace (1 - 1) with 0 by lia; reflexivity).
  rewrite (Z.add_comm y (paeth_spec (nthz out 0) (nthz prev i) c)). f_equal.
  apply IH.
  - exact Hp.
  - intros x Hx; apply Hl; now right.
  - lia.
  - rewrite nthz_cons0. apply land255_u8; lia.
  - replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Theorem rf_paeth1_dec :
  forall prev row,
    (forall x, In x prev -> 0 <= x) ->
    (forall x, In x row -> 0 <= x) ->
    rf_paeth1 prev row = dec_go PF_PAETH 1 prev 0 [] row.
Proof.
  intros prev row Hp Hr. destruct row as [|y r]; [reflexivity|].
  assert (Hy : 0 <= y) by (apply Hr; now left).
  assert (Hc : 0 <= nthz prev 0) by (apply nthz_nonneg; exact Hp).
  cbn [rf_paeth1 dec_go].
  replace (pred PF_PAETH (nthz [] (1 - 1)) (nthz prev 0) (nthz prev (0 - 1)))
     with (nthz prev 0)
     by (rewrite nthz_nil, (nthz_neg prev (0 - 1)) by lia;
         symmetry; apply pred_paeth_first; exact Hc).
  rewrite (Z.add_comm y (nthz prev 0)). f_equal.
  apply rf_p1_go_dec.
  - exact Hp.
  - intros x Hx; apply Hr; now right.
  - lia.
  - rewrite nthz_cons0. apply land255_u8; lia.
  - replace (1 - 1) with 0 by lia. reflexivity.
Qed.

(** ** The encoder's heuristic ([pngwutil.c:2278-2734])

    Everything below is QUARANTINED: the only facts the correctness core
    consumes are [find_filter_contract]'s two conjuncts.  The sums are
    transcribed exactly (they decide which filter is emitted, so refinement
    needs them) but are never given a semantic meaning. *)

(** [pngwutil.c:2297] (the non-[PNG_USE_ABS] arm):
    [sum += (v < 128) ? v : 256 - v]. *)
Definition msd (v : Z) : Z := if Z.ltb v 128 then v else 256 - v.

(** [pngwutil.c:2617-2627]: the 'none' candidate's sum. *)
Definition find_none_sum (row : list Z) : Z :=
  fold_left (fun s x => s + msd x) row 0.

(** One [png_setup_*_row].  [nb] is the number of leading bytes whose loop
    carries NO early-out test: [bpp] for SUB / AVG / PAETH (their first
    loops, [pngwutil.c:2288-2296], [:2392-2400], [:2455-2463], have none)
    and 0 for UP, which is a single loop tested from [i = 0]
    ([:2345-2358]).  On break, the byte just written IS in [try_row]; the
    rest keeps whatever the previous candidate left there, which is why
    the second component is a PREFIX. *)
Fixpoint setup_go (f bpp lmins : Z) (prev : list Z) (i : Z) (pre : list Z)
                  (nb sum : Z) (l : list Z) {struct l} : Z * list Z :=
  match l with
  | [] => (sum, [])
  | x :: r =>
      let v := u8 (x - pred f (nthz pre (bpp - 1)) (nthz prev i) (nthz prev (i - bpp))) in
      let s := sum + msd v in
      if andb (Z.leb nb i) (Z.ltb lmins s)
      then (s, [v])                                (* break *)
      else let '(s', o) := setup_go f bpp lmins prev (i + 1) (x :: pre) nb s r in
           (s', v :: o)
  end.

Definition png_setup_sub_row (bpp lmins : Z) (prev row : list Z) : Z * list Z :=
  setup_go PF_SUB bpp lmins prev 0 [] bpp 0 row.
(** [bpp] is unused by the UP predictor (the C signature omits it,
    [pngwutil.c:2338]); it is threaded only to keep the shape uniform. *)
Definition png_setup_up_row (bpp lmins : Z) (prev row : list Z) : Z * list Z :=
  setup_go PF_UP bpp lmins prev 0 [] 0 0 row.
Definition png_setup_avg_row (bpp lmins : Z) (prev row : list Z) : Z * list Z :=
  setup_go PF_AVG bpp lmins prev 0 [] bpp 0 row.
Definition png_setup_paeth_row (bpp lmins : Z) (prev row : list Z) : Z * list Z :=
  setup_go PF_PAETH bpp lmins prev 0 [] bpp 0 row.

(** The [_only] variants ([pngwutil.c:2316-2336], [:2361-2371],
    [:2422-2437], [:2505-2536]) are the same loops with the sum and the
    break deleted, i.e. exactly [filter_model]. *)

(** A candidate that is SELECTED never broke out early, so what it left in
    [try_row] is the whole filtered row.  This is the entire contract the
    heuristic owes. *)
Lemma setup_complete :
  forall l f bpp lmins prev i pre nb sum s o,
    setup_go f bpp lmins prev i pre nb sum l = (s, o) ->
    s <= lmins ->
    o = enc_go f bpp prev i pre l.
Proof.
  induction l as [|x r IH]; intros f bpp lmins prev i pre nb sum s o Heq Hs.
  - cbn in Heq; now inversion Heq.
  - cbn [setup_go] in Heq; cbn [enc_go].
    set (v := u8 (x - pred f (nthz pre (bpp - 1)) (nthz prev i) (nthz prev (i - bpp)))) in *.
    destruct (andb (Z.leb nb i) (Z.ltb lmins (sum + msd v))) eqn:Ebr.
    + exfalso. apply andb_prop in Ebr as [_ Eb2]. apply Z.ltb_lt in Eb2.
      injection Heq as Hse _. lia.
    + destruct (setup_go f bpp lmins prev (i + 1) (x :: pre) nb (sum + msd v) r)
        as [s' o'] eqn:Erec.
      injection Heq as Hse Hoe. subst o s'. f_equal.
      eapply IH; [exact Erec | exact Hs].
Qed.

(** ** [png_write_find_filter] ([pngwutil.c:2548-2734])

    State threaded through the four arms: [(mins, (best_filter, best_row))].
    [upd_mins] is [false] only for PAETH, transcribing the missing
    [mins = sum] at [:2729]. *)
Definition ff_step (f bit : Z) (only : list Z) (setup : Z -> Z * list Z)
                   (ftd : Z) (upd_mins : bool)
                   (st : Z * (Z * list Z)) : Z * (Z * list Z) :=
  let mins := fst st in
  if Z.eqb ftd bit then (mins, (f, only))          (* the only filter: no test *)
  else if negb (Z.eqb (Z.land ftd bit) 0) then
    let '(s, o) := setup mins in
    if Z.ltb s mins then ((if upd_mins then s else mins), (f, o)) else st
  else st.

(** The four arms, with [ftd] and the initial [mins] abstracted so that the
    contract can be proved once, independently of the guard computation. *)
Definition ff_pick (ftd mins0 bpp : Z) (prev row : list Z) : Z * (Z * list Z) :=
  ff_step PF_PAETH FB_PAETH (filter_model PF_PAETH bpp prev row)
          (fun m => png_setup_paeth_row bpp m prev row) ftd false
 (ff_step PF_AVG FB_AVG (filter_model PF_AVG bpp prev row)
          (fun m => png_setup_avg_row bpp m prev row) ftd true
 (ff_step PF_UP FB_UP (filter_model PF_UP bpp prev row)
          (fun m => png_setup_up_row bpp m prev row) ftd true
 (ff_step PF_SUB FB_SUB (filter_model PF_SUB bpp prev row)
          (fun m => png_setup_sub_row bpp m prev row) ftd true
          (mins0, (PF_NONE, row))))).

(** [smax] is [PNG_SIZE_MAX], i.e. the target's [(size_t)-1].  It is a
    parameter only so that the differential harness can extract this model
    to OCaml, whose native [int] is 63 bits and cannot hold [2^64 - 1]; the
    contract below is proved for EVERY [smax], and
    [png_write_find_filter] instantiates it at the riscv64 value. *)
Definition png_write_find_filter_at (smax do_filter bpp : Z) (prev row : list Z)
  : Z * list Z :=
  let row_bytes := Z.of_nat (length row) in
  (* :2600-2604 overflow guard: keep only the lowest set filter bit *)
  let ovf  := Z.leb (smax / 128) row_bytes in
  let ftd  := if ovf then Z.land do_filter (- do_filter) else do_filter in
  (* :2570 [mins = PNG_SIZE_MAX - 256]; :2608-2630 the 'none' sum *)
  let mins0 :=
    if ovf then smax - 256
    else if andb (negb (Z.eqb (Z.land ftd FB_NONE) 0)) (negb (Z.eqb ftd FB_NONE))
         then find_none_sum row
         else smax - 256 in
  snd (ff_pick ftd mins0 bpp prev row).

Definition png_write_find_filter (do_filter bpp : Z) (prev row : list Z)
  : Z * list Z :=
  png_write_find_filter_at PNG_SIZE_MAX do_filter bpp prev row.

(** The contract, and the ONLY thing the correctness core is allowed to
    know about the heuristic. *)
Definition ff_inv (bpp : Z) (prev row : list Z) (st : Z * (Z * list Z)) : Prop :=
  0 <= fst (snd st) <= 4 /\ snd (snd st) = filter_model (fst (snd st)) bpp prev row.

Lemma ff_step_inv :
  forall bpp prev row f bit only setup ftd um st,
    0 <= f <= 4 ->
    only = filter_model f bpp prev row ->
    (forall m s o, setup m = (s, o) -> s <= m -> o = filter_model f bpp prev row) ->
    ff_inv bpp prev row st ->
    ff_inv bpp prev row (ff_step f bit only setup ftd um st).
Proof.
  intros bpp prev row f bit only setup ftd um st Hf Honly Hsetup Hinv.
  unfold ff_step. destruct (Z.eqb ftd bit).
  - split; cbn; [exact Hf | exact Honly].
  - destruct (negb (Z.eqb (Z.land ftd bit) 0)); [|exact Hinv].
    destruct (setup (fst st)) as [s o] eqn:Es.
    destruct (Z.ltb_spec s (fst st)) as [Hlt|Hge]; [|exact Hinv].
    split; cbn; [exact Hf | eapply Hsetup; [exact Es | lia]].
Qed.

Lemma ff_pick_inv :
  forall ftd mins0 bpp prev row,
    Forall (fun x => 0 <= x < 256) row ->
    ff_inv bpp prev row (ff_pick ftd mins0 bpp prev row).
Proof.
  intros ftd mins0 bpp prev row Hrow. unfold ff_pick.
  repeat (apply ff_step_inv;
          [ unfold PF_SUB, PF_UP, PF_AVG, PF_PAETH; lia
          | reflexivity
          | intros m s o Hgo Hs;
            unfold png_setup_sub_row, png_setup_up_row, png_setup_avg_row,
                   png_setup_paeth_row, filter_model in *;
            eapply setup_complete; [exact Hgo | exact Hs]
          | ]).
  split; cbn.
  - unfold PF_NONE; lia.
  - symmetry; now apply filter_model_none.
Qed.

Lemma ff_pick_contract :
  forall ftd mins0 bpp prev row,
    Forall (fun x => 0 <= x < 256) row ->
    let '(f, o) := snd (ff_pick ftd mins0 bpp prev row) in
    0 <= f <= 4 /\ o = filter_model f bpp prev row.
Proof.
  intros ftd mins0 bpp prev row Hrow.
  pose proof (ff_pick_inv ftd mins0 bpp prev row Hrow) as H.
  unfold ff_inv in H. revert H.
  destruct (snd (ff_pick ftd mins0 bpp prev row)) as [f o].
  cbn. exact (fun h => h).
Qed.

Theorem find_filter_at_contract :
  forall smax do_filter bpp prev row,
    Forall (fun x => 0 <= x < 256) row ->
    let '(f, o) := png_write_find_filter_at smax do_filter bpp prev row in
    0 <= f <= 4 /\ o = filter_model f bpp prev row.
Proof.
  intros smax do_filter bpp prev row Hrow.
  unfold png_write_find_filter_at; cbv zeta.
  apply ff_pick_contract; exact Hrow.
Qed.

Theorem find_filter_contract :
  forall do_filter bpp prev row,
    Forall (fun x => 0 <= x < 256) row ->
    let '(f, o) := png_write_find_filter do_filter bpp prev row in
    0 <= f <= 4 /\ o = filter_model f bpp prev row.
Proof.
  intros do_filter bpp prev row Hrow.
  unfold png_write_find_filter. now apply find_filter_at_contract.
Qed.

(** ** The encoder's filter set on this driver's path

    [png_write_IHDR] ([pngwutil.c:824-831]): if the application never
    called [png_set_filter] — and the C harness never does —
    [do_filter] is [PNG_NO_FILTERS] at IHDR time and becomes
    [PNG_FILTER_NONE] (0x08) for palette or sub-byte images and
    [PNG_ALL_FILTERS] (0xf8) otherwise.  [encode_raw] only ever writes
    GRAY / RGB / RGBA / GRAY_ALPHA at bit depth 8 or 16, so the default on
    the round-trip path is ALWAYS [PNG_ALL_FILTERS]. *)
Definition png_ihdr_do_filter (color_type bit_depth : Z) : Z :=
  if orb (Z.eqb color_type 3) (Z.ltb bit_depth 8) then FB_NONE else FB_ALL.

(** [png_write_start_row] ([pngwutil.c:1931-1941]) then narrows the set by
    image shape: [h = 1] clears UP|AVG|PAETH (mask 0x1f), [w = 1] clears
    SUB|AVG|PAETH (mask 0x2f), and an empty set becomes NONE.  With
    [w, h in 1..64] (the harness's range) all four outcomes occur: 0xf8,
    0x18 ([h = 1]), 0x28 ([w = 1]) and 0x08 ([w = h = 1]).  [tst_row] is
    allocated only when more than one of SUB/UP/AVG/PAETH survives
    ([:1960-1962]), which is exactly why the "no swap, so the next
    candidate overwrites the current best" hazard is unreachable: with one
    candidate there is no next one. *)
Definition png_start_row_filters (do_filter width height : Z) : Z :=
  let f1 := if Z.eqb height 1 then Z.land do_filter 31 else do_filter in
  let f2 := if Z.eqb width 1 then Z.land f1 47 else f1 in
  if Z.eqb f2 0 then FB_NONE else f2.
