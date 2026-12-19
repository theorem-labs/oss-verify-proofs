(* SPDX-License-Identifier: MIT *)
(** * FixSelCore — the concrete-table core for the FIXED-leg selection
    mirrors (statements as in Gap7FixSel.v).

    Three layers:
    1. [zr_own_agree] — two ent functions owning the SAME root table at
       the SAME lengths agree on every root-fitting coded symbol
       (prefix-freeness + [hdecode_complete] on the index spelling; the
       index witness is Q6R's [zr_cwval], the [write_bits] inverse).
    2. The DESIGN-PREMISE vm pins: at the concrete fixed tables the
       invalid-op class is EXACTLY {286,287} (len, after excluding the
       op&32 EOB) / {30,31} (dist) — the symbols whose declarative
       base-table lookups ([length_base]/[dist_base]) are None.  If any
       of these vm equations failed, the strengthened-BAD spelling
       would be falsified.
    3. [zr_invl_own]/[zr_invd_own] — the quantified-ent dischargers the
       sel mirrors consume: ownership at the concrete table turns the
       machine's invalid-op branch facts into the declarative failure
       ([257 <= sym] + [nth_error length_base (sym-257) = None]; dist
       analog), via 1 + 2.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff DeflateSpec InflateFast Inflate
  ZBitsBridge DecodeBridge.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ZReproQ6R.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require ZReproQ6M.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_FixSelCore () := "I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes8list_indI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproQ6R8zr_cwvalC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthC46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init9Datatypes3nat01C46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses5mkrelI47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z4succC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z:pow_succ_rC56Stdlib6ZArith4Znat5Nat2Z8inj_succC46Stdlib5Lists4List7forallbC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit:FixSelCore=zr_fitl_ok_atC47Corelib5Lists7ListDef3seqC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit:FixSelCore=zr_invl_ok_atC46Stdlib5Lists4List6filterC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z4landC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4c_opC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproQ6R;zr_entl_fixC47Corelib4Init9Datatypes4andb".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Ownership agreement.
   ========================================================================== *)

Lemma zr_cwval_range : forall cw, 0 <= zr_cwval cw < 2 ^ Z.of_nat (length cw).
Proof.
  ltac2:(KReplay.run1 (kr_t_FixSelCore ()) [] "p%1p%2p'2g0000S10g000PS11O1g0010Q11Q10Q11O1g001RS12g001mS13g002IS14g002gS15f0O1O2g004:S16Q15f0O1g004VS17g0053S18g005QS19g0066S1:O1O1S1;g006[S1<g007;S1=Q11f0O2O1O2O2O2S1>i202cwpB0120g007[Q12Q13Q14Q14O2S1?Q16Q14Q17Q1;Q1<g008FS1@O1O2S1AO2S1BO2S1CQ12Q1?Q16Q14Q17Q1;Q14O2S1DO2S1EO2S1Fg008eQ1?Q1BQ1?Q1Eg009NQ1?Q1?g00:4S1Gp-0Q1?O2O3g00:Ng00;3S1HQ1HQ16Q1Hf0i211xpB0121Q16Q1HQ1Hg00;QQ16f1f0O2O1i221ypB0122pB0121Q14Q14Q1GQ1HQ14O2S1IQ1AQ1Dg00;oQ1HQ1HQ1HQ1HQ1HQ1HQ17Q1Hf0pB0121Q1Hf0pB0121Q1Hf0pB0121Q17Q1HQ1HQ1GQ1Hg00<UQ1HQ1Hg00=8Q17f1f0O2O4O2i231mpB0123i241npB0124Q1;Q1;Q1GQ1HQ1;O2Q1<Q1@O1Q14g00=\g00>AS1JQ1HQ1HQ1HQ1<Q1<Q1Hf0pB0121Q1Hf0pB0121Q1JQ1GQ1HQ1<f0O1O2pB0121Q1@Q14Q1IO<OBO<O6g00>`S1KQ1;Q14O2Q16Q14Q1;O2S1LQ1?Q1EpB1000pB1000Q13Q14Q1;O2S1Mg00?HS1Ng00?dS1OQ1;Q14f1O3pB0000i252HapB0125Q1MQ1NQ13Q14Q1DO2pB1000pB1125g00@HS1Pg00@hS1QO1Q10Q1QO1g00ATS1RQ1HO1g00B2S1SQ1HO1g00BPS1Tg00C4S1UQ1HO1g00C_S1Vg00D>S1WQ1Wg00D^S1Xg00E>S1YQ1UQ1HO1Q1VQ1WQ1WQ1Xg00EbS1ZQ1Hg00FMS1[Q1HQ14O2S1\g00G0S1]Q1\O4g00GWS1^O7Q1YQ1UQ1HO1Q1VQ1WQ1WQ1XQ1ZQ1HQ1\g00H7S1_g00H^Q1HQ1[Q1HQ1;O2S1`g00IAO3O4Q1^O7O7g00I_Q1UQ1HO1Q1XO2S1ag00JAf0f2Q1GQ11g00K3S1bO2g00KSQ11g00Kmf0f2O2Q1bO3dg00LYQ1HQ14f1O3O4S1ci264__ffpB2126i278__varmappB2127i285__witpB2128Q1Ff0i297__arithpB2129i2:6__sat0pB212:i2;6__sat1pB212;O4Q1CeQ12Q13Q14Q15Q1PQ11O1O1S1dO2Q16Q1dQ17Q1;Q1<Q1=Q11Q1PQ11O1O2O1O2O2O2eQ11Q10Q11O1Q1>g00M8S1eQ1Hg00MVQ1<Q1=Q11f1O2S1fO1S1gO1S1hQ1HQ12Q13Q14g00N4S1iQ11Q1Hf3Q18Q1:O1Q14i2<1bn0112<00020000g00NQS1jQ1;Q15f2O1O2S1kO2S1lO2S1mQ16Q1lQ17Q1;f0O2O2O2i2=1zpB012=Q1eQ1HQ1jQ1;Q17Q1;Q1gO2O2Q1HQ12Q1mQ16Q1lf0O2O2pB012=Q11Q12Q13Q14Q1iQ11Q1Hf0Q18Q1:O1Q14n0112<00020000Q1kO2S1nO2Q16Q1nQ1jQ1;Q17Q1;Q1<Q1=Q11f2O2O1S1oO2O2O2O2f2g00NnQ1fO1S1pQ13Q14Q1gO2S1qQ1KQ1;Q1oO2S1rQ1LQ13Q14Q1<Q1=Q11f3O2O1O2Q16Q14Q17Q1;Q1<Q1=Q11f4O2O1O2S1sO2pB1000pB1000S1tQ1MQ1NQ1OQ1;Q1<Q1=Q11f5O2O1S1uf1O3pB0000pB0125S1vQ1MQ1NQ13Q14Q17Q1;Q1uO2S1wO2pB1000pB1125S1xQ12Q13Q14Q15f4O1O2S1yQ16Q15f4O1Q1sO2S1zQ12Q13Q14Q1iQ18Q1:O1Q1jQ1;Q15f5O1O2S1{O2S1|O2Q16Q1|Q1jQ1;Q1wO2S1}O2O2f3Q13Q14Q15f6O1O2S1~Q16Q15f7O1Q17Q1;Q1<Q1=Q11f7O2O1O2O2S20Q1Lf6f0f7O2i2>1apB012>S21Q1LQ16Q14Q17Q1;Q1<Q1=Q11f9O2O1O2O2pB112>S22Q1HQ1Hg00OSS23Q1Qg00P3S24g00P_S25Q1Hg00QHS26Q1Hg00R1Q1HQ1;O2S27g00RZS28Q1Hg00SCS29Q1@O1O2O3Q28Q1HQ1@O2S2:O3g00SbS2;O2Q23Q1Qg00TNS2<Q2:Q24Q25Q1HQ2:Q28Q1HQ29Q29Q29Q1@O1O1S2=O1O2O3Q2;O2O2Q1PQ1QO1O3O3Q10Q1QO1g00U:Q1Hg00UXS2>Q1Hf2O2f1Q1RQ1HO1O4S2?Q1SQ1HO1g00V6S2@Q1UQ1HO1Q1VQ1WQ1WQ1XQ1YQ1UQ1HO1Q1VQ1WQ1WQ1XQ1ZQ1Hg00VZS2AQ1HQ1:O2S2BQ1_Q2AQ1HQ19Q1:O1O2S2CO4Q1^O7S2Dg00W=S2EQ1WO1Q2@Q1UQ1HO1Q1VQ1WQ1WQ1XQ1YQ1UQ1HO1Q1VQ1WQ1WQ1XQ1ZQ1HQ1\Q1]Q2BO4Q1^O7S2FQ2EQ1WO1Q1TQ1UQ1HO1Q1VQ1WQ1WQ1XQ1YQ1UQ1HO1Q1VQ1WQ1WQ1XQ1ZQ1HQ1\Q1]g00W_S2GQ1HQ1[Q1HQ18Q1:O1O2g00XBS2HQ1HQ1`Q2BO3S2IO3S2JO4Q1^O7Q1YQ1UQ1HO1Q1VQ1WQ1WQ1XQ1ZQ1HQ2JQ1_Q2HQ1HQ1`Q2CO3S2KO4Q1^O7O7O8O8Q1aQ1cpB2126pB2127pB2128i2?4__x1pB012?i2@4__x2pB012@Q1HQ1HQ16f0f1O2S2LQ13Q14f1O2S2MQ12Q13Q14Q1iQ18Q1:O1Q1jQ1;f2O2S2NO2S2OO2Q16Q2OQ1jQ1;f3O2S2PO2O2pB1000pB1000pB112?pB112@f0Q17Q1;Q1<Q1=Q11f:O2O1S2QO2Q15f:O1f2f3O4S2RpB2129pB212;i2A2H0pB012Ai2B1HpB012Bf1f0O2n2001000000121000000pB212:pB212;i2C4cstrpB212CQ1pQ1qQ1rQ1tQ1vQ1xQ12Q1yQ1zQ12Q13Q14Q1iQ14Q1{O2S2SO2Q16Q2SQ1}O2O2f3Q1~Q20Q21Q22Q1HQ1HQ23Q1QQ2<Q2:Q24Q25Q1HQ2:Q28Q1HQ2=O2S2TO3Q2;O2O2Q23Q1QQ24Q25Q1HQ26Q1HQ27Q2TO3Q2:O3Q2;O2Q1PQ1QO1O3O3Q10Q1QO1Q2?Q1SQ1HO1Q2@Q1UQ1HO1Q1VQ1WQ1WQ1XQ2DQ2EQ1WO1Q2@Q1UQ1HO1Q1VQ1WQ1WQ1XQ2FQ2EQ1WO1Q1TQ1UQ1HO1Q1VQ1WQ1WQ1XQ1YQ1UQ1HO1Q1VQ1WQ1WQ1XQ1ZQ1HQ1\Q1]Q2GQ1HQ1\Q2IO3S2UO4Q1^O7Q1YQ1UQ1HO1Q1VQ1WQ1WQ1XQ1ZQ1HQ2UQ1_Q2KO4Q1^O7O7O8O8Q1aQ1cpB2126pB2127pB2128pB012?pB012@Q1HQ1HQ2LQ2MQ12Q13Q14Q1iQ14Q2NO2S2VO2Q16Q2VQ2PO2O2pB1000pB1000pB112?pB112@Q2RpB2129pB212;pB012ApB012Bf1f0O2n2001000000121000000pB212:pB212;pB212Cn0112<01020101Q17Q1;Q1hO2g00XeQ1;Q1gQ1pQ1qQ1rQ1tQ1vQ1xQ12Q1yQ1zQ13Q14Q1uO2f3Q1~Q20Q21Q22Q1HQ1PQ1QO1Q10Q1QO1Q2>Q1Hf1O2Q1SQ1HO1Q2@Q1UQ1HO1Q1VQ1WQ1WQ1XQ2FQ2EQ1WO1Q2FO8Q1aQ1cpB2126pB2127pB2128pB012?Q1HQ13Q14f0O2Q2MpB1000pB112?f0Q2Qf8O2pB2129pB212;pB012ApB012Bf1f0O2n2001000000121000000pB212:pB212;pB212CO3O6Q1<Q29Q1fO1O1g00YIQ1fO1O6Q12Q13Q14Q15Q23Q11f2f1O3S2WO1S2XO2Q16Q2XQ17Q1;Q1<Q1=Q11Q2WO2O1O2O2O2ei2D2IHpB012Di2E2tlpB012EpB012<f0O5pB0120o").
Qed.

Lemma zr_own_agree :
  forall (T : ztbl) (root : Z) (lens : list nat) (maxBits : nat)
         (ent1 ent2 : nat -> Code),
    0 < root <= 15 ->
    ValidLengths lens maxBits ->
    ZReproQ6M.zr_root_own T root lens maxBits ent1 ->
    ZReproQ6M.zr_root_own T root lens maxBits ent2 ->
    forall sym cw, code_for lens maxBits sym = Some cw ->
    Z.of_nat (length cw) <= root ->
    ent1 sym = ent2 sym.
Proof.
  intros T root lens maxBits ent1 ent2 Hroot HV Hown1 Hown2 sym cw Hcf Hfit.
  set (i := zr_cwval cw).
  pose proof (zr_cwval_range cw) as Hcr. fold i in Hcr.
  assert (Hir : 0 <= i < 2 ^ root).
  { split; [lia|].
    apply (Z.lt_le_trans _ (2 ^ Z.of_nat (length cw))); [lia|].
    apply Z.pow_le_mono_r; lia. }
  set (w := write_bits (Z.to_nat root) i).
  assert (Hkn : (length cw <= Z.to_nat root)%nat).
  { assert (HZ : Z.of_nat (length cw) <= Z.of_nat (Z.to_nat root))
      by (rewrite Z2Nat.id; lia).
    lia. }
  assert (Hwpref : firstn (length cw) w = cw).
  { unfold w. rewrite firstn_write_bits by exact Hkn.
    apply zr_write_cwval. }
  assert (KEY : forall (ent : nat -> Code) (s1 : nat) (c1 : list bool),
      code_for lens maxBits s1 = Some c1 ->
      T i = ent s1 ->
      firstn (length c1) w = c1 ->
      T i = ent sym).
  { intros ent s1 c1 Hcf1 HTi Hp1.
    pose proof (firstn_skipn (length c1) w) as FS1.
    rewrite Hp1 in FS1.
    pose proof (hdecode_complete nat Nat.eq_dec (code_table lens maxBits)
                  c1 s1 (skipn (length c1) w)
                  (code_table_prefix_free lens maxBits HV)
                  (proj2 (code_table_In_iff lens maxBits s1 c1) Hcf1)) as Hd1.
    rewrite FS1 in Hd1.
    pose proof (firstn_skipn (length cw) w) as FS0.
    rewrite Hwpref in FS0.
    pose proof (hdecode_complete nat Nat.eq_dec (code_table lens maxBits)
                  cw sym (skipn (length cw) w)
                  (code_table_prefix_free lens maxBits HV)
                  (proj2 (code_table_In_iff lens maxBits sym cw) Hcf)) as Hd0.
    rewrite FS0 in Hd0.
    rewrite Hd0 in Hd1.
    injection Hd1 as Hs _.
    rewrite Hs. exact HTi. }
  destruct (Hown1 i Hir) as (s1 & c1 & Hcf1 & _ & HT1 & _ & Hp1).
  destruct (Hown2 i Hir) as (s2 & c2 & Hcf2 & _ & HT2 & _ & Hp2).
  rewrite <- (KEY ent1 s1 c1 Hcf1 HT1 Hp1).
  exact (KEY ent2 s2 c2 Hcf2 HT2 Hp2).
Qed.

(* ==========================================================================
   2.  The vm pins at the concrete fixed tables.
   ========================================================================== *)

Definition zr_fitl_ok_at (sym : nat) : bool :=
  match code_for fixed_lit_lengths 15%nat sym with
  | Some cw => (length cw <=? 9)%nat
  | None => true
  end.

Lemma zr_fitl_all : forallb zr_fitl_ok_at (seq 0 288) = true.
Proof. ltac2:(KReplay.run1 (kr_t_FixSelCore ()) [] "p%1g00:4g000PS10g00K3S11O2g00KSQ10g00Ymg00>Ag00ZIg00[bg008FS12g00SCS13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O3Q11O3do").
Qed.

Definition zr_fitd_ok_at (sym : nat) : bool :=
  match code_for fixed_dist_lengths 15%nat sym with
  | Some cw => (length cw <=? 5)%nat
  | None => true
  end.

Lemma zr_fitd_all : forallb zr_fitd_ok_at (seq 0 32) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zr_cw_fits_l : forall sym cw,
  code_for fixed_lit_lengths 15%nat sym = Some cw ->
  Z.of_nat (length cw) <= 9.
Proof.
  intros sym cw HC.
  pose proof (code_for_range _ _ _ _ HC) as Hr.
  rewrite zr_lit_len_288 in Hr.
  pose proof (proj1 (forallb_forall zr_fitl_ok_at (seq 0 288))
                zr_fitl_all sym ltac:(apply in_seq; lia)) as HB.
  unfold zr_fitl_ok_at in HB. rewrite HC in HB.
  apply Nat.leb_le in HB. lia.
Qed.

Lemma zr_cw_fits_d : forall sym cw,
  code_for fixed_dist_lengths 15%nat sym = Some cw ->
  Z.of_nat (length cw) <= 5.
Proof.
  intros sym cw HC.
  pose proof (code_for_range _ _ _ _ HC) as Hr.
  rewrite zr_dist_len_32 in Hr.
  pose proof (proj1 (forallb_forall zr_fitd_ok_at (seq 0 32))
                zr_fitd_all sym ltac:(apply in_seq; lia)) as HB.
  unfold zr_fitd_ok_at in HB. rewrite HC in HB.
  apply Nat.leb_le in HB. lia.
Qed.

(** The DESIGN-PREMISE checks (both-fail-together at the corners). *)
Definition zr_invl_ok_at (sym : nat) : bool :=
  match code_for fixed_lit_lengths 15%nat sym with
  | None => true
  | Some _ =>
      if negb (Z.land (c_op (zr_entl_fix sym)) 64 =? 0)
         && (Z.land (c_op (zr_entl_fix sym)) 32 =? 0)
      then (257 <=? sym)%nat
           && match nth_error length_base (sym - 257)%nat with
              | None => true
              | Some _ => false
              end
      else true
  end.

Lemma zr_invl_all : forallb zr_invl_ok_at (seq 0 288) = true.
Proof. ltac2:(KReplay.run1 (kr_t_FixSelCore ()) [] "p%1g00:4g000PS10g00K3S11O2g00KSQ10g00Ymg00>Ag00\>g00[bg008FS12g00SCS13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O3Q11O3do").
Qed.

Definition zr_invd_ok_at (sym : nat) : bool :=
  match code_for fixed_dist_lengths 15%nat sym with
  | None => true
  | Some _ =>
      if negb (Z.land (c_op (zr_entd_fix sym)) 64 =? 0)
      then match nth_error dist_base sym with
           | None => true
           | Some _ => false
           end
      else true
  end.

Lemma zr_invd_all : forallb zr_invd_ok_at (seq 0 32) = true.
Proof. vm_compute. reflexivity. Qed.

(** The corner sets, pinned exactly (the invalid class at
    the concrete tables and the None-ness of its base lookups). *)
Lemma zr_invl_corners_64 :
  filter (fun sym => negb (Z.land (c_op (zr_entl_fix sym)) 64 =? 0))
         (seq 0 288) = [256; 286; 287]%nat.
Proof. ltac2:(KReplay.run1 (kr_t_FixSelCore ()) [] "p%1p'2g00:4g0000S10g00>AS11O1g00OSS12Q11g00SCS13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13g008FS14O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S15Q12Q11Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q15O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S16Q12Q11Q13Q16O1S17g00@HQ11O1O3O3O3S18O2g00KSQ10Q11O1g00]WQ11Q11g00^2g00^Pg00^mg00_Kg00`cf0O1O1g0053g005QS19Q19Q19Q19Q19Q19g0066O1O1O1O1O1O1O1O2g002IO2O1i203sympB0120g00[bQ14Q13Q17O1O2O3Q18O3do").
Qed.

Lemma zr_invl_corners_strict :
  filter (fun sym => negb (Z.land (c_op (zr_entl_fix sym)) 64 =? 0)
                     && (Z.land (c_op (zr_entl_fix sym)) 32 =? 0))
         (seq 0 288) = [286; 287]%nat.
Proof. ltac2:(KReplay.run1 (kr_t_FixSelCore ()) [] "p%1p'2g00:4g0000S10g00>AS11O1g00OSS12Q11g00SCS13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13g008FS14O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S15Q12Q11Q13Q15O1S16g00@HQ11O1O3O3S17O2g00KSQ10Q11O1g00]WQ11Q11g00b9g00^2g00^PS18g00^mS19g00_Kg00`cf0O1O1S1:g0053S1;g005QS1<Q1<Q1<Q1<Q1<Q1<g0066O1O1O1O1O1S1=O1O1O2g002IS1>O2O1Q18Q19Q1:Q1;Q1=O1O2Q1>O2O2i203sympB0120g00[bQ14Q13Q16O1O2O3Q17O3do").
Qed.

Lemma zr_invd_corners :
  filter (fun sym => negb (Z.land (c_op (zr_entd_fix sym)) 64 =? 0))
         (seq 0 32) = [30; 31]%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma zr_lenbase_none_29 : nth_error length_base 29%nat = None.
Proof. vm_compute. reflexivity. Qed.

Lemma zr_lenbase_none_30 : nth_error length_base 30%nat = None.
Proof. vm_compute. reflexivity. Qed.

Lemma zr_distbase_none_30 : nth_error dist_base 30%nat = None.
Proof. vm_compute. reflexivity. Qed.

Lemma zr_distbase_none_31 : nth_error dist_base 31%nat = None.
Proof. vm_compute. reflexivity. Qed.

(* ==========================================================================
   3.  The quantified-ent dischargers.
   ========================================================================== *)

Lemma zr_agree_l : forall entl,
  ZReproQ6M.zr_root_own lenfix 9 fixed_lit_lengths 15%nat entl ->
  forall sym cw, code_for fixed_lit_lengths 15%nat sym = Some cw ->
  entl sym = zr_entl_fix sym.
Proof.
  intros entl Hown sym cw Hcf.
  exact (zr_own_agree lenfix 9 fixed_lit_lengths 15%nat entl zr_entl_fix
           ltac:(lia) fixed_lit_valid Hown zr_ownl_fix sym cw Hcf
           (zr_cw_fits_l sym cw Hcf)).
Qed.

Lemma zr_agree_d : forall entd,
  ZReproQ6M.zr_root_own distfix 5 fixed_dist_lengths 15%nat entd ->
  forall sym cw, code_for fixed_dist_lengths 15%nat sym = Some cw ->
  entd sym = zr_entd_fix sym.
Proof.
  intros entd Hown sym cw Hcf.
  exact (zr_own_agree distfix 5 fixed_dist_lengths 15%nat entd zr_entd_fix
           ltac:(lia) fixed_dist_valid Hown zr_ownd_fix sym cw Hcf
           (zr_cw_fits_d sym cw Hcf)).
Qed.

(** The invalid-corner packs the sel mirrors thread (generic spelling;
    at the fixed lists they are discharged from ownership alone). *)
Definition zr_inv_len (ll : list nat) (entl : nat -> Code) : Prop :=
  forall sym cw, code_for ll 15%nat sym = Some cw ->
    Z.land (c_op (entl sym)) 64 <> 0 ->
    Z.land (c_op (entl sym)) 32 = 0 ->
    (257 <= sym)%nat /\ nth_error length_base (sym - 257)%nat = None.

Definition zr_inv_dist (dl : list nat) (entd : nat -> Code) : Prop :=
  forall sym cw, code_for dl 15%nat sym = Some cw ->
    Z.land (c_op (entd sym)) 64 <> 0 ->
    nth_error dist_base sym = None.

Lemma zr_invl_own : forall entl,
  ZReproQ6M.zr_root_own lenfix 9 fixed_lit_lengths 15%nat entl ->
  zr_inv_len fixed_lit_lengths entl.
Proof.
  intros entl Hown sym cw Hcf H64 H32.
  rewrite (zr_agree_l entl Hown sym cw Hcf) in H64, H32.
  pose proof (code_for_range _ _ _ _ Hcf) as Hr.
  rewrite zr_lit_len_288 in Hr.
  pose proof (proj1 (forallb_forall zr_invl_ok_at (seq 0 288))
                zr_invl_all sym ltac:(apply in_seq; lia)) as HB.
  unfold zr_invl_ok_at in HB. rewrite Hcf in HB.
  rewrite (proj2 (Z.eqb_neq (Z.land (c_op (zr_entl_fix sym)) 64) 0) H64)
    in HB.
  rewrite (proj2 (Z.eqb_eq (Z.land (c_op (zr_entl_fix sym)) 32) 0) H32)
    in HB.
  cbn [negb andb] in HB. cbv beta iota in HB.
  apply andb_prop in HB as (Hs & Hn).
  split.
  - apply Nat.leb_le in Hs. exact Hs.
  - destruct (nth_error length_base (sym - 257)%nat);
      [discriminate | reflexivity].
Qed.

Lemma zr_invd_own : forall entd,
  ZReproQ6M.zr_root_own distfix 5 fixed_dist_lengths 15%nat entd ->
  zr_inv_dist fixed_dist_lengths entd.
Proof.
  intros entd Hown sym cw Hcf H64.
  rewrite (zr_agree_d entd Hown sym cw Hcf) in H64.
  pose proof (code_for_range _ _ _ _ Hcf) as Hr.
  rewrite zr_dist_len_32 in Hr.
  pose proof (proj1 (forallb_forall zr_invd_ok_at (seq 0 32))
                zr_invd_all sym ltac:(apply in_seq; lia)) as HB.
  unfold zr_invd_ok_at in HB. rewrite Hcf in HB.
  rewrite (proj2 (Z.eqb_neq (Z.land (c_op (zr_entd_fix sym)) 64) 0) H64)
    in HB.
  cbn [negb] in HB. cbv beta iota in HB.
  destruct (nth_error dist_base sym); [discriminate | reflexivity].
Qed.

Set Printing Width 2000.
Print Assumptions zr_own_agree.
Print Assumptions zr_invl_own.
Print Assumptions zr_invd_own.
Print Assumptions zr_invl_corners_strict.
Print Assumptions zr_invd_corners.
