(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundSlow.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 6 of its 1078 lines of code are new or changed and 262 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateLz OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateBlk OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Deflate OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel TreeModel CompressModel FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflateRel RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeG RefDeflSafeFBT RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLW.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflateRel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeZ OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeT OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeG OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeFBT OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeFB OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFastM.RefDeflSafeW OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLW OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeF OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFastM RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSlow6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSlow6 RefDeflSafeI1 RefDeflSafeI2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeL2 RefDeflSafeL5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFastM OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast6 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSlow2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSlow6 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI4 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL2 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BoundDefs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_BoundSlow () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive02K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9BoundSlow9BoundCost6allpowK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9BoundSlow9BoundCost7dist_okC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9BoundSlow9BoundCost;allpow_specK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init9Datatypes9andb_propC56Stdlib6ZArith6BinInt1Z3lebC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9BoundSlow9BoundCost9dist_costK47Corelib7Numbers7BinNums8positive01C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6leb_leK47Corelib4Init5Logic3and01C46Stdlib4Bool4Bool8orb_propI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z6ltb_ltK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflSafeZ:BoundArith9phi0_monoC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflSafeZ:BoundArith4phi0C56Stdlib6ZArith6BinInt1Z;div_le_monoC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflSafeZ:BoundArith4KBLKC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05I47Corelib4Init5Logic5False00".

Module BoundCost.


From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require CompressModel DeflateOverlay RefDeflSafeZ BoundDefs.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.CompressModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateOverlay OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeZ OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundDefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition lit_ok (c : Z) : bool := arr_get static_ltree_dl c <=? 9.
Definition len_cost (lc : Z) : Z :=
  arr_get static_ltree_dl (arr_get length_code_a lc + LITERALS + 1) + arr_get extra_lbits_a (arr_get length_code_a lc).
Definition len_ok (lc : Z) : bool := if lc =? 0 then len_cost lc =? 7 else len_cost lc <=? 3 * lc + 4.
Definition dist_cost (d : Z) : Z := arr_get static_dtree_dl (d_code (d - 1)) + arr_get extra_dbits_a (d_code (d - 1)).
Definition dist_ok (d : Z) : bool := (dist_cost d <=? 18) && ((4096 <? d) || (dist_cost d <=? 15)).


Fixpoint allpow (k : nat) (f : Z -> bool) (lo : Z) : bool :=
  match k with
  | O => f lo
  | S k' => allpow k' f lo && allpow k' f (lo + 2 ^ Z.of_nat k')
  end.

Lemma allpow_spec : forall k f lo, allpow k f lo = true -> forall x, lo <= x < lo + 2 ^ Z.of_nat k -> f x = true.
Proof.
  induction k as [|k IH]; intros f lo H x Hx.
  - cbn in H, Hx. replace x with lo by lia. exact H.
  - cbn [allpow] in H. apply andb_prop in H as [H1 H2].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx by lia.
    destruct (Z_lt_le_dec x (lo + 2 ^ Z.of_nat k)); [apply (IH f lo H1); lia | apply (IH f _ H2); lia].
Qed.

Lemma lit_cost_ok : forall c, 0 <= c < 256 -> arr_get static_ltree_dl c <= 9.
Proof.
  intros c Hc. assert (R : allpow 8 lit_ok 0 = true) by (vm_compute; reflexivity).
  pose proof (allpow_spec 8 lit_ok 0 R c ltac:(change (2 ^ Z.of_nat 8) with 256; lia)) as H. unfold lit_ok in H. apply Z.leb_le in H. exact H.
Qed.

Lemma len_cost_ok : forall lc, 0 <= lc < 256 -> (lc = 0 -> len_cost lc = 7) /\ (lc <> 0 -> len_cost lc <= 3 * lc + 4).
Proof.
  intros lc Hc. assert (R : allpow 8 len_ok 0 = true) by (vm_compute; reflexivity).
  pose proof (allpow_spec 8 len_ok 0 R lc ltac:(change (2 ^ Z.of_nat 8) with 256; lia)) as H. unfold len_ok in H.
  destruct (Z.eqb_spec lc 0); [apply Z.eqb_eq in H | apply Z.leb_le in H]; split; intros; try lia.
Qed.

Lemma dist_cost_ok : forall d, 1 <= d <= 32768 -> dist_cost d <= 18 /\ (d <= 4096 -> dist_cost d <= 15).
Proof.
  ltac2:(KReplay.run1 (kr_t_BoundSlow ()) [] "p%1p'2g0000S10g000NS11g000iS12g001ES13g001cS14O1f0O2Q12f0Q13g002HS15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q14O1O1S16O1O1O1O1O1O1O1O1O1O1S17O1O1O1O1S18O2O2S19g002mg003GS1:g003gS1;O2S1<g004GS1=Q1:g004ag006CS1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>g006bO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1?g007AS1@Q13Q14O1O3Q1;O3S1AdQ1Ag008dQ1?Q1@Q13Q14O1f0f2Q10g00:KS1Bg00:kS1CO1g00;WS1DQ1CO1g00<7Q10f1O2S1Eg00<US1FQ10O1g00=3S1Gg00=WS1HQ10O1g00>BS1Ig00>aS1JQ1Jg00?AS1Kg00?aS1LQ1HQ10O1Q1IQ1JQ1JQ1Kg00@ES1MQ1HQ10O1Q1IQ1JQ1JQ1Kg00@iS1NQ10g00ATS1OQ10Q13Q14O1O2S1Pg00B7S1Qg00B^S1RQ10Q14O2S1SO4g00CAS1TO7S1UQ1MQ1HQ10O1Q1IQ1JQ1JQ1KQ1NQ10Q1SQ1QQ1OQ10Q18O2S1VO4Q1TO7O7g00CaS1WQ1JO1Q1LQ1HQ10O1Q1IQ1JQ1JQ1KQ1UQ1MQ1HQ10O1Q1IQ1JQ1JQ1KQ1NQ10Q1Sg00DCS1Xg00DjQ10Q1PQ1VO3O4Q1TO7O7O8g00EMQ1HQ10O1Q1KO2S1Yg00Eof0f2Q1<Q1=Q1:g00Faf0f2O2Q1;O3dg00GMQ10g00Glf1O3O4S1Zi204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123Q10Q19Q11Q12Q13Q14O1f1O2g00HJS1[f1g00HfQ13Q14O1Q18O2O2O2pB1000pB1123f0f3f2O2i247__arithpB2124O6Q1=Q1:Q1@f2O1Q1;O3g00ICg00IfS1\g00JCS1]f3O1Q13Q15g00KhS1^Q16O1O1O1S1_O2S1`g00LMS1ag00LjS1bQ13Q17O1S1cf3O2Q1\Q1]f3O1Q13Q1^Q1^Q1^Q14O1O1O1O1S1dO2O2S1ef0O3Q11Q1=Q1:Q1`Q1;O3Q1=Q1:Q1eQ1;O3O2Q11Q1=Q1:Q1\Q1]f4O1Q1_O2Q1;O3Q1=Q1:Q1aQ1bQ1cf4O2Q1\Q1]f4O1Q1dO2O2Q1;O3Q11Q12Q1]f5O1Q1_O2Q12f5Q1cO2Q12Q1]f6O1Q1dO2pB1000O2f0Q1=Q1:Q1\Q1]f6O1Q1_O2Q1;O3Q1=Q1:Q1aQ1bQ1cf7O2Q1\Q1]f7O1Q1dO2O2Q1;O3Q10Q10Q11Q1=Q1:Q1\f1f0O2Q1;O3Q12f2f1O2pB1000S1fQ12f1f0O2Q1=Q1:Q1\f2f1O2Q1;O3S1gpB1000Q1gQ12f3f2O2pB1000g00MGf1f0O2f1n2001000000120000000i251mpB0125i261npB0126S1hQ10Q10Q1fpB1125pB1126S1if0Q1]f9O1Q1_f2O3Q12Q1]f9O1Q1_O2g00MgQ12Q1]f:O1Q1_O2Q12f:Q1cO2S1jQ12Q1]f;O1Q1dO2pB1000f0Q1jg00NBQ1bQ1cf;O2S1kQ1\Q1]f;O1Q1dO2S1lf3O3g00N^S1mQ1=Q1:Q1kQ1;O3Q1=Q1:Q1lQ1;O3O2Q1mQ1=Q1:Q1bQ1cf<O2Q1;O3Q1=Q1:Q1\Q1]f<O1Q1dO2Q1;O3Q12Q1]f=O1Q1dO2f0Q1=Q1:Q1bQ1cf=O2Q1;O3Q10Q10Q11Q1=Q1:Q1bf1f0O2Q1;O3Q1[f2f1O2pB1000S1nQ1[f1f0O2Q1=Q1:Q1bf2f1O2Q1;O3S1opB1000Q1oQ1[f3f2O2pB1000g00O8f1f0O2f1n2001000000120000000pB0125pB0126Q10Q10Q1npB1125pB1126f0Q1cf?f1O3Q1[Q1cf?O2p-0Q10Q1BQ1CO1Q1DQ1CO1g00OXQ10Q1Ef1g00P6Q10O1O4Q1FQ10O1Q1GQ1HQ10O1Q1IQ1JQ1JQ1KQ1MQ1HQ10O1Q1IQ1JQ1JQ1KQ1NQ10Q1RQ10Q15Q14O1O2S1pQ1QQ1OQ10Q1cO2S1qO4Q1TO7Q1WQ1JO1Q1GQ1HQ10O1Q1IQ1JQ1JQ1KQ1MQ1HQ10O1Q1IQ1JQ1JQ1KQ1NQ10Q1qQ1XQ1pO4Q1TO7Q1WQ1JO1g00PTQ1HQ10O1Q1IQ1JQ1JQ1Kf3O6O8O8Q1YQ1ZpB2120pB2121pB2122pB0123i274__p1pB0127p-0Q10Q12f0Q1cO2Q1[Q1cf1O2f3pB1000pB1000pB1123pB1127f0Q12Q1]fAO1Q1dO2fAf6f1O4pB2124i282H2pB2128i291HpB2129pB0128f0O1Q1=Q1:Q1\Q1]f=O1Q1dO2Q1;O3Q1hQ1if0Q1]f?O1Q1df1O3Q12Q1]f?O1Q1dO2f0pB2128pB2129pB0128f0O1n200100000021100011000pB2128i2:2HnpB012:O4i2;2H1pB212;pB2129pB0128pB012;f1f0O2n2001000000121000000pB2129pB2129i2<1RpB212<i2=2HdpB012=i2>1dpB012>o").
Qed.


Lemma scost_sym : forall s j, sym_okb s j -> near3 s j ->
  scost s j <= 3 * symlen s j + (if sym_isdist s j then 13 else 6).
Proof.
  intros s j [Hlc Hd] HN. unfold scost, dcost, symlen, sym_xl, sym_xd, sym_lcode, sym_dcode.
  unfold near3 in HN. unfold sym_isdist in *.
  destruct (Z.eqb_spec (sym_dist s (3 * j)) 0) as [E|E]; cbn [negb].
  - pose proof (lit_cost_ok (sym_lc s (3 * j)) Hlc). lia.
  - pose proof (len_cost_ok (sym_lc s (3 * j)) Hlc) as [L0 L1]. pose proof (dist_cost_ok (sym_dist s (3 * j)) ltac:(lia)) as [D1 D2].
    unfold len_cost, dist_cost in *.
    destruct (Z.eq_dec (sym_lc s (3 * j)) 0) as [Z0|Z0].
    + specialize (L0 Z0). specialize (D2 (HN eq_refl Z0)). lia.
    + specialize (L1 Z0). lia.
Qed.

Definition nmatch (s : deflate_state) : Z := zsum (fun j => zind (sym_isdist s j)) 0 (Z.to_nat (nsym s)).

Lemma symlen_lb : forall s j, sym_okb s j -> 1 + 2 * zind (sym_isdist s j) <= symlen s j.
Proof. intros s j [Hlc _]. unfold symlen. destruct (sym_isdist s j); cbn [zind]; lia. Qed.


Lemma scost_sum_cov : forall s, 0 <= nsym s ->
  (forall j, 0 <= j < nsym s -> sym_okb s j) -> (forall j, 0 <= j < nsym s -> near3 s j) ->
  zsum (scost s) 0 (Z.to_nat (nsym s)) <= 3 * cov s + 6 * nsym s + 7 * nmatch s
  /\ nsym s + 2 * nmatch s <= cov s /\ 0 <= nmatch s <= nsym s.
Proof.
  intros s N0 OK NR. unfold cov, nmatch.
  assert (G : forall n, (n <= Z.to_nat (nsym s))%nat ->
     zsum (scost s) 0 n <= 3 * zsum (symlen s) 0 n + 6 * Z.of_nat n + 7 * zsum (fun j => zind (sym_isdist s j)) 0 n
     /\ Z.of_nat n + 2 * zsum (fun j => zind (sym_isdist s j)) 0 n <= zsum (symlen s) 0 n
     /\ 0 <= zsum (fun j => zind (sym_isdist s j)) 0 n <= Z.of_nat n).
  { induction n as [|n IH]; intros Hn; [cbn; lia|].
    rewrite !zsum_snoc, Z.add_0_l. destruct (IH ltac:(lia)) as (I1 & I2 & I3).
    pose proof (scost_sym s (Z.of_nat n) (OK (Z.of_nat n) ltac:(lia)) (NR (Z.of_nat n) ltac:(lia))) as C.
    pose proof (symlen_lb s (Z.of_nat n) (OK (Z.of_nat n) ltac:(lia))) as LB.
    destruct (sym_isdist s (Z.of_nat n)); cbn [zind] in *; lia. }
  specialize (G (Z.to_nat (nsym s)) ltac:(lia)). rewrite Z2Nat.id in G by lia. exact G.
Qed.
End BoundCost.


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BoundFw.
Module BoundFw := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundFw.


Module BoundTfb.


From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz FillWinModel CompressModel TrSmallModel FlushBlockModel DeflateOverlay.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateLz OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.FillWinModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.CompressModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.TrSmallModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.FlushBlockModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeZ RefDeflSafeFB RefDeflSafeE1 RefDeflSafeE3 RefDeflSafeE5 OverlayCoreL.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeZ.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeZ OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeFB OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeE1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeE3 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeE5 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.OverlayCoreL OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeZ.BoundArith.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition Mloc (x : deflate_state) : Z := ds_pending x + cdiv8 (ds_bi_valid x).

Lemma Mloc_W : forall x, Mloc x = cdiv8 (ov_W x).
Proof.
  intros x. unfold Mloc, ov_W. replace (8 * ds_pending x + ds_bi_valid x) with (ds_bi_valid x + 8 * ds_pending x) by lia.
  rewrite cdiv8_mul8. lia.
Qed.


Lemma branch_lenb : forall X6 buf len,
  0 <= ds_opt_len X6 < 2 ^ 40 -> 0 <= ds_static_len X6 < 2 ^ 40 -> 0 <= len < 2 ^ 40 ->
  let slb := cdiv8 (ds_static_len X6 + 3) in let olb := cdiv8 (ds_opt_len X6 + 3) in
  (tfb_branch X6 buf len = 0 -> buf <> None -> slb <= len + 3)
  /\ (tfb_branch X6 buf len = 1 -> buf <> None -> olb <= len + 3).
Proof.
  intros X6 buf len HO HS HL. cbv zeta. unfold tfb_branch.
  rewrite (wrap64_id (ds_opt_len X6 + 3 + 7)), (wrap64_id (ds_static_len X6 + 3 + 7)), (wrap64_id (len + 4)) by lia.
  rewrite !cdiv8_shiftr by lia.
  set (slb := cdiv8 (ds_static_len X6 + 3)). set (olb := cdiv8 (ds_opt_len X6 + 3)).
  destruct buf as [b|]; cbn [is_some]; [| split; intros _ C; exfalso; apply C; reflexivity].
  rewrite andb_true_r.
  destruct ((slb <=? olb) || (ds_strategy X6 =? Z_FIXED)) eqn:E.
  - destruct (Z.leb_spec (len + 4) slb) as [L1|L1]; [split; intros HH; discriminate HH|].
    rewrite Z.eqb_refl. split; [intros _ _; lia | intros HH; discriminate HH].
  - apply orb_false_iff in E as [E1 _]. apply Z.leb_gt in E1.
    destruct (Z.leb_spec (len + 4) olb) as [L1|L1]; [split; intros HH; discriminate HH|].
    destruct (Z.eqb_spec slb olb) as [E2|E2]; [lia|]. split; [intros HH; discriminate HH | intros _ _; lia].
Qed.

Lemma tsb_hP_small : forall x, ds_pending x = 0 -> 0 <= ds_bi_valid x <= 7 -> tsb_hP x <= cdiv8 (ds_bi_valid x) + 1.
Proof.
  intros x Hp Hb. unfold tsb_hP. rewrite Hp. unfold cdiv8.
  destruct (Z.leb_spec (ds_bi_valid x) 5); [Z.to_euclidean_division_equations; lia|].
  destruct (Z.leb_spec (ds_bi_valid x) 13); Z.to_euclidean_division_equations; lia.
Qed.


Lemma Mloc_bi_windup : forall x, 0 <= ds_bi_valid x <= 16 -> Mloc (bi_windup x) = Mloc x.
Proof.
  intros x H. unfold Mloc, bi_windup.
  destruct (Z.ltb_spec 8 (ds_bi_valid x)).
  - unfold put_short, put_byte. dsred. unfold cdiv8. change ((0 + 7) / 8) with 0. Z.to_euclidean_division_equations. lia.
  - destruct (Z.ltb_spec 0 (ds_bi_valid x)).
    + unfold put_byte. dsred. unfold cdiv8. change ((0 + 7) / 8) with 0. Z.to_euclidean_division_equations. lia.
    + dsred. unfold cdiv8. replace (ds_bi_valid x) with 0 by lia. reflexivity.
Qed.

Theorem tfb_bound : forall s last, fb_entry s last ->
  (fb_buf s = None -> zsum (scost s) 0 (Z.to_nat (nsym s)) <= 8 * fb_len s + 30) ->
  Mloc (tr_flush_block s (fb_buf s) (fb_len s) last) <= cdiv8 (ds_bi_valid s) + fb_len s + 5.
Proof.
  intros s last FE HNB.
  pose proof (X6n s last FE) as (P1 & P2 & P3 & P4 & _). pose proof (FEn s last FE) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & _).
  pose proof (fe_diff _ _ FE) as Fd.
  assert (Elen : fb_len s = ds_strstart s - ds_block_start s) by (unfold fb_len; apply wrap64_id; lia).
  pose proof (emit_facts s last FE overlay_core_proof) as EF. cbv zeta in EF. destruct EF as [EMy _].
  assert (EPRE : tfb_pre s (fb_buf s) (fb_len s) last = tfb_emit (tfb_branch (ov_X6 s) (fb_buf s) (fb_len s)) (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) by (apply tfb_pre_ov; lia).
  rewrite tr_flush_block_eq, EPRE.
  set (d := tfb_branch (ov_X6 s) (fb_buf s) (fb_len s)) in *.
  set (y := tfb_emit d (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) in *.
  pose proof (em_bv _ _ EMy) as BVy.
  
  assert (EFIN : Mloc (tfb_fin last y) = Mloc y).
  { unfold tfb_fin. cbv zeta. pose proof (init_block_facts y) as IB.
    assert (EI : Mloc (init_block y) = Mloc y) by (unfold Mloc; rewrite (ib_pend _ _ IB), (ib_bv _ _ IB); reflexivity).
    destruct (negb (last =? 0)); [| exact EI]. rewrite Mloc_bi_windup by (rewrite (ib_bv _ _ IB); exact BVy). exact EI. }
  rewrite EFIN, Mloc_W.
  
  pose proof (stat_val s last FE) as [SV SB].
  pose proof (tp_opt _ (tree_phase s (OP s last FE))) as HO. pose proof (tp_stat_range _ (tree_phase s (OP s last FE))) as HS.
  pose proof (branch_lenb (ov_X6 s) (fb_buf s) (fb_len s) HO HS ltac:(lia)) as [B0 B1]. cbv zeta in B0, B1. fold d in B0, B1.
  assert (SLB : fb_buf s = None -> cdiv8 (ds_static_len (ov_X6 s) + 3) <= fb_len s + 5).
  { intros EN. specialize (HNB EN). rewrite SV. unfold cdiv8. Z.to_euclidean_division_equations. lia. }
  destruct (branch_cases (ov_X6 s) (fb_buf s) (fb_len s)) as [E|[E|E]]; fold d in E.
  - 
    subst y. rewrite E. rewrite (stat_W s last FE E).
    replace (ds_bi_valid s + 3 + ds_static_len (ov_X6 s)) with (ds_bi_valid s + (ds_static_len (ov_X6 s) + 3)) by lia.
    pose proof (cdiv8_add (ds_bi_valid s) (ds_static_len (ov_X6 s) + 3) ltac:(lia) ltac:(lia)).
    destruct (fb_buf s) eqn:EB; [specialize (B0 E ltac:(discriminate)); lia | specialize (SLB eq_refl); lia].
  - 
    subst y. rewrite E. destruct (dyn_W s last FE overlay_core_proof E) as [WD LT].
    pose proof (cdiv8_le _ _ WD) as C1.
    replace (ds_bi_valid s + 3 + ds_opt_len (ov_X6 s)) with (ds_bi_valid s + (ds_opt_len (ov_X6 s) + 3)) in C1 by lia.
    pose proof (cdiv8_add (ds_bi_valid s) (ds_opt_len (ov_X6 s) + 3) ltac:(lia) ltac:(lia)).
    pose proof (cdiv8_le (ds_opt_len (ov_X6 s) + 3) (ds_static_len (ov_X6 s) + 3) ltac:(lia)).
    destruct (fb_buf s) eqn:EB; [specialize (B1 E ltac:(discriminate)); lia | specialize (SLB eq_refl); lia].
  - 
    subst y. rewrite E. destruct (sto_W s last FE E) as [WS _]. rewrite WS.
    pose proof (tsb_hP_small (ov_X6 s) P2 ltac:(rewrite P4; lia)) as HP. rewrite P4 in HP.
    unfold cdiv8 at 1. replace (8 * (tsb_hP (ov_X6 s) + 4 + fb_len s) + 7) with (7 + (tsb_hP (ov_X6 s) + 4 + fb_len s) * 8) by lia.
    rewrite Z.div_add by lia. change (7 / 8) with 0. lia.
Qed.
End BoundTfb.


Module BoundMc.


From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz FillWinModel FlushBlockModel DeflateOverlay.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZIface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateLz OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.FillWinModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.FlushBlockModel OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFastM RefDeflFast1 RefDeflSafeFB RefDeflSafeLF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeZ.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFastM OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast1 OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeFB OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeZ.BoundArith OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundSlow.BoundTfb.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition olen (s : deflate_state) : Z := Z.of_nat (length (cs_out_rev (ds_strm s))).
Definition Mc (s : deflate_state) : Z := olen s + Mloc s.

Lemma Mloc_tr_flush_bits : forall s, 0 <= ds_bi_valid s <= 16 -> Mloc (tr_flush_bits s) = Mloc s.
Proof.
  intros s H. unfold Mloc, tr_flush_bits, bi_flush, put_short, put_byte.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|N]; dsred.
  - rewrite E. unfold cdiv8. change ((0 + 7) / 8) with 0. change ((16 + 7) / 8) with 2. lia.
  - destruct (Z.leb_spec 8 (ds_bi_valid s)); dsred; [| reflexivity].
    unfold cdiv8. Z.to_euclidean_division_equations. lia.
Qed.

Lemma olen_tr_flush_bits : forall s, olen (tr_flush_bits s) = olen s.
Proof.
  intros s. unfold olen. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; unfold put_byte; dsred; reflexivity.
Qed.

Lemma Mc_flush_pending : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_pending (tr_flush_bits s) < 2 ^ 32 ->
  0 <= cs_avail_out (ds_strm (tr_flush_bits s)) -> Mc (flush_pending s) = Mc s.
Proof.
  intros s Hb Hp Ha. rewrite flush_pending_eq. cbv zeta.
  assert (E1 : Mc (tr_flush_bits s) = Mc s) by (unfold Mc; rewrite olen_tr_flush_bits, Mloc_tr_flush_bits by exact Hb; reflexivity).
  set (s1 := tr_flush_bits s) in *. clearbody s1.
  destruct (Z.eqb_spec (fp_len s1) 0) as [E0|N0]; [exact E1|].
  rewrite <- E1. unfold fp_len in *. rewrite (wrap32_id (ds_pending s1)) in * by lia.
  set (len := if cs_avail_out (ds_strm s1) <? ds_pending s1 then cs_avail_out (ds_strm s1) else ds_pending s1) in *.
  assert (Hlen : 0 <= len) by (subst len; destruct (_ <? _); lia).
  unfold Mc, olen, Mloc, fp_tail, cs_emit. cbv zeta.
  destruct (ds_pending s1 - len =? 0); dsred; rewrite rev_append_rev, length_app, length_rev;
    pose proof (arr_slice_length (ds_pending_buf s1) (ds_pending_out s1) len) as SL; unfold zlength in SL; lia.
Qed.


Lemma Mc_flush_block_only : forall s last s8,
  s8 = tr_flush_block s (fb_buf s) (fb_len s) last -> fb_post s last s8 -> 0 <= cs_avail_out (ds_strm s) ->
  2048 <= ds_lit_bufsize s <= 32768 ->
  Mc (flush_block_only s last) = olen s + Mloc s8.
Proof.
  intros s last s8 E8 FP Ha Hl. rewrite flush_block_only_eq'. rewrite <- E8.
  destruct (fp_strm _ _ _ FP) as (dt & Es & _). pose proof (fp_pending _ _ _ FP) as Pp. pose proof (fp_biv _ _ _ FP) as Pb.
  set (s9 := set_block_start s8 (ds_strstart s8)).
  assert (B9 : ds_bi_valid s9 = ds_bi_valid s8) by reflexivity.
  assert (P9 : ds_pending s9 = ds_pending s8) by reflexivity.
  assert (S9 : ds_strm s9 = ds_strm s8) by reflexivity.
  rewrite Mc_flush_pending.
  - unfold Mc, olen, Mloc. rewrite S9, B9, P9, Es. unfold cset_data_type; cbn [cs_out_rev]. reflexivity.
  - rewrite B9. exact Pb.
  - destruct (tr_flush_bits_cases s9) as [E|[E|E]]; rewrite E; unfold put_byte; dsred; rewrite ?P9; lia.
  - assert (ES : ds_strm (tr_flush_bits s9) = ds_strm s9)
      by (destruct (tr_flush_bits_cases s9) as [E|[E|E]]; rewrite E; unfold put_byte; dsred; reflexivity).
    rewrite ES, S9, Es. unfold cset_data_type; cbn [cs_avail_out]. exact Ha.
Qed.
End BoundMc.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateRc.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeZ.BoundArith OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundDefs OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundSlow.BoundCost OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundFw OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundSlow.BoundTfb OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BoundSlow.BoundMc OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateRc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section SlowB.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Variable flush : Z.
  Variable IN0 : Z.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis HFB : FB_CALL.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Definition Apos (s : deflate_state) : Z :=
    IN0 + cs_next_in (ds_strm s) - ds_lookahead s - (ds_strstart s - ds_block_start s).
  Definition Psi (s : deflate_state) : Z := phi0 (Apos s) - Mc s.
  Definition BT (s : deflate_state) : Prop := COV s /\ 0 <= Apos s.

  
  Lemma COV_same : forall s s',
    ds_pending_buf s' = ds_pending_buf s -> ds_lit_bufsize s' = ds_lit_bufsize s -> ds_sym_next s' = ds_sym_next s ->
    ds_strstart s' - ds_block_start s' = ds_strstart s - ds_block_start s -> ds_match_available s' = ds_match_available s ->
    nbP s' -> ds_match_length s' = ds_match_length s ->
    wrap32 (ds_strstart s' - ds_match_start s') = wrap32 (ds_strstart s - ds_match_start s) ->
    COV s -> COV s'.
  Proof.
    intros s s' EP EL EN ED EM NB EML EW [C1 C2 C3 C4 C5]. constructor.
    - rewrite (cov_same s s' EP EL EN), ED, EM. exact C1.
    - exact (near_same s s' EP EL EN C2).
    - exact NB.
    - rewrite EML, EW. exact C4.
    - rewrite EML, EM. exact C5.
  Qed.

  
  Lemma bfill : forall s, STI c0 s0 s -> BT s ->
    BT (fst (st_fill s flush)) /\ Psi (fst (st_fill s flush)) = Psi s.
  Proof.
    intros s HF [HC HA]. unfold st_fill.
    destruct (ds_lookahead s <? MIN_LOOKAHEAD); [| cbn [fst]; split; [split; assumption | reflexivity]].
    assert (E : fst (if (ds_lookahead (fill_window s) <? MIN_LOOKAHEAD) && (flush =? Z_NO_FLUSH) then (fill_window s, Some (LRet need_more))
                     else if ds_lookahead (fill_window s) =? 0 then (fill_window s, Some LBreak) else (fill_window s, None)) = fill_window s)
      by (destruct (_ && _); [reflexivity | destruct (_ =? 0); reflexivity]).
    rewrite E. clear E.
    pose proof (fill_window_keep s) as K. pose proof (fwG_fields _ _ (fwG_fill_window s)) as (_ & ED & EI & _ & EW).
    destruct K as (Kp & _ & Kbv & _ & Kpb & Klbs & _ & Ksn & _ & _ & _ & Kml & _ & Kma & _ & _ & _ & Kor & _ & _ & Kla).
    assert (EA : Apos (fill_window s) = Apos s) by (unfold Apos; lia).
    split.
    - split; [| rewrite EA; exact HA].
      apply (COV_same s); try assumption. apply nbP_fill_window. exact (cv_nb _ HC).
    - unfold Psi. rewrite EA. f_equal. unfold Mc, olen, Mloc. rewrite Kor, Kp, Kbv. reflexivity.
  Qed.

  
  Definition FLP (x : deflate_state) : Prop :=
    dwf x /\ SV c0 x /\ DXX x /\ fb_entry x 0 /\ ds_status x <> FINISH_STATE /\ dmode x <> 0 /\ KV x = KV s0
    /\ cov x = ds_strstart x - ds_block_start x /\ (forall j, 0 <= j < nsym x -> near3 x j) /\ nbP x /\ 0 <= Apos x.

  Lemma fb_len_eq : forall x last, fb_entry x last -> fb_len x = ds_strstart x - ds_block_start x.
  Proof. intros x last FE. pose proof (fe_diff _ _ FE). unfold fb_len. apply wrap64_id. lia. Qed.

  Lemma FLP_sizes : forall x, FLP x -> ds_lit_bufsize x = 16384 /\ ds_w_size x = 32768.
  Proof. intros x (_ & _ & _ & _ & _ & _ & K & _). pose proof (KV_fields _ _ K) as (A & _ & B & _). rewrite A, B. auto. Qed.

  
  Lemma FLP_nobuf : forall x last, FLP x -> fb_entry x last -> fb_buf x = None ->
    zsum (scost x) 0 (Z.to_nat (nsym x)) <= 8 * fb_len x + 30.
  Proof.
    intros x last P FE EB. pose proof (FLP_sizes x P) as [Elbs Ews].
    destruct P as (_ & _ & _ & _ & _ & _ & _ & CV & NR & NB & _).
    rewrite (fb_len_eq x last FE).
    pose proof (fe_nsym _ _ FE) as Hn. pose proof (scost_sum_cov x (proj1 Hn) (fe_syms _ _ FE) NR) as (S1 & S2 & S3).
    assert (Hbs : ds_block_start x < 0) by (unfold fb_buf in EB; destruct (Z.leb_spec 0 (ds_block_start x)); [discriminate EB | assumption]).
    specialize (NB Hbs). rewrite Ews in NB. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in NB. rewrite Elbs in Hn. rewrite CV in *.
    lia.
  Qed.

  Lemma bflush_gen : forall x last, FLP x -> fb_entry x last -> 0 <= last <= 1 ->
    let x' := flush_block_only x last in
    Mc x' <= Mc x + (ds_strstart x - ds_block_start x) + 5
    /\ Apos x' = Apos x + (ds_strstart x - ds_block_start x)
    /\ ds_sym_next x' = 0 /\ ds_block_start x' = ds_strstart x /\ ds_strstart x' = ds_strstart x
    /\ ds_match_length x' = ds_match_length x /\ PF x' = PF x /\ ds_lookahead x' = ds_lookahead x.
  Proof.
    intros x last P FE Hlast x'. pose proof P as (D & V & XX & _ & Hst & Hm & K & CV & NR & NB & HA).
    pose proof (flush_block_only_factsW c0 x last HFB HC0w D V XX FE Hst Hm) as F. cbv zeta in F. fold x' in F.
    destruct F as (_ & _ & _ & _ & EPF & Estr & Elook & Ebs & Eml & _ & Esn & _ & _ & Enin).
    destruct (HFB x last FE) as [_ FP].
    pose proof (tfb_bound x last FE (FLP_nobuf x last P FE)) as TB. pose proof (fb_len_eq x last FE) as EL.
    pose proof (Mc_flush_block_only x last _ eq_refl FP (proj1 (fe_aout _ _ FE)) (fe_lbs _ _ FE)) as EM. fold x' in EM.
    split; [| split; [| repeat split; assumption]].
    - rewrite EM. unfold Mc, Mloc at 2. rewrite (fe_pending _ _ FE). lia.
    - unfold Apos. rewrite Enin, Elook, Ebs, Estr. lia.
  Qed.

  
  
  

  Definition symview (s : deflate_state) := (ds_pending_buf s, ds_lit_bufsize s, ds_sym_next s).

  Lemma symview_fields : forall s s', symview s' = symview s ->
    ds_pending_buf s' = ds_pending_buf s /\ ds_lit_bufsize s' = ds_lit_bufsize s /\ ds_sym_next s' = ds_sym_next s.
  Proof. intros s s' E. unfold symview in E. injection E as E1 E2 E3. auto. Qed.

  Lemma slow_insert_symview : forall n s mi, symview (deflate_slow_insert n s mi) = symview s.
  Proof.
    induction n as [|n IH]; intros s mi; [reflexivity|].
    cbn [deflate_slow_insert]. unfold insert_string.
    destruct (ds_strstart (set_strstart s (ds_strstart s + 1)) <=? mi); dsred;
      (destruct (negb _); [rewrite IH|]; unfold symview; dsred; reflexivity).
  Qed.

  Lemma sdist_symview : forall s4,
    symview (fst (st_sdist s4)) = symview (fst (tr_tally_dist s4 (wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)) (ds_prev_length s4 - 3))).
  Proof.
    intros s4. unfold st_sdist. destruct (tr_tally_dist s4 _ _) as [t b]. cbn [fst].
    unfold symview at 1. dsred.
    pose proof (symview_fields _ _ (slow_insert_symview (Z.to_nat (ds_prev_length (set_prev_length (set_lookahead t (wrap32 (ds_lookahead t - (ds_prev_length t - 1)))) (ds_prev_length (set_lookahead t (wrap32 (ds_lookahead t - (ds_prev_length t - 1)))) - 2))))
                  (set_prev_length (set_lookahead t (wrap32 (ds_lookahead t - (ds_prev_length t - 1)))) (ds_prev_length (set_lookahead t (wrap32 (ds_lookahead t - (ds_prev_length t - 1)))) - 2))
                  (wrap32 (ds_strstart s4 + ds_lookahead s4 - 3)))) as (E1 & E2 & E3).
    dsred in E1. dsred in E2. dsred in E3. rewrite E1, E2, E3. reflexivity.
  Qed.

  
  Lemma s4_block : forall s1 s2 s4, STI c0 s0 s1 -> SMREL s1 s2 s4 ->
    BQ s4 /\ nsym s4 = nsym s1 /\ cov s4 = cov s1 /\ (forall j, 0 <= j < nsym s1 -> near3 s1 j -> near3 s4 j)
    /\ ds_lit_bufsize s4 + ds_sym_next s4 + 3 <= arr_len (ds_pending_buf s4) /\ 0 <= ds_lit_bufsize s4 /\ nsym s4 + 2 < 65536
    /\ L_CODES <= arr_len (ds_dyn_ltree_fc s4) /\ D_CODES <= arr_len (ds_dyn_dtree_fc s4)
    /\ ds_block_start s4 = ds_block_start s1 /\ ds_w_size s4 = ds_w_size s1 /\ ds_strm s4 = ds_strm s1
    /\ ds_pending s4 = ds_pending s1 /\ ds_bi_valid s4 = ds_bi_valid s1.
  Proof.
    intros s1 s2 s4 HF MR.
    pose proof (STI_facts c0 s0 s1 HF) as (D & X & V & Sw & Sh & Sl & Hma & Hml & Hpl & Hn & Hsn & Hse & _).
    destruct MR as (T4 & Estr4 & Elook4 & Esn4 & Epb4 & Elfc4 & Edfc4 & _).
    pose proof (TS_fields _ _ T4) as (_ & (_ & Ews4 & _) & (Ebs4 & _ & _ & Elbs4 & Ebl4 & _) & _ & (Estrm4 & Epd4 & _ & Ebv4 & _) & _).
    assert (BQ4 : BQ s4).
    { apply (BQ_same s1); [rewrite Epb4 | rewrite Elbs4 | rewrite Esn4 | rewrite Elfc4 | rewrite Edfc4 | rewrite Ebl4 |]; try reflexivity. exact (DX_BQ s1 X). }
    assert (N4 : nsym s4 = nsym s1) by (unfold nsym; rewrite Esn4; reflexivity).
    pose proof (df_tl _ D) as TL. unfold tree_lens in TL.
    split; [exact BQ4|]. split; [exact N4|]. split; [apply cov_same; assumption|].
    split. { intros j Hj NJ. destruct (sym_view_same s1 s4 Epb4 Elbs4 (3 * j)) as [Ed Ec]. exact (near3_same s1 s4 j Ed Ec NJ). }
    split; [rewrite Elbs4, Esn4, Epb4, (df_bl _ D); lia|]. split; [rewrite Elbs4; lia|]. split; [rewrite N4; lia|].
    split; [rewrite Elfc4; unfold L_CODES; lia|]. split; [rewrite Edfc4; unfold D_CODES; lia|].
    repeat split; assumption.
  Qed.

  
  
  

  Lemma bdist : forall s1 s2 s4, STI c0 s0 s1 -> 1 <= ds_lookahead s1 -> SHREL s1 s2 -> SMREL s1 s2 s4 -> dist_cond s4 = true -> BT s1 ->
    let s7 := fst (st_sdist s4) in
    BT s7 /\ Psi s7 = Psi s1 /\ cov s7 = ds_strstart s7 - ds_block_start s7
    /\ (forall j, 0 <= j < nsym s7 -> near3 s7 j) /\ nbP s7 /\ 0 <= Apos s7.
  Proof.
    intros s1 s2 s4 HF Hl1 HR MR Hdc [HC HA] s7.
    pose proof (STI_facts c0 s0 s1 HF) as (D & X & V & Sw & Sh & Sl & Hma & Hml & Hpl & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext & Hma11 & H31).
    pose proof (sdist_stage c0 s0 s1 s2 s4 HF Hl1 HR MR Hdc) as SD. cbv zeta in SD. fold s7 in SD.
    destruct SD as (R & _ & Hml3 & Hmll & Hstr3 & _).
    destruct (s4_block s1 s2 s4 HF MR) as (BQ4 & N4 & C4 & NR4 & Room & Lb0 & Nn & TLl & TLd & Ebs4 & Ews4 & Estrm4 & Epd4 & Ebv4).
    pose proof MR as (_ & Estr4 & _ & _ & _ & _ & _ & _ & _ & _ & Epl4 & Epm4 & _).
    destruct (H31 ltac:(unfold MIN_MATCH; lia)) as (_ & _ & Hw).
    
    set (d := wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)).
    assert (Ed : d = wrap32 (ds_strstart s1 - ds_match_start s1) - 1).
    { subst d. rewrite Estr4, Epm4. replace (ds_strstart s1 - 1 - ds_match_start s1) with (ds_strstart s1 - ds_match_start s1 - 1) by lia.
      apply wrap32_pred. lia. }
    assert (Hd : 1 <= d <= 32768) by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hw; lia).
    destruct (BQ_tally_dist s4 BQ4 Room Lb0 Nn TLl TLd d (ds_prev_length s4 - 3) Hd) as (_ & N5 & Dn & Ln & OLD). cbv zeta in N5, Dn, Ln, OLD.
    set (r := fst (tr_tally_dist s4 d (ds_prev_length s4 - 3))) in *.
    pose proof (symview_fields _ _ (sdist_symview s4)) as (Vp & Vl & Vn). fold d r s7 in Vp, Vl, Vn.
    assert (Elc : sym_lc r (3 * nsym s4) = ds_match_length s1 - 3) by (rewrite Ln, Epl4; apply wrap8_id; lia).
    assert (SL : symlen r (nsym s4) = ds_match_length s1) by (rewrite symlen_match by (rewrite Dn; lia); rewrite Elc; lia).
    assert (Cr : cov r = cov s1 + ds_match_length s1).
    { rewrite (cov_snoc s4 r (proj1 (proj2 BQ4)) N5 OLD), C4, SL. reflexivity. }
    assert (NRr : forall j, 0 <= j < nsym r -> near3 r j).
    { apply (near_snoc s4 r (proj1 (proj2 BQ4)) N5 OLD).
      - intros j Hj. apply NR4; [lia|]. apply (cv_near _ HC). lia.
      - unfold near3. intros _ Z0. rewrite Dn. rewrite Elc in Z0. pose proof (cv_pm _ HC ltac:(lia)). lia. }
    destruct R as (T7 & Estr7 & Elook7 & Eml7 & Ema7 & _).
    pose proof (TS_fields _ _ T7) as (_ & (_ & Ews7 & _) & (Ebs7 & _) & _ & (Estrm7 & Epd7 & _ & Ebv7 & _) & _).
    pose proof (cv_cov _ HC) as CC. pose proof (cv_ma _ HC ltac:(lia)) as MA1.
    assert (C7 : cov s7 = ds_strstart s7 - ds_block_start s7) by (rewrite (cov_same r s7 Vp Vl Vn), Cr, CC, Estr7, Ebs7, MA1; lia).
    assert (NR7 : forall j, 0 <= j < nsym s7 -> near3 s7 j) by (exact (near_same r s7 Vp Vl Vn NRr)).
    assert (NB7 : nbP s7).
    { unfold nbP. rewrite Ebs7, Ews7, Estr7. intros Hb. pose proof (cv_nb _ HC Hb). lia. }
    assert (EA : Apos s7 = Apos s1) by (unfold Apos; rewrite Estrm7, Elook7, Estr7, Ebs7; lia).
    split; [| split; [| split; [exact C7 | split; [exact NR7 | split; [exact NB7 | rewrite EA; exact HA]]]]].
    - split; [| rewrite EA; exact HA]. constructor.
      + rewrite C7, Ema7. lia.
      + exact NR7.
      + exact NB7.
      + rewrite Eml7. intros HH; discriminate HH.
      + rewrite Eml7. intros HH; lia.
    - unfold Psi. rewrite EA. f_equal. unfold Mc, olen, Mloc. rewrite Estrm7, Epd7, Ebv7. reflexivity.
  Qed.

  
  
  

  Lemma cov_nil : forall x, ds_sym_next x = 0 -> cov x = 0 /\ nsym x = 0.
  Proof. intros x E. unfold cov, nsym. rewrite E. split; reflexivity. Qed.

  Lemma bflush_full : forall x, FLP x -> ds_sym_next x = ds_sym_end x ->
    let x' := flush_block_only x 0 in
    Psi x <= Psi x' /\ 0 <= Apos x'
    /\ ds_sym_next x' = 0 /\ ds_block_start x' = ds_strstart x /\ ds_strstart x' = ds_strstart x
    /\ ds_match_length x' = ds_match_length x /\ PF x' = PF x /\ ds_lookahead x' = ds_lookahead x.
  Proof.
    intros x P Efull x'. pose proof (FLP_sizes x P) as [Elbs _].
    pose proof P as (_ & _ & _ & FE & _ & _ & _ & CV & NR & _ & HA).
    destruct (bflush_gen x 0 P FE ltac:(lia)) as (HM & EA & R). fold x' in HM, EA, R.
    pose proof (fe_nsym _ _ FE) as Hn. pose proof (scost_sum_cov x (proj1 Hn) (fe_syms _ _ FE) NR) as (_ & S2 & S3).
    assert (HN : nsym x = 16383).
    { pose proof (fe_sn _ _ FE) as Esn. pose proof (fe_symend _ _ FE) as Ese. rewrite Elbs in Ese. lia. }
    assert (HL : KBLK <= ds_strstart x - ds_block_start x) by (unfold KBLK; rewrite <- CV; lia).
    pose proof (phi0_step (Apos x) (ds_strstart x - ds_block_start x) HA HL) as PS.
    split; [unfold Psi; rewrite EA; lia|]. split; [rewrite EA; unfold KBLK in HL; lia | exact R].
  Qed.

  
  
  

  Lemma st_lm_near : forall s3 hh, ds_match_length s3 = 2 ->
    ds_match_length (st_lm s3 hh) = 3 -> wrap32 (ds_strstart (st_lm s3 hh) - ds_match_start (st_lm s3 hh)) <= 4096.
  Proof.
    intros s3 hh E2. unfold st_lm. destruct (sl_lm_cond s3 hh); [| rewrite E2; intros HH; discriminate HH].
    set (s1 := set_match_length (fst (longest_match s3 hh)) (snd (longest_match s3 hh))).
    destruct (sl_filter s1) eqn:EF; [dsred; intros HH; discriminate HH|].
    intros E3. unfold sl_filter in EF. rewrite E3 in EF. cbn [Z.leb Z.compare Pos.compare Pos.compare_cont Z.eqb Pos.eqb andb] in EF.
    apply orb_false_iff in EF as [_ EF]. apply Z.ltb_ge in EF. exact EF.
  Qed.

  
  Lemma pm_next : forall str ms, wrap32 (str - ms) <= 4096 -> wrap32 (str + 1 - ms) <= 4097.
  Proof.
    intros str ms H. replace (str + 1 - ms) with (str - ms + 1) by lia. rewrite wrap32_succ; [lia|]. pose proof (wrap32_range (str - ms)). lia.
  Qed.

  
  
  

  Lemma bavail : forall s1 s2 s4, STI c0 s0 s1 -> SMREL s1 s2 s4 -> ds_match_available s4 = 0 ->
    (ds_match_length s4 = 3 -> wrap32 (ds_strstart s4 - ds_match_start s4) <= 4096) -> BT s1 ->
    let s7 := fst (st_avail s4) in BT s7 /\ Psi s7 = Psi s1.
  Proof.
    intros s1 s2 s4 HF MR Hma0 HPM [HC HA] s7.
    destruct (s4_block s1 s2 s4 HF MR) as (_ & N4 & C4 & NR4 & _ & _ & _ & _ & _ & Ebs4 & Ews4 & Estrm4 & Epd4 & Ebv4).
    pose proof MR as (_ & Estr4 & Elook4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ema4 & _).
    subst s7. unfold st_avail. cbn [fst].
    assert (EA : Apos (set_lookahead (set_strstart (set_match_available s4 1) (ds_strstart s4 + 1)) (ds_lookahead s4 - 1)) = Apos s1)
      by (unfold Apos; dsred; rewrite Estrm4, Elook4, Estr4, Ebs4; lia).
    split; [split; [| rewrite EA; exact HA] | unfold Psi; rewrite EA; f_equal; unfold Mc, olen, Mloc; dsred; rewrite Estrm4, Epd4, Ebv4; reflexivity].
    pose proof (cv_cov _ HC) as CC. rewrite <- Ema4, Hma0 in CC.
    set (s7 := set_lookahead (set_strstart (set_match_available s4 1) (ds_strstart s4 + 1)) (ds_lookahead s4 - 1)).
    assert (V7 : ds_pending_buf s7 = ds_pending_buf s4 /\ ds_lit_bufsize s7 = ds_lit_bufsize s4 /\ ds_sym_next s7 = ds_sym_next s4) by (subst s7; dsred; auto).
    destruct V7 as (Vp & Vl & Vn).
    constructor.
    - rewrite (cov_same s4 s7 Vp Vl Vn), C4, CC. subst s7; dsred. rewrite Estr4, Ebs4. lia.
    - apply (near_same s4 s7 Vp Vl Vn). intros k Hk. apply NR4; [lia|]. apply (cv_near _ HC). lia.
    - subst s7; dsred. rewrite Ebs4, Ews4, Estr4. intros Hb. pose proof (cv_nb _ HC Hb). lia.
    - subst s7; dsred. intros E3. apply pm_next. exact (HPM E3).
    - subst s7; dsred. intros _. reflexivity.
  Qed.

  
  
  

  
  Definition adv1 (x : deflate_state) : deflate_state := set_lookahead (set_strstart x (ds_strstart x + 1)) (ds_lookahead x - 1).

  Lemma adv1_BT : forall x, ds_match_available x = 1 ->
    cov x = ds_strstart x - ds_block_start x -> (forall j, 0 <= j < nsym x -> near3 x j) -> nbP x ->
    (ds_match_length x = 3 -> wrap32 (ds_strstart x - ds_match_start x) <= 4096) -> 0 <= Apos x ->
    BT (adv1 x) /\ Psi (adv1 x) = Psi x.
  Proof.
    intros x Hma C NR NB HPM HA. unfold adv1.
    set (y := set_lookahead (set_strstart x (ds_strstart x + 1)) (ds_lookahead x - 1)).
    assert (V : ds_pending_buf y = ds_pending_buf x /\ ds_lit_bufsize y = ds_lit_bufsize x /\ ds_sym_next y = ds_sym_next x) by (subst y; dsred; auto).
    destruct V as (Vp & Vl & Vn).
    assert (EA : Apos y = Apos x) by (subst y; unfold Apos; dsred; lia).
    split; [split; [| rewrite EA; exact HA] | unfold Psi; rewrite EA; f_equal].
    constructor.
    - rewrite (cov_same x y Vp Vl Vn), C. subst y; dsred. lia.
    - exact (near_same x y Vp Vl Vn NR).
    - subst y; unfold nbP in *; dsred. intros Hb. specialize (NB Hb). lia.
    - subst y; dsred. intros E3. apply pm_next. exact (HPM E3).
    - subst y; dsred. intros _. exact Hma.
  Qed.

  Lemma blit : forall s1 s2 s4, STI c0 s0 s1 -> 1 <= ds_lookahead s1 -> SHREL s1 s2 -> SMREL s1 s2 s4 ->
    dist_cond s4 = false -> ds_match_available s4 = 1 ->
    (ds_match_length s4 = 3 -> wrap32 (ds_strstart s4 - ds_match_start s4) <= 4096) -> BT s1 ->
    let s7 := fst (st_slit s4) in BT s7 /\ Psi s1 <= Psi s7.
  Proof.
    intros s1 s2 s4 HF Hl1 HR MR Hdc Hma4 HPM [HC HA] s7.
    destruct (s4_block s1 s2 s4 HF MR) as (BQ4 & N4 & C4 & NR4 & Room & Lb0 & Nn & TLl & _ & Ebs4 & Ews4 & Estrm4 & Epd4 & Ebv4).
    pose proof MR as (_ & Estr4 & Elook4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ema4 & _).
    pose proof (STI_facts c0 s0 s1 HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsn1 & Hse1 & Hstr1 & _).
    pose proof (smid_facts c0 s0 HC0 s1 s2 s4 HF Hl1 HR MR Hdc Hma4) as SM. cbv zeta in SM.
    set (c := arr_get (ds_window s4) (ds_strstart s4 - 1)) in *.
    destruct (BQ_tally_lit s4 BQ4 Room Lb0 Nn TLl c) as (_ & N5 & Dn & _ & OLD). cbv zeta in N5, Dn, OLD.
    pose proof (tally_lit_facts s4 c) as (TK & _). cbv zeta in TK.
    subst s7. unfold st_slit. fold c.
    destruct (tr_tally_lit s4 c) as [s5 b]. cbn [fst snd] in SM, N5, Dn, OLD, TK |- *.
    destruct SM as (Ebf & D5 & V5 & XX5 & FE5 & HK5 & _ & Hst5 & Hm5 & Estrm5 & Estr5 & Elook5 & _ & _ & Hma5 & _ & _ & _ & N5' & Elbs5).
    destruct TK as (_ & _ & _ & _ & _ & _ & Kbs & Kml & Kms & _ & _ & _ & Kpd & _ & Kbv & _ & _ & _ & _ & Kws & _).
    pose proof (cv_cov _ HC) as CC. rewrite <- Ema4, Hma4 in CC.
    assert (C5 : cov s5 = ds_strstart s5 - ds_block_start s5).
    { rewrite (cov_snoc s4 s5 (proj1 (proj2 BQ4)) N5 OLD), C4, (symlen_lit s5 _ Dn), CC, Estr5, Kbs, Ebs4. lia. }
    assert (NR5 : forall j, 0 <= j < nsym s5 -> near3 s5 j).
    { apply (near_snoc s4 s5 (proj1 (proj2 BQ4)) N5 OLD); [| exact (near3_lit s5 _ Dn)].
      intros j Hj. apply NR4; [lia|]. apply (cv_near _ HC). lia. }
    assert (NB5 : nbP s5) by (unfold nbP; rewrite Kbs, Kws, Ebs4, Ews4, Estr5; exact (cv_nb _ HC)).
    assert (EA5 : Apos s5 = Apos s1) by (unfold Apos; rewrite Estrm5, Elook5, Estr5, Kbs, Ebs4; lia).
    assert (EM5 : Mc s5 = Mc s1) by (unfold Mc, olen, Mloc; rewrite Estrm5, Kpd, Kbv, Epd4, Ebv4; reflexivity).
    assert (HPM5 : ds_match_length s5 = 3 -> wrap32 (ds_strstart s5 - ds_match_start s5) <= 4096)
      by (rewrite Kml, Kms, Estr5, <- Estr4; exact HPM).
    assert (EP5 : Psi s5 = Psi s1) by (unfold Psi; rewrite EA5, EM5; reflexivity).
    fold (adv1 (if b then flush_block_only s5 0 else s5)).
    destruct b.
    - 
      assert (P5 : FLP s5).
      { split; [exact D5|]. split; [exact V5|]. split; [exact XX5|]. split; [exact FE5|]. split; [exact Hst5|]. split; [rewrite Hm5; lia|].
        split; [exact HK5|]. split; [exact C5|]. split; [exact NR5|]. split; [exact NB5 | rewrite EA5; exact HA]. }
      assert (Efull : ds_sym_next s5 = ds_sym_end s5).
      { symmetry in Ebf. apply Z.eqb_eq in Ebf. pose proof (fe_sn _ _ FE5) as E1. pose proof (fe_symend _ _ FE5) as E2. rewrite E1, E2, N5', Elbs5. lia. }
      destruct (bflush_full s5 P5 Efull) as (HP & HA6 & Esn6 & Ebs6 & Estr6 & Eml6 & EPF6 & _).
      set (s6 := flush_block_only s5 0) in *.
      pose proof (PF_fields _ _ EPF6) as (_ & (_ & _ & _ & Ema6 & _) & _ & (_ & _ & _ & _ & _ & _ & _ & Ems6 & _)).
      destruct (cov_nil s6 Esn6) as [C6 N6].
      destruct (adv1_BT s6) as [B7 E7].
      + rewrite Ema6. exact Hma5.
      + rewrite C6, Ebs6, Estr6. lia.
      + intros j Hj. rewrite N6 in Hj. lia.
      + unfold nbP. rewrite Ebs6. pose proof (fe_str _ _ FE5). lia.
      + rewrite Eml6, Estr6, Ems6. exact HPM5.
      + exact HA6.
      + split; [exact B7 | rewrite E7, <- EP5; exact HP].
    - destruct (adv1_BT s5 Hma5 C5 NR5 NB5 HPM5 ltac:(rewrite EA5; exact HA)) as [B7 E7].
      split; [exact B7 | rewrite E7, EP5; lia].
  Qed.

  
  
  

  Lemma fst_st_bflush : forall x b, fst (st_bflush x b) = if b then flush_block_only x 0 else x.
  Proof.
    intros x b. unfold st_bflush. destruct b; [| reflexivity]. rewrite flush_block_eq'.
    destruct (cs_avail_out (ds_strm (flush_block_only x 0)) =? 0); reflexivity.
  Qed.

  Lemma bdistf : forall s1 s2 s4, STI c0 s0 s1 -> 1 <= ds_lookahead s1 -> SHREL s1 s2 -> SMREL s1 s2 s4 -> dist_cond s4 = true -> BT s1 ->
    let r := st_bflush (fst (st_sdist s4)) (snd (st_sdist s4)) in BT (fst r) /\ Psi s1 <= Psi (fst r).
  Proof.
    intros s1 s2 s4 HF Hl1 HR MR Hdc HB.
    destruct (bdist s1 s2 s4 HF Hl1 HR MR Hdc HB) as (B7 & E7 & C7 & NR7 & NB7 & HA7).
    pose proof (sdist_stage c0 s0 s1 s2 s4 HF Hl1 HR MR Hdc) as SD. cbv zeta in SD. destruct SD as (R & Ebf & Hml3 & Hmll & _).
    pose proof (sdist_send c0 s0 s1 _ HF R Hml3 Hmll) as SE.
    pose proof (send_facts c0 s0 HC0 s1 _ _ 1 HF SE) as SF.
    destruct SF as (D7 & V7 & HK7 & _ & Hm7 & Hst7 & _ & _ & _ & _ & N7 & _ & Elbs7 & _ & FE7 & XX7 & _).
    pose proof (STI_facts c0 s0 s1 HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsn1 & Hse1 & _).
    set (s7 := fst (st_sdist s4)) in *. cbv zeta. rewrite fst_st_bflush.
    destruct (snd (st_sdist s4)); [| split; [exact B7 | rewrite E7; lia]].
    assert (P7 : FLP s7).
    { split; [exact D7|]. split; [exact V7|]. split; [exact XX7|]. split; [exact FE7|]. split; [exact Hst7|]. split; [rewrite Hm7; lia|].
      split; [exact HK7|]. split; [exact C7|]. split; [exact NR7|]. split; [exact NB7 | exact HA7]. }
    assert (Efull : ds_sym_next s7 = ds_sym_end s7).
    { symmetry in Ebf. apply Z.eqb_eq in Ebf. pose proof (fe_sn _ _ FE7) as E1. pose proof (fe_symend _ _ FE7) as E2. rewrite E1, E2, N7, Elbs7. lia. }
    destruct (bflush_full s7 P7 Efull) as (HP & HA8 & Esn8 & Ebs8 & Estr8 & Eml8 & EPF8 & _).
    set (s8 := flush_block_only s7 0) in *.
    pose proof (PF_fields _ _ EPF8) as (_ & (_ & _ & _ & Ema8 & _) & _).
    destruct (cov_nil s8 Esn8) as [C8 N8]. destruct R as (_ & _ & _ & Eml7 & Ema7 & _).
    split; [| rewrite <- E7; exact HP].
    split; [| exact HA8]. constructor.
    - rewrite C8, Ebs8, Estr8, Ema8, Ema7. lia.
    - intros j Hj. rewrite N8 in Hj. lia.
    - rewrite Ebs8. pose proof (fe_str _ _ FE7). lia.
    - rewrite Eml8, Eml7. intros HH; discriminate HH.
    - rewrite Eml8, Eml7. intros HH; lia.
  Qed.

  
  
  

  Lemma bdecide : forall s1 s2 s4, STI c0 s0 s1 -> 1 <= ds_lookahead s1 -> SHREL s1 s2 -> SMREL s1 s2 s4 ->
    (ds_match_length s4 = 3 -> wrap32 (ds_strstart s4 - ds_match_start s4) <= 4096) -> BT s1 ->
    BT (fst (st_decide s4)) /\ Psi s1 <= Psi (fst (st_decide s4)).
  Proof.
    intros s1 s2 s4 HF Hl1 HR MR HPM HB. unfold st_decide.
    destruct (dist_cond s4) eqn:Hdc; [exact (bdistf s1 s2 s4 HF Hl1 HR MR Hdc HB)|].
    pose proof (STI_facts c0 s0 s1 HF) as (_ & _ & _ & _ & _ & _ & Hma1 & _).
    pose proof MR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ema4 & _).
    destruct (Z.eqb_spec (ds_match_available s4) 0) as [Hma0|Hma0]; cbn [negb].
    - destruct (bavail s1 s2 s4 HF MR Hma0 HPM HB) as [B E]. split; [exact B | rewrite E; lia].
    - apply (blit s1 s2 s4 HF Hl1 HR MR Hdc); [rewrite Ema4 in *; lia | exact HPM | exact HB].
  Qed.

  Lemma bstep : forall s, STI c0 s0 s -> BT s ->
    BT (fst (st_sbody s flush)) /\ Psi s <= Psi (fst (st_sbody s flush)).
  Proof.
    intros s HF HB. unfold st_sbody.
    destruct (bfill s HF HB) as [B1 E1].
    pose proof (sfill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & _ & _ & _ & _ & Ews1 & Hnone & _ & _ & Hss1 & _).
    set (s1 := fst (st_fill s flush)) in *.
    destruct (snd (st_fill s flush)) as [o|] eqn:Eo; [cbn [fst]; split; [exact B1 | rewrite E1; lia]|].
    pose proof (Hnone eq_refl) as Hl1.
    pose proof (shash_stage c0 s0 s1 HF1 Hl1) as HS. cbv zeta in HS. destruct HS as [HR Hlm].
    rewrite <- Ews1 in Hss1.
    pose proof (slm_stage c0 s0 s1 (fst (st_hash s1)) (snd (st_hash s1)) HF1 Hl1 Hss1 HR Hlm) as LM. cbv zeta in LM. destruct LM as [MR _].
    unfold st_srest.
    destruct (bdecide s1 (fst (st_hash s1)) (st_lm (prev_st (fst (st_hash s1))) (snd (st_hash s1))) HF1 Hl1 HR MR) as [B E].
    - apply st_lm_near. reflexivity.
    - exact B1.
    - split; [exact B | rewrite <- E1; exact E].
  Qed.

  Lemma bloop : forall fuel s, STI c0 s0 s -> lz_meas s < Z.of_nat fuel -> BT s ->
    BT (fst (deflate_slow_loop fuel s flush)) /\ Psi s <= Psi (fst (deflate_slow_loop fuel s flush)).
  Proof.
    induction fuel as [|f IH]; intros s HF Hm HB; [cbn [deflate_slow_loop fst]; split; [exact HB | lia]|].
    cbn [deflate_slow_loop]. rewrite st_sbody_eq.
    destruct (bstep s HF HB) as [B1 E1]. destruct (sstep c0 s0 flush HC0 HFB s HF) as [_ OUT].
    destruct (st_sbody s flush) as [s1 o]. cbn [fst snd] in B1, E1, OUT |- *.
    destruct o as [| |bs]; cbn [fst]; try (split; [exact B1 | exact E1]).
    destruct OUT as [HF1 Hm1]. destruct (IH s1 HF1 ltac:(lia) B1) as [B2 E2]. split; [exact B2 | lia].
  Qed.

  
  
  

  Lemma st_decide_nobreak : forall x, snd (st_decide x) <> LBreak.
  Proof.
    intros x. unfold st_decide. destruct (dist_cond x).
    - unfold st_bflush. destruct (snd (st_sdist x)); [| cbn; discriminate].
      rewrite flush_block_eq'. destruct (cs_avail_out (ds_strm (flush_block_only (fst (st_sdist x)) 0)) =? 0); cbn; discriminate.
    - destruct (negb _); [| cbn; discriminate].
      unfold st_slit. destruct (tr_tally_lit x _) as [x1 b]. cbn [snd]. destruct (_ =? 0); discriminate.
  Qed.

  Lemma sbody_nobreak : forall s, flush = Z_NO_FLUSH -> snd (st_sbody s flush) <> LBreak.
  Proof.
    intros s F0. unfold st_sbody, st_fill. rewrite F0. change (Z_NO_FLUSH =? Z_NO_FLUSH) with true. rewrite andb_true_r.
    destruct (ds_lookahead s <? MIN_LOOKAHEAD); cbn [fst snd]; [| unfold st_srest; apply st_decide_nobreak].
    destruct (Z.ltb_spec (ds_lookahead (fill_window s)) MIN_LOOKAHEAD) as [L|L]; cbn [fst snd]; [discriminate|].
    destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E|E]; cbn [fst snd]; [unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in L; lia|].
    unfold st_srest. apply st_decide_nobreak.
  Qed.

  Lemma loop_noflush_some : forall fuel s, flush = Z_NO_FLUSH -> STI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    snd (deflate_slow_loop fuel s flush) <> None.
  Proof.
    induction fuel as [|f IH]; intros s F0 HF Hm.
    - exfalso. pose proof (STI_facts c0 s0 s HF) as (_ & _ & V & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hl & _).
      pose proof (sv_ain _ _ V). unfold lz_meas in Hm. cbn in Hm. lia.
    - cbn [deflate_slow_loop]. rewrite st_sbody_eq.
      pose proof (sbody_nobreak s F0) as NBk. destruct (sstep c0 s0 flush HC0 HFB s HF) as [_ OUT].
      destruct (st_sbody s flush) as [s1 o]. cbn [fst snd] in NBk, OUT |- *.
      destruct o as [| |bs]; [| contradiction | cbn; discriminate].
      destruct OUT as [HF1 Hm1]. apply IH; [exact F0 | exact HF1 | lia].
  Qed.

  
  
  

  Lemma phi0_add : forall a L, 0 <= a -> 0 <= L -> phi0 a + L <= phi0 (a + L).
  Proof. ltac2:(KReplay.run1 (kr_t_BoundSlow ()) [] "p%1p%2p%3p'2g0000S10Q10g000iS11g00GlS12f1O2S13Q13g00Q8f3g00HfS14f3f2O2S15Q10Q10g00:KS16g00:kS17O1g00;WS18Q17O1g00OXS19Q10g00<7S1:Q10f2O2f1g00P6S1;Q10O1O4S1<g00<US1=Q10O1g00=3S1>g00=WS1?Q10O1g00>BS1@g00>aS1AQ1Ag00?AS1Bg00@ES1CQ1?Q10O1Q1@Q1AQ1AQ1Bg00@iS1DQ10g00ATS1EQ10Q12O2S1Fg00B7S1Gg00B^S1HQ10g002HS1Ig001cS1JO1O2S1KO4g00CAS1LO7S1Mg00CaS1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1FQ1GQ1HQ10Q1JO2S1OO4Q1LO7S1PQ1NQ1AO1g00?aS1QQ1?Q10O1Q1@Q1AQ1AQ1BQ1PQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1OQ1Gg00DjS1RQ10Q1OQ1KO3O4Q1LO7S1SO7O8O8g00EMQ1?Q10O1Q1BO2S1Tg00Eof0f2g002mg003GS1Ug003gS1VO2g004GS1WQ1Ug00Faf0f2O2Q1VO3dg00GMQ10Q12f1O3O4S1Xi204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124Q10Q10Q13Q13g000NS1YQ11Q12f2O2Q11f2Q14f2f3O2O2O2pB1000pB1000pB1123pB1124f0f3f4f1f2O4i257__arithpB2125O3Q11g00RaS1Zf3O1Q1ZQ15O1O2g00TEf4Q14f4f3O2S1[g00TjS1\g00VNS1]f4Q1\f2O3S1^Q11Q12Q1\O2S1_Q11Q12g00W?S1`f5Q1\O2O2pB1000S1aQ1]Q14f5f4O2S1bQ1\O2S1cQ11Q12Q1bO2Q1_Q11Q12Q1`Q14f7f6O2S1dQ1\O2S1eO2pB1000pB1000S1fg00W\S1gQ14f6f5O2S1hQ1\O2S1ig00X=Q1WQ10Q1\Q12O3S1jO1S1kQ1WQ10Q1dQ14g00XVS1lQ1\Q1eO2g00Y3S1mQ1dQ1\O2O2O3pB1000S1ng00YSS1oQ1dQ1\O2S1pg00HJS1qQ12Q1\O2S1rQ1YQ11Q12Q1mQ14f8f7O2S1sQ1\O2S1tO2Q1qQ1tQ1\O2O2pB1000S1ug00Z:S1vQ1sQ1\O2S1wQ1qQ1\Q12O2S1xQ1YQ1qQ1\Q1mQ14f9f8O2S1yQ1\O2S1zO2Q11Q1zQ12O2O2pB1000S1{g00ZaS1|Q1yQ1\O2S1}Q1jQ1WQ10Q1`Q14f:f9O2S1~Q1\O2Q12O3pB1000S20g00[GS21Q1~Q1\O2S22Q1jQ1WQ10Q1mQ14f;f:O2S23Q1\O2Q23O3pB1000S24Q1`Q23Q1\O2S25Q10Q1mQ14f<f;O2Q1\O2S26Q10Q1gf=Q1\O2S27Q1kQ1WQ10f>Q14Q1lQ1\Q1`f>Q1\O2O2Q1mf>Q1\O2O2O3pB1000S28Q1of>Q1\O2S29Q1rQ1YQ11Q12Q1mf?Q1\O2S2:O2Q1qQ2:Q1\O2O2pB1000S2;Q1vf?Q1\O2S2<Q1xQ1YQ1qQ1\Q1mf@Q1\O2S2=O2Q11Q2=Q12O2O2pB1000S2>Q1|f@Q1\O2S2?Q1jQ1WQ10Q1`fAQ1\O2Q12O3pB1000S2@Q21fAQ1\O2S2AQ1jQ1WQ10Q1mfBQ1\O2fBO3pB1000S2BQ1`fBQ1\O2S2CQ10Q1mfCQ1\O2S2DQ10Q16Q17O1Q18Q17O1Q1;Q10O1Q1=Q10O1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1Fg00DCS2EQ1EQ10g001ES2Fg00KhS2GQ2GQ2GQ2GQ2GQ2GQ2GQ2GQ2GQ2GQ2GQ2GQ2GQ1JO1O1S2HO1O1O1O1O1O1O1O1O1O1O1O1S2IO2O4Q1LO7Q1TQ1XpB2120pB2121pB2122Q1qQ12Q2IO2f0pB2125i262r0pB2126i272q0pB2127i282H9pB2128i292H8pB2129i2:2H7pB212:i2;2H6pB212;i2<2H5pB212<i2=1rpB212=i2>1qpB212>i2?2H4pB212?i2@2H3pB212@i2A2H2pB212Ai2B2H1pB212Bi2C2H0pB212Ci2D6__sat1pB212Di2E6__sat2pB212EQ1reQ1^Q1aQ1cQ1fQ1iQ1nQ1pQ1uQ1wQ1{Q1}Q20Q22Q24Q25Q10Q26Q10Q27Q28Q29Q2;Q2<Q2>Q2?Q2@Q2AQ2BQ2CQ10Q2DQ10Q10Q10Q16Q17O1Q18Q17O1Q1<Q1=Q10O1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1MQ1NQ1AO1Q1SO8Q1TQ1XpB2120pB2121pB2122pB0123pB0124Q10Q10Q13Q11f1Q14f1f2O2O2pB1000pB1123pB1124f0fDfEfBO3pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EO5Q11Q1`f4Q1\O2Q1`Q1[Q1\O2O2Q1]f5Q1\f3O3Q1_Q11Q12Q1`f6Q1\O2O2pB1000Q1]Q1hQ1\O2Q11Q12Q1hO2Q1_Q11Q12Q1`Q1sQ1\O2O2pB1000pB1000Q1gf7Q1\O2Q1kQ1WQ10f8Q14Q1lQ1\Q1`f8Q1\O2O2Q1mf8Q1\O2O2O3pB1000Q1of8Q1\O2Q1rQ1YQ11Q12Q1mf9Q1\O2S2JO2Q1qQ2JQ1\O2O2pB1000Q1vf9Q1\O2Q1xQ1YQ1qQ1\Q1mf:Q1\O2S2KO2Q11Q2KQ12O2O2pB1000Q1|f:Q1\O2Q1jQ1WQ10Q1`f;Q1\O2Q12O3pB1000Q21f;Q1\O2Q1jQ1WQ10Q1mf<Q1\O2f<O3pB1000Q1`f<Q1\O2Q10Q1mf=Q1\O2Q10Q1gQ14f>f=O2Q1\O2Q1kQ1WQ10Q14f?f>O2S2LQ14Q1lQ1\Q1`Q2LQ1\O2O2Q1mQ2LQ1\O2O2O3pB1000Q1oQ2LQ1\O2Q1rQ1YQ11Q12Q1mQ14f@f?O2S2MQ1\O2S2NO2Q1qQ2NQ1\O2O2pB1000Q1vQ2MQ1\O2Q1xQ1YQ1qQ1\Q1mQ14fAf@O2S2OQ1\O2S2PO2Q11Q2PQ12O2O2pB1000Q1|Q2OQ1\O2Q1jQ1WQ10Q1`Q14fBfAO2S2QQ1\O2Q12O3pB1000Q21Q2QQ1\O2Q1jQ1WQ10Q1mQ14fCfBO2S2RQ1\O2Q2RO3pB1000Q1`Q2RQ1\O2Q10Q1mQ14fDfCO2Q1\O2Q10Q10Q10Q10Q10Q10Q10Q10g00[mS2SQ17g00\MS2Tg00]9S2UQ10g00]bS2VQ10g006CS2WQ2WQ2WQ2WQ2WQ2Wg006bS2XO1O1S2YO1O1S2ZO1S2[O1S2\O2S2]g00^KS2^Q10g00_4Q10g00_UQ1JO1O2S2_Q2VQ10Q2WQ2\O1S2`O2S2aO3S2bO3g00`3S2cO2S2dQ2SQ17Q2TQ2UQ10Q2VQ10Q2[O2S2eQ2bO3Q2cO2S2fQ2SQ17Q2fQ2SQ17Q2TQ2UQ10Q2VQ10Q2WQ2WQ2WQ2WQ2`O1O1O1O1S2gO2S2hQ2bO3Q2cO2S2iQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2TQ2UQ10Q2hQ2^Q10Q2_Q2VQ10Q2WQ2WQ2gO1S2jO1S2kO2S2lO3S2mO3Q2cO2S2nQ2SQ17Q2TQ2UQ10Q2eQ2mO3Q2cO2S2oQ2SQ17Q2nQ2SQ17Q2oQ2SQ17Q2oQ2SQ17Q2TQ2UQ10Q2]Q2mO3Q2cO2S2pQ2SQ17Q2pQ2SQ17Q2oQ2SQ17Q2oQ2SQ17Q2TQ2UQ10Q2VQ10Q2jO2S2qQ2mO3Q2cO2S2rQ2SQ17Q2oQ2SQ17Q2rQ2SQ17Q2TQ2UQ10Q2qQ2bO3Q2cO2S2sQ2SQ17Q2fQ2SQ17Q2sQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2dQ2SQ17Q2dQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2TQ2UQ10Q2VQ10Q2WQ2WQ2WQ2WQ2kO1S2tO1S2uO1S2vO1S2wO2S2xQ2bO3Q2cO2S2yQ2SQ17Q2fQ2SQ17Q2yQ2SQ17Q2TQ2UQ10Q2xQ2mO3Q2cO2S2zQ2SQ17Q2oQ2SQ17Q2zQ2SQ17Q2oQ2SQ17Q2oQ2SQ17Q2pQ2SQ17Q2pQ2SQ17Q2oQ2SQ17Q2oQ2SQ17Q2nQ2SQ17Q2oQ2SQ17Q2nQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2dQ2SQ17Q2dQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2iQ2SQ17g00`_S2{Q2VQ10Q2XO2S2|Q2TQ2UQ10g00aKS2}Q10g00b4Q10Q2FQ2GQ1IQ1JO1O1O1S2~O2Q2|O3S30Q2UQ10Q2aQ2UQ10Q2VQ10Q2ZO2Q2VQ10Q2YO2O3O3S31O3Q2cO2O2S32Q2SQ17Q32Q2SQ17Q2{Q2|Q2TQ2UQ10Q30Q2UQ10Q2}Q10Q2qQ2aO3Q2UQ10Q2VQ10Q2vO2S33Q2UQ10Q2VQ10Q2tO2Q31O3O3S34O3O3Q2cO2O2S35Q2SQ17Q2{Q2|Q2TQ2UQ10Q30Q2UQ10Q2}Q10Q2]Q2aO3Q34O3O3Q2cO2O2S36Q2SQ17Q2{Q2|Q2TQ2UQ10Q2|Q2eO3Q2cO2O2S37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q36Q2SQ17Q2{Q2|Q2TQ2UQ10Q30Q2UQ10Q2}Q10Q2VQ10Q2WQ2wO1S38O2S39Q2aO3Q34O3O3Q2cO2O2Q2SQ17Q32Q2SQ17Q32Q2SQ17Q2yQ2SQ17Q2fQ2SQ17Q2yQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2dQ2SQ17Q2dQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2sQ2SQ17Q2fQ2SQ17Q2sQ2SQ17Q32Q2SQ17Q32Q2SQ17Q2{Q2|Q2TQ2UQ10Q30Q2UQ10Q2}Q10Q2lQ2aO3Q34O3O3Q2cO2O2S3:Q2SQ17Q36Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q36Q2SQ17Q35Q2SQ17Q32Q2SQ17Q32Q2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2dQ2SQ17Q2dQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q32Q2SQ17Q32Q2SQ17Q35Q2SQ17Q36Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q36Q2SQ17Q3:Q2SQ17Q32Q2SQ17Q32Q2SQ17Q2sQ2SQ17Q2fQ2SQ17Q2sQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2dQ2SQ17Q2dQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2TQ2UQ10Q39Q2bO3Q2cO2S3;Q2SQ17Q2fQ2SQ17Q3;Q2SQ17Q32Q2SQ17Q32Q2SQ17Q2{Q2|Q2TQ2UQ10Q30Q2UQ10Q2}Q10Q2VQ10Q2WQ38O1O2Q2aO3Q34O3O3Q2cO2O2Q2SQ17Q36Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q36Q2SQ17Q35Q2SQ17Q32Q2SQ17Q32Q2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2dQ2SQ17Q2dQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2nQ2SQ17Q2oQ2SQ17Q2nQ2SQ17Q2oQ2SQ17Q2oQ2SQ17Q2pQ2SQ17Q2pQ2SQ17Q2oQ2SQ17Q2oQ2SQ17Q2TQ2UQ10Q39Q2mO3Q2cO2S3<Q2SQ17Q2oQ2SQ17Q3<Q2SQ17Q3;Q2SQ17Q2fQ2SQ17Q3;Q2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2dQ2SQ17Q2dQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2sQ2SQ17Q2fQ2SQ17Q2sQ2SQ17Q2rQ2SQ17Q2oQ2SQ17Q2rQ2SQ17Q2oQ2SQ17Q2oQ2SQ17Q2pQ2SQ17Q2pQ2SQ17Q2oQ2SQ17Q2oQ2SQ17Q2nQ2SQ17Q2oQ2SQ17Q2nQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2iQ2SQ17Q2fQ2SQ17Q2fQ2SQ17Q2dQ2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q2TQ2UQ10Q33Q2UQ10Q2mQ2UQ10Q2^Q10g00b]Q10Q2GQ1JO1g00c>Q10Q2_Q1JQ2_O4O3Q2aO3Q2]O3S3=O3O3Q2cO2S3>Q2SQ17Q3>Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q3>Q2SQ17Q37Q2SQ17Q37Q2SQ17Q2TQ2UQ10Q2VQ10Q2uO2Q2UQ10Q2^Q10Q2_Q2qO3Q3=O3O3Q2cO2Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q3>Q2SQ17Q3>Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q3>Q2SQ17Q3>Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q3>Q2SQ17Q3>Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q3>Q2SQ17Q3>Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q3>Q2SQ17Q3>Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q3>Q2SQ17Q3>Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q3>Q2SQ17Q3>Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q32Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q2SQ17Q37Q2SQ17Q32Q16Q17O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q18Q17O1Q19Q10Q19Q10Q19Q10Q1:Q10f6O2f4Q1;Q10O1O4f2Q1;Q10O1O4f1Q19Q10Q19Q10Q1:Q10f7O2f7Q1;Q10O1O4f3Q1:Q10f5O2O4O4Q1=Q10O1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1HQ10Q2HO2S3?g00c_S3@Q1FO4Q1LO7S3AQ1NQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1HQ10Q2GQ1IQ1IQ1JO1O1S3BO1O2S3CQ3@Q1RQ10Q1OQ1HQ10Q2GQ1JO1O2S3DO3S3EO4Q1LO7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ3AQ1NQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1HQ10Q3BO2S3FQ3@Q1FO4Q1LO7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q3?Q2EQ1FO4Q1LO7S3GQ1NQ1AO1Q1QQ1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q3?Q2EQ3CO4Q1LO7Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q3CQ1GQ1FO4Q1LO7O7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1FQ2EQ3?O4Q1LO7S3HQ1NQ1AO1Q1QQ1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1FQ1GQ3CO4Q1LO7Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q3CQ2EQ3?O4Q1LO7O7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1Bg00dFQ1?Q10O1Q1@Q1AQ1AQ1BQ3AO6S3IQ1NQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q3EQ3@Q1RQ10g00djS3JQ10Q3?Q3FO3Q3CO3O4Q1LO7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ3AQ1NQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1HQ10Q1IQ3BO1O2S3KQ3@Q1OO4Q1LO7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ3AQ1NQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1KQ3@Q1FO4Q1LO7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ3GQ1NQ1AO1Q1QQ1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q3?Q2EQ3KO4Q1LO7Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q3KQ1GQ1FO4Q1LO7O7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ3HQ1NQ1AO1Q1QQ1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1FQ1GQ3KO4Q1LO7Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q3KQ2EQ3?O4Q1LO7O7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ3IQ1NQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1OQ3@Q1RQ10Q3JQ10Q3?Q1KO3Q3KO3O4Q1LO7O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1FQ1GQ3EO4Q1LO7Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1FQ1GQ3?O4Q1LO7S3LQ1NQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1FQ1GQ3FO4Q1LO7O8O8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ3LQ1NQ1AO1Q1MO8Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1KQ1GQ3FO4Q1LO7Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1RQ10Q1OQ3JQ10Q1EQ10Q2~O2S3MQ1KO3O3S3NQ1GQ1RQ10Q3EQ3JQ10Q3MQ3FO3O3S3OO4Q1LO7Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1FQ1GQ3DO4Q1LO7Q1NQ1AO1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1PQ1NQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1RQ10Q3NQ3DO3Q1GQ3OO4Q1LO7O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q1TQ1XpB2120pB2121pB2122pB0123pB0124i2F4__x3pB012Fi2G4__x4pB012Gi2H4__x5pB012Hi2I4__x6pB012Ii2J4__x7pB012JQ10Q10Q10Q10Q10Q10Q10Q1WQ10f4Q12O3Q1WQ10f7Q14f1f3O2O3pB1000Q1WQ10f5Q12O3S3PQ3PpB1000Q1qf6Q12O2Q1YQ1qf7f9O2Q11f9Q12O2O2pB1000Q1qQ12f7O2Q1YQ11Q12f:O2Q1qf:f8O2O2pB1000Q1WQ10f8Q12O3S3Qg00eMS3RpB1000Q1WQ10Q14f5f7O2Q14Q1lf9f8O2f;O2O3pB1000Q1WQ10f9Q12O3Q1WQ10f;f6O3pB1000Q1WQ10f:Q12O3Q3QpB1000Q1qf;Q12O2Q1YQ1qf<f=O2Q11f=Q12O2O2pB1000Q1qQ12f<O2Q1YQ11Q12f>O2Q1qf>f=O2O2pB1000Q1WQ10f=Q12O3Q3RpB1000Q1WQ10f:Q14Q1lf>f;O2f?O2O3pB1000Q11Q12Q14f:f<O2O2Q11Q12f?O2S3SQ3SpB1000pB1000Q3SQ11Q12f=O2pB1000Q11f=f?O2Q11Q14f=Q1lQ2~f>O2O2Q14Q14f=f?O2Q1lQ2~f@O2O2O2Q11Q12f@O2Q3SQ11Q14Q14f@Q1lQ2~fAO2O2fBO2Q14Q14f@fBO2Q1lQ2~fCO2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1123pB1124pB112FpB112GpB112HpB112IpB112Jf0f1f8Q1\f2fEf9fFf3f4f5f6f7f:f;f<f=f>f?f@fAfBfCfDOGpB2125pB2126pB2127i2K3H10pB212KpB2128pB2129pB212:pB212;pB212=pB212>pB212<pB212?pB212@pB212ApB212BpB212DpB212EpB212CQ11Q14Q1Zf4O1f3O2Q1ZQ1[O1O2ei2L1HpB212Li2M2HLpB012Mi2N2HapB012Ni2O1LpB012Oi2P1apB012Po").
Qed.

  Lemma btail_flush : forall u, TAILOK c0 s0 u ->
    cov u = ds_strstart u - ds_block_start u -> (forall j, 0 <= j < nsym u -> near3 u j) -> nbP u -> 0 <= Apos u ->
    let x' := flush_block_only (tail_st u) 1 in Psi u <= Psi x' + 5 /\ 0 <= Apos x'.
  Proof.
    intros u (D & V & XX & B & HK & Ho & Hst & Hm & Hp & Hl0 & Hma0 & Hsn & Hstr & FE & XD & TI) CV NR NB HA x'.
    pose proof (dwf_sizes u D) as (Sw & _).
    assert (Hv : 0 <= (if ds_strstart u <? MIN_MATCH - 1 then ds_strstart u else MIN_MATCH - 1) <= ds_strstart u
                 /\ (if ds_strstart u <? MIN_MATCH - 1 then ds_strstart u else MIN_MATCH - 1) <= ds_w_size u).
    { destruct (Z.ltb_spec (ds_strstart u) (MIN_MATCH - 1)); unfold MIN_MATCH in *; lia. }
    destruct (tail_insert_facts u _ (proj1 Hv) (proj2 Hv) D XX B FE XD) as (Dst & XXst & _ & FEst & _).
    change (set_insert u (if ds_strstart u <? MIN_MATCH - 1 then ds_strstart u else MIN_MATCH - 1)) with (tail_st u) in Dst, XXst, FEst.
    set (u2 := tail_st u) in *.
    assert (Efs : forall A (g : deflate_state -> A), (forall x v, g (set_insert x v) = g x) -> g u2 = g u) by (intros A g Hg; subst u2; unfold tail_st; apply Hg).
    assert (Estrm : ds_strm u2 = ds_strm u) by (apply Efs; reflexivity).
    assert (P2 : FLP u2).
    { split; [exact Dst|]. split; [exact (SV_strm c0 u u2 Estrm V)|]. split; [exact XXst|]. split; [exact (FEst 0 ltac:(lia))|].
      split; [rewrite (Efs _ ds_status) by reflexivity; exact Hst|]. split; [rewrite (Efs _ dmode) by reflexivity; rewrite Hm; lia|].
      split; [rewrite (Efs _ KV) by reflexivity; exact HK|].
      split; [rewrite (Efs _ cov), (Efs _ ds_strstart), (Efs _ ds_block_start) by reflexivity; exact CV|].
      split; [intros j Hj; rewrite (Efs _ nsym) in Hj by reflexivity; exact (near_same u u2 eq_refl eq_refl eq_refl NR j Hj)|].
      split; [rewrite (Efs _ nbP) by reflexivity; exact NB | rewrite (Efs _ Apos) by reflexivity; exact HA]. }
    destruct (bflush_gen u2 1 P2 (FEst 1 ltac:(lia)) ltac:(lia)) as (HM & EA & _). fold x' in HM, EA.
    assert (EP : Psi u2 = Psi u) by (apply Efs; reflexivity).
    assert (EA2 : Apos u2 = Apos u) by (apply Efs; reflexivity).
    pose proof (fe_diff _ _ (FEst 1 ltac:(lia))) as Fd.
    pose proof (phi0_add (Apos u2) (ds_strstart u2 - ds_block_start u2) ltac:(lia) ltac:(lia)) as PA.
    split; [rewrite <- EP; unfold Psi; rewrite EA; lia | rewrite EA; lia].
  Qed.

  
  Lemma btail_lit_aux : forall s1 s5, COV s1 -> 0 <= Apos s1 -> ds_match_available s1 = 1 -> 0 <= nsym s1 ->
    tally_keep s1 s5 -> nsym s5 = nsym s1 + 1 -> sym_dist s5 (3 * nsym s1) = 0 ->
    (forall j, 0 <= j < nsym s1 -> sym_dist s5 (3 * j) = sym_dist s1 (3 * j) /\ sym_lc s5 (3 * j) = sym_lc s1 (3 * j)) ->
    let u := set_match_available s5 0 in
    cov u = ds_strstart u - ds_block_start u /\ (forall j, 0 <= j < nsym u -> near3 u j) /\ nbP u
    /\ 0 <= Apos u /\ Psi u = Psi s1.
  Proof.
    intros s1 s5 HC HA M1 N0 TK N5 Dn OLD u.
    destruct TK as (Kstrm & _ & _ & _ & Klook & Kstr & Kbs & _ & _ & _ & _ & _ & Kpd & _ & Kbv & _ & _ & _ & _ & Kws & _).
    assert (Vp : ds_pending_buf u = ds_pending_buf s5) by reflexivity.
    assert (Vl : ds_lit_bufsize u = ds_lit_bufsize s5) by reflexivity.
    assert (Vn : ds_sym_next u = ds_sym_next s5) by reflexivity.
    assert (Ustr : ds_strstart u = ds_strstart s5) by reflexivity.
    assert (Ubs : ds_block_start u = ds_block_start s5) by reflexivity.
    assert (Uws : ds_w_size u = ds_w_size s5) by reflexivity.
    assert (Ustrm : ds_strm u = ds_strm s5) by reflexivity.
    assert (Ulook : ds_lookahead u = ds_lookahead s5) by reflexivity.
    assert (Upd : ds_pending u = ds_pending s5) by reflexivity.
    assert (Ubv : ds_bi_valid u = ds_bi_valid s5) by reflexivity.
    clearbody u.
    pose proof (cv_cov _ HC) as CC. rewrite M1 in CC.
    assert (C5 : cov s5 = ds_strstart s1 - ds_block_start s1).
    { rewrite (cov_snoc s1 s5 N0 N5 OLD), (symlen_lit s5 _ Dn), CC. lia. }
    assert (EA : Apos u = Apos s1) by (unfold Apos; rewrite Ustrm, Ulook, Ustr, Ubs, Kstrm, Klook, Kstr, Kbs; reflexivity).
    split; [rewrite (cov_same s5 u Vp Vl Vn), C5, Ustr, Ubs, Kstr, Kbs; reflexivity|].
    split. { apply (near_same s5 u Vp Vl Vn). apply (near_snoc s1 s5 N0 N5 OLD); [exact (cv_near _ HC) | exact (near3_lit s5 _ Dn)]. }
    split; [unfold nbP; rewrite Ubs, Uws, Ustr, Kbs, Kws, Kstr; exact (cv_nb _ HC)|].
    split; [rewrite EA; exact HA|].
    unfold Psi. rewrite EA. f_equal. unfold Mc, olen, Mloc. rewrite Ustrm, Upd, Ubv, Kstrm, Kpd, Kbv. reflexivity.
  Qed.

  Lemma btail_state : forall s1, STI c0 s0 s1 -> ds_lookahead s1 = 0 -> BT s1 ->
    let u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1 in
    TAILOK c0 s0 u /\ cov u = ds_strstart u - ds_block_start u /\ (forall j, 0 <= j < nsym u -> near3 u j) /\ nbP u
    /\ 0 <= Apos u /\ Psi u = Psi s1.
  Proof.
    intros s1 HF Hl0 [HC HA] u.
    pose proof (STI_facts c0 s0 s1 HF) as (D & X & V & Sw & Sh & Sl & Hma & Hml & Hpl & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext & Hma11 & H31).
    subst u. destruct (Z.eqb_spec (ds_match_available s1) 0) as [M0|M0]; cbn [negb].
    - split; [exact (TAILOK_STI c0 s0 HC0 s1 HF Hl0 M0)|]. pose proof (cv_cov _ HC) as CC. rewrite M0 in CC.
      split; [lia|]. split; [exact (cv_near _ HC)|]. split; [exact (cv_nb _ HC)|]. split; [exact HA | reflexivity].
    - assert (M1 : ds_match_available s1 = 1) by lia.
      assert (EB : break1_st s1 = set_match_available (fst (tr_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1 - 1)))) 0)
        by (unfold break1_st; rewrite (proj1 (slit_tally_eq s1)); reflexivity).
      rewrite EB.
      split; [exact (TAILOK_lit c0 s0 HC0 s1 HF Hl0 M1)|].
      pose proof (DX_BQ s1 X) as BQ1. pose proof (df_tl _ D) as TL. unfold tree_lens in TL.
      destruct (BQ_tally_lit s1 BQ1 ltac:(rewrite Hsn, (df_bl _ D); lia) ltac:(lia) ltac:(lia) ltac:(unfold L_CODES; lia)
                  (arr_get (ds_window s1) (ds_strstart s1 - 1))) as (_ & N5 & Dn & _ & OLD).
      pose proof (tally_lit_facts s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as (TK & _).
      exact (btail_lit_aux s1 _ HC HA M1 (proj1 (proj2 BQ1)) TK N5 Dn OLD).
  Qed.
  
  
  

  Lemma keeps_CF : keeps CF true true.
  Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

  Lemma CF_TS : forall a b, TS b = TS a -> CF b = CF a.
  Proof.
    intros a b E. pose proof (TS_fields _ _ E) as ((_ & _ & _ & _ & El & Es) & _ & (_ & Ew & Est & _) & _ & (Estrm & _) & _).
    unfold CF, fwT. rewrite El, Es, Ew, Est, Estrm. reflexivity.
  Qed.

  Lemma CF_tally_keep : forall a b, tally_keep a b -> CF b = CF a.
  Proof.
    intros a b K. unfold tally_keep in K.
    destruct K as (Estrm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & El & Es & _ & _ & _ & _ & Est & Ew & _).
    unfold CF, fwT. rewrite El, Es, Ew, Est, Estrm. reflexivity.
  Qed.

  
  Lemma CF_set_match_available : forall u v, CF (set_match_available u v) = CF u. Proof. reflexivity. Qed.
  Lemma CF_set_match_length : forall u v, CF (set_match_length u v) = CF u. Proof. reflexivity. Qed.
  Lemma CF_set_strstart : forall u v, CF (set_strstart u v) = CF u. Proof. reflexivity. Qed.
  Lemma CF_set_lookahead : forall u v, CF (set_lookahead u v) = CF u. Proof. reflexivity. Qed.
  Lemma CF_set_prev_length : forall u v, CF (set_prev_length u v) = CF u. Proof. reflexivity. Qed.
  Lemma CF_set_block_start : forall u v, CF (set_block_start u v) = CF u. Proof. reflexivity. Qed.
  Lemma CF_set_insert : forall u v, CF (set_insert u v) = CF u. Proof. reflexivity. Qed.

  Lemma CF_tr_flush_bits : forall u, CF (tr_flush_bits u) = CF u.
  Proof. intros u. destruct (tr_flush_bits_cases u) as [E|[E|E]]; rewrite E; reflexivity. Qed.
  Lemma CF_fp_tail : forall u len, CF (fp_tail u len) = CF u.
  Proof. intros u len. unfold fp_tail. destruct (_ =? 0); reflexivity. Qed.
  Lemma CF_flush_pending : forall u, CF (flush_pending u) = CF u.
  Proof. intros u. rewrite flush_pending_eq. cbv zeta. destruct (_ =? 0); rewrite ?CF_fp_tail; apply CF_tr_flush_bits. Qed.
  Lemma CF_tfb : forall u buf len last, CF (tr_flush_block u buf len last) = CF u.
  Proof. intros. rewrite (k_tr_flush_block CF keeps_CF). unfold tfb_X0. destruct (_ && _); [destruct u|]; reflexivity. Qed.

  Lemma CF_flush_block_only : forall x last, CF (flush_block_only x last) = CF x.
  Proof. intros x last. rewrite flush_block_only_eq'. rewrite CF_flush_pending, CF_set_block_start, CF_tfb. reflexivity. Qed.

  Lemma CF_bflush : forall x b, CF (fst (st_bflush x b)) = CF x.
  Proof. intros x b. rewrite fst_st_bflush. destruct b; [apply CF_flush_block_only | reflexivity]. Qed.

  Lemma CF_slow_insert : forall n s mi, CF (deflate_slow_insert n s mi) = CF s.
  Proof.
    induction n as [|n IH]; intros s mi; [reflexivity|].
    cbn [deflate_slow_insert]. unfold insert_string.
    destruct (ds_strstart (set_strstart s (ds_strstart s + 1)) <=? mi); dsred;
      (destruct (negb _); [rewrite IH|]; unfold CF, fwT; dsred; reflexivity).
  Qed.

  Lemma CF_sdist : forall x, CF (fst (st_sdist x)) = CF x.
  Proof.
    intros x. unfold st_sdist.
    pose proof (tally_dist_facts x (wrap32 (ds_strstart x - 1 - ds_prev_match x)) (ds_prev_length x - 3)) as (TK & _). cbv zeta in TK.
    pose proof (CF_tally_keep _ _ TK) as E.
    destruct (tr_tally_dist x _ _) as [t b]. cbn [fst] in E |- *. rewrite <- E.
    rewrite CF_set_strstart, CF_set_match_length, CF_set_match_available, CF_slow_insert, CF_set_prev_length, CF_set_lookahead. reflexivity.
  Qed.

  Lemma CF_slit : forall x, CF (fst (st_slit x)) = CF x.
  Proof.
    intros x. unfold st_slit.
    pose proof (tally_lit_facts x (arr_get (ds_window x) (ds_strstart x - 1))) as (TK & _). cbv zeta in TK.
    pose proof (CF_tally_keep _ _ TK) as E.
    destruct (tr_tally_lit x _) as [t b]. cbn [fst] in E |- *. rewrite <- E.
    rewrite CF_set_lookahead, CF_set_strstart. destruct b; [apply CF_flush_block_only | reflexivity].
  Qed.

  Lemma CF_decide : forall x, CF (fst (st_decide x)) = CF x.
  Proof.
    intros x. unfold st_decide. destruct (dist_cond x); [rewrite CF_bflush; apply CF_sdist|].
    destruct (negb _); [apply CF_slit|]. unfold st_avail. cbn [fst].
    rewrite CF_set_lookahead, CF_set_strstart, CF_set_match_available. reflexivity.
  Qed.

  Lemma CF_fill : forall s, CF (fst (st_fill s flush)) = CF s.
  Proof.
    intros s. unfold st_fill. destruct (ds_lookahead s <? MIN_LOOKAHEAD); [| reflexivity].
    destruct (_ && _); [apply CF_fill_window|]. destruct (_ =? 0); apply CF_fill_window.
  Qed.

  Lemma cfstep : forall s, STI c0 s0 s -> CF (fst (st_sbody s flush)) = CF s.
  Proof.
    intros s HF. unfold st_sbody.
    pose proof (CF_fill s) as E1.
    pose proof (sfill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & _ & _ & _ & _ & Ews1 & Hnone & _ & _ & Hss1 & _).
    set (s1 := fst (st_fill s flush)) in *.
    destruct (snd (st_fill s flush)) as [o|] eqn:Eo; [cbn [fst]; exact E1|].
    pose proof (Hnone eq_refl) as Hl1.
    pose proof (shash_stage c0 s0 s1 HF1 Hl1) as HS. cbv zeta in HS. destruct HS as [HR Hlm].
    rewrite <- Ews1 in Hss1.
    pose proof (slm_stage c0 s0 s1 (fst (st_hash s1)) (snd (st_hash s1)) HF1 Hl1 Hss1 HR Hlm) as LM. cbv zeta in LM. destruct LM as [MR _].
    unfold st_srest. rewrite CF_decide. rewrite <- E1. apply CF_TS. exact (proj1 MR).
  Qed.

  Lemma cfloop : forall fuel s, STI c0 s0 s -> lz_meas s < Z.of_nat fuel -> CF (fst (deflate_slow_loop fuel s flush)) = CF s.
  Proof.
    induction fuel as [|f IH]; intros s HF Hm; [reflexivity|].
    cbn [deflate_slow_loop]. rewrite st_sbody_eq.
    pose proof (cfstep s HF) as E1. destruct (sstep c0 s0 flush HC0 HFB s HF) as [_ OUT].
    destruct (st_sbody s flush) as [s1 o]. cbn [fst snd] in E1, OUT |- *.
    destruct o as [| |bs]; cbn [fst]; try exact E1.
    destruct OUT as [HF1 Hm1]. rewrite (IH s1 HF1 ltac:(lia)). exact E1.
  Qed.

  Lemma CF_break1 : forall x, CF (break1_st x) = CF x.
  Proof.
    intros x. unfold break1_st. rewrite CF_set_match_available. rewrite <- (proj1 (slit_tally_eq x)).
    pose proof (tally_lit_facts x (arr_get (ds_window x) (ds_strstart x - 1))) as (TK & _). cbv zeta in TK.
    exact (CF_tally_keep _ _ TK).
  Qed.

  Lemma CF_tail_st : forall u, CF (tail_st u) = CF u.
  Proof. intros u. unfold tail_st. apply CF_set_insert. Qed.

  
  
  

  Lemma sbody_break_ain : forall s, STI c0 s0 s -> snd (st_sbody s flush) = LBreak ->
    cs_avail_in (ds_strm (fst (st_sbody s flush))) = 0.
  Proof.
    intros s HF. unfold st_sbody, st_fill.
    pose proof HF as (HDC & _ & _ & Hm & Hst & _).
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hlt|Hge]; cbn [fst snd].
    2:{ unfold st_srest. intros E. exfalso. exact (st_decide_nobreak _ E). }
    pose proof (DC_fill_window c0 s HC0w HDC ltac:(rewrite Hm; lia) Hst Hlt) as FW. cbv zeta in FW.
    destruct FW as (_ & _ & _ & _ & _ & _ & HX & _).
    destruct (Z.ltb_spec (ds_lookahead (fill_window s)) MIN_LOOKAHEAD) as [L1|L1]; cbn [andb].
    - destruct (flush =? Z_NO_FLUSH); cbn [fst snd]; [intros E; discriminate E|].
      destruct (ds_lookahead (fill_window s) =? 0); cbn [fst snd]; [intros _; exact (proj1 (HX L1))|].
      unfold st_srest. intros E. exfalso. exact (st_decide_nobreak _ E).
    - destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; cbn [fst snd]; [intros _|].
      + exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in L1. lia.
      + unfold st_srest. intros E. exfalso. exact (st_decide_nobreak _ E).
  Qed.
  Lemma loop_none_ain : forall fuel s, STI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    snd (deflate_slow_loop fuel s flush) = None -> cs_avail_in (ds_strm (fst (deflate_slow_loop fuel s flush))) = 0.
  Proof.
    induction fuel as [|f IH]; intros s HF Hm.
    - exfalso. pose proof (STI_facts c0 s0 s HF) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hm. cbn [Z.of_nat] in Hm. lia.
    - cbn [deflate_slow_loop]. rewrite st_sbody_eq.
      pose proof (sbody_break_ain s HF) as BA. destruct (sstep c0 s0 flush HC0 HFB s HF) as [_ OUT].
      destruct (st_sbody s flush) as [s1 o]. cbn [fst snd] in BA, OUT |- *.
      destruct o as [| |bs]; cbn [fst snd].
      + destruct OUT as [HF1 Hm1]. apply IH; [exact HF1 | lia].
      + intros _. exact (BA eq_refl).
      + intros E; discriminate E.
  Qed.

  
  Definition AIN (s : deflate_state) : Z := cs_avail_in (ds_strm s).
  Lemma AIN_def : forall s, AIN s = cs_avail_in (ds_strm s). Proof. reflexivity. Qed.
  Lemma keeps_AIN : keeps AIN true true.
  Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
  Lemma AIN_tr_flush_bits : forall u, AIN (tr_flush_bits u) = AIN u.
  Proof. intros u. destruct (tr_flush_bits_cases u) as [E|[E|E]]; rewrite E; reflexivity. Qed.
  Lemma AIN_fp_tail : forall u len, AIN (fp_tail u len) = AIN u.
  Proof. intros u len. unfold fp_tail. destruct (_ =? 0); reflexivity. Qed.
  Lemma AIN_flush_pending : forall u, AIN (flush_pending u) = AIN u.
  Proof. intros u. rewrite flush_pending_eq. cbv zeta. destruct (_ =? 0); rewrite ?AIN_fp_tail; apply AIN_tr_flush_bits. Qed.
  Lemma AIN_tfb : forall u buf len last, AIN (tr_flush_block u buf len last) = AIN u.
  Proof. intros. rewrite (k_tr_flush_block AIN keeps_AIN). unfold tfb_X0. destruct (_ && _); [destruct u|]; reflexivity. Qed.
  Lemma AIN_set_block_start : forall u v, AIN (set_block_start u v) = AIN u. Proof. reflexivity. Qed.
  Lemma AIN_flush_block_only : forall x last, AIN (flush_block_only x last) = AIN x.
  Proof. intros x last. rewrite flush_block_only_eq'. rewrite AIN_flush_pending, AIN_set_block_start, AIN_tfb. reflexivity. Qed.
  Lemma AIN_set_match_available : forall u v, AIN (set_match_available u v) = AIN u. Proof. reflexivity. Qed.
  Lemma AIN_set_insert : forall u v, AIN (set_insert u v) = AIN u. Proof. reflexivity. Qed.
  Lemma AIN_break1 : forall x, AIN (break1_st x) = AIN x.
  Proof.
    intros x. unfold break1_st. rewrite AIN_set_match_available. rewrite <- (proj1 (slit_tally_eq x)).
    pose proof (tally_lit_facts x (arr_get (ds_window x) (ds_strstart x - 1))) as (TK & _). cbv zeta in TK.
    unfold AIN. rewrite (proj1 TK). reflexivity.
  Qed.
  Lemma AIN_tail_st : forall u, AIN (tail_st u) = AIN u.
  Proof. intros u. unfold tail_st. apply AIN_set_insert. Qed.
  
  
  

  Definition GI (s : deflate_state) := (ds_gzhead s, ds_insert s).
  Lemma GI_fields : forall a b, GI b = GI a -> GZ b = GZ a /\ INS b = INS a.
  Proof. intros a b E. unfold GI in E. injection E as E1 E2. split; assumption. Qed.

  Lemma GI_TS : forall a b, TS b = TS a -> GI b = GI a.
  Proof.
    intros a b E. pose proof (TS_fields _ _ E) as (_ & (Ei & _) & _ & _ & _ & (_ & _ & _ & Eg & _)).
    unfold GI. rewrite Ei, Eg. reflexivity.
  Qed.
  Lemma GI_PF : forall a b, PF b = PF a -> GI b = GI a.
  Proof.
    intros a b E. pose proof (PF_fields _ _ E) as (_ & (_ & Ei & _) & _ & (_ & _ & _ & Eg & _)).
    unfold GI. rewrite Ei, Eg. reflexivity.
  Qed.
  Lemma GI_flush_block_only : forall x last, GI (flush_block_only x last) = GI x.
  Proof. intros x last. apply GI_PF. rewrite flush_block_only_eq'. rewrite PF_flush_pending, PF_set_block_start, PF_tfb. reflexivity. Qed.
  Lemma GI_bflush : forall x b, GI (fst (st_bflush x b)) = GI x.
  Proof. intros x b. rewrite fst_st_bflush. destruct b; [apply GI_flush_block_only | reflexivity]. Qed.

  Lemma GI_tally_lit : forall x c, GI (fst (tr_tally_lit x c)) = GI x.
  Proof. intros x c. unfold tr_tally_lit, sym_buf_set, set_Freq, Freq, tree_fc, set_tree_fc. dsred. reflexivity. Qed.
  Lemma GI_tally_dist : forall x d l, GI (fst (tr_tally_dist x d l)) = GI x.
  Proof. intros x d l. unfold tr_tally_dist, sym_buf_set, set_Freq, Freq, tree_fc, set_tree_fc. dsred. reflexivity. Qed.

  Lemma GI_set_match_available : forall u v, GI (set_match_available u v) = GI u. Proof. reflexivity. Qed.
  Lemma GI_set_match_length : forall u v, GI (set_match_length u v) = GI u. Proof. reflexivity. Qed.
  Lemma GI_set_strstart : forall u v, GI (set_strstart u v) = GI u. Proof. reflexivity. Qed.
  Lemma GI_set_lookahead : forall u v, GI (set_lookahead u v) = GI u. Proof. reflexivity. Qed.
  Lemma GI_set_prev_length : forall u v, GI (set_prev_length u v) = GI u. Proof. reflexivity. Qed.

  Lemma GI_slow_insert : forall n s mi, GI (deflate_slow_insert n s mi) = GI s.
  Proof.
    induction n as [|n IH]; intros s mi; [reflexivity|].
    cbn [deflate_slow_insert]. unfold insert_string.
    destruct (ds_strstart (set_strstart s (ds_strstart s + 1)) <=? mi); dsred;
      (destruct (negb _); [rewrite IH|]; unfold GI; dsred; reflexivity).
  Qed.

  Lemma GI_sdist : forall x, GI (fst (st_sdist x)) = GI x.
  Proof.
    intros x. unfold st_sdist.
    pose proof (GI_tally_dist x (wrap32 (ds_strstart x - 1 - ds_prev_match x)) (ds_prev_length x - 3)) as E.
    destruct (tr_tally_dist x _ _) as [t b]. cbn [fst] in E |- *. rewrite <- E.
    rewrite GI_set_strstart, GI_set_match_length, GI_set_match_available, GI_slow_insert, GI_set_prev_length, GI_set_lookahead. reflexivity.
  Qed.
  Lemma GI_slit : forall x, GI (fst (st_slit x)) = GI x.
  Proof.
    intros x. unfold st_slit.
    pose proof (GI_tally_lit x (arr_get (ds_window x) (ds_strstart x - 1))) as E.
    destruct (tr_tally_lit x _) as [t b]. cbn [fst] in E |- *. rewrite <- E.
    rewrite GI_set_lookahead, GI_set_strstart. destruct b; [apply GI_flush_block_only | reflexivity].
  Qed.
  Lemma GI_decide : forall x, GI (fst (st_decide x)) = GI x.
  Proof.
    intros x. unfold st_decide. destruct (dist_cond x); [rewrite GI_bflush; apply GI_sdist|].
    destruct (negb _); [apply GI_slit|]. unfold st_avail. cbn [fst].
    rewrite GI_set_lookahead, GI_set_strstart, GI_set_match_available. reflexivity.
  Qed.

  Lemma GZINS_fill : forall s, STI c0 s0 s -> GZ (fst (st_fill s flush)) = GZ s /\ (INS s = 0 -> INS (fst (st_fill s flush)) = 0).
  Proof.
    intros s HF. pose proof HF as (_ & HK & _). pose proof (KV_fields _ _ HK) as (Ews & _).
    assert (Hw : MIN_LOOKAHEAD <= ds_w_size s) by (rewrite Ews, HWS; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
    destruct (GZINS_fill_window s) as [G I].
    unfold st_fill. destruct (ds_lookahead s <? MIN_LOOKAHEAD); [| cbn [fst]; split; [reflexivity | intros H; exact H]].
    destruct (_ && _); [cbn [fst]; split; [exact G | intros H; exact (I H Hw)]|].
    destruct (_ =? 0); cbn [fst]; (split; [exact G | intros H; exact (I H Hw)]).
  Qed.

  Lemma gistep : forall s, STI c0 s0 s -> GZ (fst (st_sbody s flush)) = GZ s /\ (INS s = 0 -> INS (fst (st_sbody s flush)) = 0).
  Proof.
    intros s HF. unfold st_sbody.
    destruct (GZINS_fill s HF) as [G1 I1].
    pose proof (sfill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & _ & _ & _ & _ & Ews1 & Hnone & _ & _ & Hss1 & _).
    set (s1 := fst (st_fill s flush)) in *.
    destruct (snd (st_fill s flush)) as [o|] eqn:Eo; [cbn [fst]; split; assumption|].
    pose proof (Hnone eq_refl) as Hl1.
    pose proof (shash_stage c0 s0 s1 HF1 Hl1) as HS. cbv zeta in HS. destruct HS as [HR Hlm].
    rewrite <- Ews1 in Hss1.
    pose proof (slm_stage c0 s0 s1 (fst (st_hash s1)) (snd (st_hash s1)) HF1 Hl1 Hss1 HR Hlm) as LM. cbv zeta in LM. destruct LM as [MR _].
    unfold st_srest.
    destruct (GI_fields _ _ (GI_decide (st_lm (prev_st (fst (st_hash s1))) (snd (st_hash s1))))) as [G2 I2].
    destruct (GI_fields _ _ (GI_TS _ _ (proj1 MR))) as [G3 I3].
    split; [rewrite G2, G3; exact G1 | intros H; rewrite I2, I3; exact (I1 H)].
  Qed.

  Lemma giloop : forall fuel s, STI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    GZ (fst (deflate_slow_loop fuel s flush)) = GZ s /\ (INS s = 0 -> INS (fst (deflate_slow_loop fuel s flush)) = 0).
  Proof.
    induction fuel as [|f IH]; intros s HF Hm; [cbn [deflate_slow_loop fst]; split; [reflexivity | intros H; exact H]|].
    cbn [deflate_slow_loop]. rewrite st_sbody_eq.
    destruct (gistep s HF) as [G1 I1]. destruct (sstep c0 s0 flush HC0 HFB s HF) as [_ OUT].
    destruct (st_sbody s flush) as [s1 o]. cbn [fst snd] in G1, I1, OUT |- *.
    destruct o as [| |bs]; cbn [fst]; try (split; assumption).
    destruct OUT as [HF1 Hm1]. destruct (IH s1 HF1 ltac:(lia)) as [G2 I2].
    split; [rewrite G2; exact G1 | intros H; exact (I2 (I1 H))].
  Qed.

  Lemma GZ_set_match_available : forall u v, GZ (set_match_available u v) = GZ u. Proof. reflexivity. Qed.
  Lemma GZ_break1 : forall x, GZ (break1_st x) = GZ x.
  Proof.
    intros x. unfold break1_st. rewrite GZ_set_match_available. rewrite <- (proj1 (slit_tally_eq x)).
    exact (proj1 (GI_fields _ _ (GI_tally_lit x (arr_get (ds_window x) (ds_strstart x - 1))))).
  Qed.
  Lemma GZ_set_insert : forall u v, GZ (set_insert u v) = GZ u. Proof. reflexivity. Qed.
End SlowB.





Lemma deflate_tail_finish : forall x,
  fst (deflate_tail x Z_FINISH) = flush_block_only x 1 /\ snd (deflate_tail x Z_FINISH) <> need_more
  /\ (snd (deflate_tail x Z_FINISH) = finish_started \/ snd (deflate_tail x Z_FINISH) = finish_done).
Proof.
  intros x. unfold deflate_tail. change (Z_FINISH =? Z_FINISH) with true. cbv iota. rewrite flush_block_eq'.
  destruct (cs_avail_out (ds_strm (flush_block_only x 1)) =? 0); cbn; (split; [reflexivity|]); (split; [discriminate|]); [left | right]; reflexivity.
Qed.

Theorem bslow : forall c0 s flush IN0, FB_CALL -> BFPRE c0 s flush -> dmode s = 4 ->
  ds_lit_bufsize s = 16384 -> ds_w_size s = 32768 -> flush = Z_NO_FLUSH \/ flush = Z_FINISH -> BT IN0 s ->
  let r := deflate_slow s flush in
  (snd r = need_more -> BT IN0 (fst r) /\ Psi IN0 s <= Psi IN0 (fst r))
  /\ (snd r <> need_more -> flush = Z_FINISH /\ 0 <= Apos IN0 (fst r) /\ Psi IN0 s <= Psi IN0 (fst r) + 5
                            /\ (snd r = finish_started \/ snd r = finish_done) /\ cs_avail_in (ds_strm (fst r)) = 0)
  /\ CF (fst r) = CF s
  /\ GZ (fst r) = GZ s /\ (snd r = need_more -> INS s = 0 -> INS (fst r) = 0).
Proof.
  intros c0 s flush IN0 HFB (HC0 & HDC & Hp & Hst & Hfl) Hm HL HW HFL HB.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (bloop c0 s flush IN0 HC0 HFB HL HW (lz_fuel s) s HF (lz_fuel_meas s Hmz) HB) as [BL EL].
  destruct (sloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ HR].
  pose proof (loop_noflush_some c0 s flush HC0 HFB (lz_fuel s) s) as NS.
  pose proof (cfloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as CL.
  pose proof (loop_none_ain c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as AL.
  destruct (giloop c0 s flush HC0 HFB HW (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [GL IL].
  cbv zeta. rewrite deflate_slow_eq.
  set (lp := deflate_slow_loop (lz_fuel s) s flush) in *. clearbody lp. destruct lp as [s1 o]. cbn [fst snd] in *.
  destruct o as [bs|].
  - cbn [fst snd]. destruct HR as (_ & _ & _ & ->).
    split; [intros _; split; [exact BL | exact EL]|]. split; [intros HH; contradiction|]. split; [exact CL|].
    split; [exact GL | intros _ H0; exact (IL H0)].
  - destruct HFL as [F0|F4]; [exfalso; exact (NS F0 HF (lz_fuel_meas s Hmz) eq_refl)|].
    destruct HR as [HF1 Hl1]. specialize (AL eq_refl).
    destruct (btail_state c0 s IN0 HC0 s1 HF1 Hl1 BL) as (TU & CU & NRU & NBU & HAU & EPU).
    assert (CU' : CF (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = CF s)
      by (destruct (negb _); [rewrite CF_break1|]; exact CL).
    assert (AU : AIN (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = 0)
      by (destruct (negb _); [rewrite AIN_break1|]; exact AL).
    assert (GU : GZ (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = GZ s)
      by (destruct (negb _); [rewrite GZ_break1|]; exact GL).
    cbv zeta in *.
    set (u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) in *. clearbody u.
    destruct (btail_flush c0 s IN0 HC0 HFB HL HW u TU CU NRU NBU HAU) as [HP HA'].
    subst flush. destruct (deflate_tail_finish (tail_st u)) as (E1 & E2 & E3).
    split; [intros HH; exfalso; exact (E2 HH)|].
    split.
    + intros _. rewrite E1. split; [reflexivity|]. split; [exact HA'|]. split; [lia|]. split; [exact E3|].
      rewrite <- (AIN_def (flush_block_only (tail_st u) 1)). rewrite AIN_flush_block_only, AIN_tail_st. exact AU.
    + rewrite E1. split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'|].
      split; [| intros HH; exfalso; exact (E2 HH)].
      rewrite (proj1 (GI_fields _ _ (GI_flush_block_only (tail_st u) 1))). unfold tail_st. rewrite GZ_set_insert. exact GU.
Qed.


Theorem bslow_frames : forall c0 s flush, FB_CALL -> BFPRE c0 s flush -> dmode s = 4 -> ds_w_size s = 32768 ->
  flush = Z_NO_FLUSH \/ flush = Z_FINISH ->
  let r := deflate_slow s flush in
  CF (fst r) = CF s /\ GZ (fst r) = GZ s /\ (snd r = need_more -> INS s = 0 -> INS (fst r) = 0)
  /\ (snd r <> need_more -> flush = Z_FINISH /\ (snd r = finish_started \/ snd r = finish_done)).
Proof.
  intros c0 s flush HFB (HC0 & HDC & Hp & Hst & Hfl) Hm HW HFL.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (sloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ HR].
  pose proof (loop_noflush_some c0 s flush HC0 HFB (lz_fuel s) s) as NS.
  pose proof (cfloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as CL.
  destruct (giloop c0 s flush HC0 HFB HW (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [GL IL].
  cbv zeta. rewrite deflate_slow_eq.
  set (lp := deflate_slow_loop (lz_fuel s) s flush) in *. clearbody lp. destruct lp as [s1 o]. cbn [fst snd] in *.
  destruct o as [bs|].
  - cbn [fst snd]. destruct HR as (_ & _ & _ & ->).
    split; [exact CL|]. split; [exact GL|]. split; [intros _ H0; exact (IL H0) | intros HH; contradiction].
  - destruct HFL as [F0|F4]; [exfalso; exact (NS F0 HF (lz_fuel_meas s Hmz) eq_refl)|].
    assert (CU' : CF (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = CF s)
      by (destruct (negb _); [rewrite CF_break1|]; exact CL).
    assert (GU : GZ (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = GZ s)
      by (destruct (negb _); [rewrite GZ_break1|]; exact GL).
    cbv zeta.
    set (u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) in *. clearbody u.
    subst flush. destruct (deflate_tail_finish (tail_st u)) as (E1 & E2 & E3).
    rewrite E1. split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'|].
    split; [rewrite (proj1 (GI_fields _ _ (GI_flush_block_only (tail_st u) 1))); unfold tail_st; rewrite GZ_set_insert; exact GU|].
    split; [intros HH; exfalso; exact (E2 HH) | intros _; split; [reflexivity | exact E3]].
Qed.
