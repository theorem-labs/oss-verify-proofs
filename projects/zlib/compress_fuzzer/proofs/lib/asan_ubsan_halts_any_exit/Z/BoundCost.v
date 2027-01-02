(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundCost.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees CompressModel DeflateOverlay RefDeflSafeZ BoundDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BoundCost () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive02K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9BoundCost6allpowK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9BoundCost7dist_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9BoundCost;allpow_specK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init9Datatypes9andb_propC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9BoundCost9dist_costK47Corelib7Numbers7BinNums8positive01C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6leb_leK47Corelib4Init5Logic3and01C46Stdlib4Bool4Bool8orb_propI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z6ltb_ltK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03".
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
  ltac2:(KReplay.run1 (kr_t_BoundCost ()) [] "p%1p'2g0000S10g000NS11g000iS12g001ES13g001cS14O1f0O2Q12f0Q13g002HS15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q14O1O1S16O1O1O1O1O1O1O1O1O1O1S17O1O1O1O1S18O2O2S19g002mg003GS1:g003gS1;O2S1<g004GS1=Q1:g004ag006:S1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>g006YO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1?g0078S1@Q13Q14O1O3Q1;O3S1AdQ1Ag008RQ1?Q1@Q13Q14O1f0f2Q10g00:0S1Bg00:PS1CO1g00;<S1DQ1CO1g00;\Q10f1O2S1Eg00<:S1FQ10O1g00<XS1Gg00=<S1HQ10O1g00=gS1Ig00>FS1JQ1Jg00>fS1Kg00?FS1LQ1HQ10O1Q1IQ1JQ1JQ1Kg00?jS1MQ1HQ10O1Q1IQ1JQ1JQ1Kg00@NS1NQ10g00A9S1OQ10Q13Q14O1O2S1Pg00A\S1Qg00BCS1RQ10Q14O2S1SO4g00BfS1TO7S1UQ1MQ1HQ10O1Q1IQ1JQ1JQ1KQ1NQ10Q1SQ1QQ1OQ10Q18O2S1VO4Q1TO7O7g00CFS1WQ1JO1Q1LQ1HQ10O1Q1IQ1JQ1JQ1KQ1UQ1MQ1HQ10O1Q1IQ1JQ1JQ1KQ1NQ10Q1Sg00ChS1Xg00DOQ10Q1PQ1VO3O4Q1TO7O7O8g00E2Q1HQ10O1Q1KO2S1Yg00ETf0f2Q1<Q1=Q1:g00FFf0f2O2Q1;O3dg00G2Q10g00GQf1O3O4S1Zi204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123Q10Q19Q11Q12Q13Q14O1f1O2g00GoS1[f1g00HKQ13Q14O1Q18O2O2O2pB1000pB1123f0f3f2O2i247__arithpB2124O6Q1=Q1:Q1@f2O1Q1;O3g00Hhg00IKS1\g00IhS1]f3O1Q13Q15g00KDS1^Q16O1O1O1S1_O2S1`g00KiS1ag00LFS1bQ13Q17O1S1cf3O2Q1\Q1]f3O1Q13Q1^Q1^Q1^Q14O1O1O1O1S1dO2O2S1ef0O3Q11Q1=Q1:Q1`Q1;O3Q1=Q1:Q1eQ1;O3O2Q11Q1=Q1:Q1\Q1]f4O1Q1_O2Q1;O3Q1=Q1:Q1aQ1bQ1cf4O2Q1\Q1]f4O1Q1dO2O2Q1;O3Q11Q12Q1]f5O1Q1_O2Q12f5Q1cO2Q12Q1]f6O1Q1dO2pB1000O2f0Q1=Q1:Q1\Q1]f6O1Q1_O2Q1;O3Q1=Q1:Q1aQ1bQ1cf7O2Q1\Q1]f7O1Q1dO2O2Q1;O3Q10Q10Q11Q1=Q1:Q1\f1f0O2Q1;O3Q12f2f1O2pB1000S1fQ12f1f0O2Q1=Q1:Q1\f2f1O2Q1;O3S1gpB1000Q1gQ12f3f2O2pB1000g00Lcf1f0O2f1n2001000000120000000i251mpB0125i261npB0126S1hQ10Q10Q1fpB1125pB1126S1if0Q1]f9O1Q1_f2O3Q12Q1]f9O1Q1_O2g00MCQ12Q1]f:O1Q1_O2Q12f:Q1cO2S1jQ12Q1]f;O1Q1dO2pB1000f0Q1jg00M^Q1bQ1cf;O2S1kQ1\Q1]f;O1Q1dO2S1lf3O3g00N:S1mQ1=Q1:Q1kQ1;O3Q1=Q1:Q1lQ1;O3O2Q1mQ1=Q1:Q1bQ1cf<O2Q1;O3Q1=Q1:Q1\Q1]f<O1Q1dO2Q1;O3Q12Q1]f=O1Q1dO2f0Q1=Q1:Q1bQ1cf=O2Q1;O3Q10Q10Q11Q1=Q1:Q1bf1f0O2Q1;O3Q1[f2f1O2pB1000S1nQ1[f1f0O2Q1=Q1:Q1bf2f1O2Q1;O3S1opB1000Q1oQ1[f3f2O2pB1000g00NTf1f0O2f1n2001000000120000000pB0125pB0126Q10Q10Q1npB1125pB1126f0Q1cf?f1O3Q1[Q1cf?O2p-0Q10Q1BQ1CO1Q1DQ1CO1g00O4Q10Q1Ef1g00ORQ10O1O4Q1FQ10O1Q1GQ1HQ10O1Q1IQ1JQ1JQ1KQ1MQ1HQ10O1Q1IQ1JQ1JQ1KQ1NQ10Q1RQ10Q15Q14O1O2S1pQ1QQ1OQ10Q1cO2S1qO4Q1TO7Q1WQ1JO1Q1GQ1HQ10O1Q1IQ1JQ1JQ1KQ1MQ1HQ10O1Q1IQ1JQ1JQ1KQ1NQ10Q1qQ1XQ1pO4Q1TO7Q1WQ1JO1g00P0Q1HQ10O1Q1IQ1JQ1JQ1Kf3O6O8O8Q1YQ1ZpB2120pB2121pB2122pB0123i274__p1pB0127p-0Q10Q12f0Q1cO2Q1[Q1cf1O2f3pB1000pB1000pB1123pB1127f0Q12Q1]fAO1Q1dO2fAf6f1O4pB2124i282H2pB2128i291HpB2129pB0128f0O1Q1=Q1:Q1\Q1]f=O1Q1dO2Q1;O3Q1hQ1if0Q1]f?O1Q1df1O3Q12Q1]f?O1Q1dO2f0pB2128pB2129pB0128f0O1n200100000021100011000pB2128i2:2HnpB012:O4i2;2H1pB212;pB2129pB0128pB012;f1f0O2n2001000000121000000pB2129pB2129i2<1RpB212<i2=2HdpB012=i2>1dpB012>o").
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
