(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11-01: copied from proofs/plugin-hostd/fuzz_reply/lib/CJ/Lib/ZBridge.v (the cf layer at R that carried fuzz_reply's ASan tops), with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/curl/fuzz_bufq/lib/R/CJ/Lib/ZBridge.v; 14 of its 410 lines of code are new or changed and 46 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/curl/fuzz_bufq/proofs/lib/R/A/Bz/Lib/ZBridge.v; 8 of its 411 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState Mem.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Mem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZBridge () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3ltbC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions9bv_signedC56Stdlib6ZArith6BinInt1Z4lxorC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z9ltb_spec0I47Corelib4Init9Datatypes7reflect00C46Stdlib4Bool4Bool>eq_true_iff_eqC47Corelib4Init5Logic3iffK47Corelib4Init9Datatypes4bool01C47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses>iff_TransitiveC47Corelib7Classes9Morphisms?eq_proper_proxyC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib7Classes9MorphismsNtrans_sym_co_inv_impl_morphismC47Corelib7Classes?RelationClasses?Equivalence_PERC47Corelib7Classes?RelationClasses?iff_equivalenceC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula09I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z9mod_smallK46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula03C47Corelib4Init5Logic3notC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3mulK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z7mod_addK46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge<zb_lxor_signC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge9zb_signedC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3b2zC47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_slti".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.





Definition inr64 (e : Z) : Prop := (0 <= e < 2^64)%Z.

Lemma zr_word : forall x : word, inr64 (bv_unsigned x).
Proof. intros x. pose proof (bv_unsigned_in_range 64 x). unfold bv_modulus in *. exact H. Qed.
Lemma zr_bv : forall n (x : bv n), (n <= 64)%N -> inr64 (bv_unsigned x).
Proof.
  intros n x Hn. pose proof (bv_unsigned_in_range n x) as H. unfold bv_modulus, inr64 in *.
  split; [lia|]. apply Z.lt_le_trans with (2 ^ Z.of_N n)%Z; [lia|]. apply Z.pow_le_mono_r; lia.
Qed.
Lemma zr_lit : forall z, (0 <= z < 2^64)%Z -> inr64 z.
Proof. intros; assumption. Qed.
Lemma zr_mod64 : forall e, inr64 (e mod 2^64).
Proof. intros. unfold inr64. apply Z.mod_pos_bound. lia. Qed.
Lemma zr_mod : forall e k, (0 <= k <= 64)%Z -> inr64 (e mod 2^k).
Proof.
  intros e k Hk. unfold inr64. pose proof (Z.mod_pos_bound e (2^k) ltac:(apply Z.pow_pos_nonneg; lia)).
  split; [lia|]. apply Z.lt_le_trans with (2^k)%Z; [lia|]. apply Z.pow_le_mono_r; lia.
Qed.
Lemma zr_mod_any : forall e p, (0 < p <= 2^64)%Z -> inr64 (e mod p).
Proof. intros e p Hp. unfold inr64. pose proof (Z.mod_pos_bound e p ltac:(lia)). lia. Qed.
Lemma zr_land_l : forall a b, inr64 a -> (0 <= b)%Z -> inr64 (Z.land a b).
Proof.
  intros a b [Ha Ha'] Hb. unfold inr64. pose proof (Z.land_nonneg a b) as Hn.
  split; [lia|].
  destruct (Z.eq_dec (Z.land a b) 0) as [->|Hnz]; [lia|].
  destruct (Z.eq_dec a 0) as [->|Haz]. { rewrite Z.land_0_l. lia. }
  apply Z.log2_lt_pow2; [lia|].
  pose proof (Z.log2_land a b ltac:(lia) Hb).
  assert (Z.log2 a < 64)%Z by (apply Z.log2_lt_pow2; lia). lia.
Qed.
Lemma zr_land_r : forall a b, (0 <= a)%Z -> inr64 b -> inr64 (Z.land a b).
Proof. intros. rewrite Z.land_comm. apply zr_land_l; assumption. Qed.

Lemma land_mask_mod : forall e m, (0 <= m < 2^64)%Z -> Z.land e m = Z.land (e mod 2^64) m.
Proof.
  intros e m Hm. apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec.
  destruct (Z.lt_ge_cases i 64).
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - replace (Z.testbit m i) with false. { rewrite !andb_false_r. reflexivity. }
    symmetry. destruct (Z.eq_dec m 0) as [->|]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 64%Z; [apply Z.log2_lt_pow2; lia|lia].
Qed.
Lemma zr_land_lit : forall e m, (0 <= m < 2^64)%Z -> inr64 (Z.land e m).
Proof.
  intros e m Hm. rewrite land_mask_mod by exact Hm. apply zr_land_r; [|exact Hm].
  apply Z.mod_pos_bound. lia.
Qed.
Lemma zr_lor : forall a b, inr64 a -> inr64 b -> inr64 (Z.lor a b).
Proof. intros a b Ha Hb. unfold inr64 in *. apply Z_lor_range; lia. Qed.
Lemma zr_lxor : forall a b, inr64 a -> inr64 b -> inr64 (Z.lxor a b).
Proof. intros a b Ha Hb. unfold inr64 in *. apply Z_lxor_range; lia. Qed.
Lemma zr_shiftr : forall a k, inr64 a -> (0 <= k)%Z -> inr64 (Z.shiftr a k).
Proof. intros a k Ha Hk. unfold inr64 in *. apply Z_shiftr_range; lia. Qed.
Lemma zr_div : forall a k, inr64 a -> (0 < k)%Z -> inr64 (a / k).
Proof.
  intros a k [Ha Ha'] Hk. unfold inr64. split. { apply Z.div_pos; lia. }
  apply Z.le_lt_trans with a; [|lia]. apply Z.div_le_upper_bound; [lia|]. nia.
Qed.
Lemma zr_b2z : forall b, inr64 (Z.b2z b).
Proof. intros [|]; cbv; split; congruence. Qed.
Lemma zr_ite : forall (b : bool) x y, inr64 x -> inr64 y -> inr64 (if b then x else y).
Proof. intros [|]; auto. Qed.

Lemma inr64_unsigned_lit : forall e, inr64 e -> bv_unsigned (Z_to_bv 64 e) = e.
Proof. intros e H. apply unsigned_lit. exact H. Qed.

Ltac is_Zlit_zb a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.


Ltac slim := repeat match goal with x := _ : Z |- _ => clearbody x end.
Ltac flia := first [ assumption | slim; lia | lia ].


Ltac zrange :=
  lazymatch goal with
  | |- inr64 ?e =>
      lazymatch e with
      | bv_unsigned _ => first [ apply zr_word | apply zr_bv; vm_compute; congruence ]
      | Z.land _ ?mk => first [ is_Zlit_zb mk; apply zr_land_lit; flia
                              | apply zr_land_l; [zrange | zrange_nonneg] | apply zr_land_r; [zrange_nonneg | zrange] ]
      | Z.lor _ _ => apply zr_lor; [zrange | zrange]
      | Z.lxor _ _ => apply zr_lxor; [zrange | zrange]
      | Z.shiftr _ _ => apply zr_shiftr; [zrange | flia]
      | Z.modulo _ (2^64)%Z => apply zr_mod64
      | Z.modulo _ _ => first [ apply zr_mod_any; flia | apply zr_mod; flia ]
      | Z.div _ _ => apply zr_div; [zrange | flia]
      | Z.b2z _ => apply zr_b2z
      | (if _ then _ else _) => apply zr_ite; [zrange | zrange]
      | _ => first [ apply zr_lit; flia
                   | is_var e; progress (unfold e); zrange ]   
      end
  | |- (0 <= ?e < _)%Z => change (inr64 e); zrange
  end
with zrange_nonneg :=
  lazymatch goal with
  | |- (0 <= ?e)%Z =>
      first [ apply (proj1 (A:=(0 <= e)%Z) (B:=(e < 2^64)%Z)); change (inr64 e); zrange
            | apply Z.land_nonneg; left; zrange_nonneg
            | apply Z.lor_nonneg; split; zrange_nonneg
            | apply Z.lxor_nonneg; split; zrange_nonneg   
            | apply Z.shiftr_nonneg; zrange_nonneg
            | apply Z.shiftl_nonneg; zrange_nonneg
            | flia
            | is_var e; progress (unfold e); zrange_nonneg ]
  end.





Lemma Z_to_bv_mod64 : forall e, Z_to_bv 64 (e mod 2^64) = Z_to_bv 64 e.
Proof.
  intros e. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64)%Z.
  apply Z.mod_mod. lia.
Qed.



Lemma zb_land_pow2_small : forall y k, (0 <= y < 2^k)%Z -> (0 <= k)%Z -> Z.land y (2^k) = 0%Z.
Proof.
  intros y k Hy Hk. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i k) as [->|Hne].
  - rewrite Z.pow2_bits_true by lia. rewrite andb_true_r.
    apply Z.testbit_false; [lia|]. rewrite Z.div_small by lia. reflexivity.
  - rewrite Z.pow2_bits_eqb by lia. replace (k =? i)%Z with false by (symmetry; apply Z.eqb_neq; lia). apply andb_false_r.
Qed.
Lemma zb_lxor_pow2_small : forall y k, (0 <= y < 2^k)%Z -> (0 <= k)%Z -> Z.lxor y (2^k) = (y + 2^k)%Z.
Proof. intros. symmetry. apply Z.add_nocarry_lxor. apply zb_land_pow2_small; assumption. Qed.

Lemma zb_lxor_sign : forall x, (0 <= x < 2^64)%Z -> Z.lxor x (2^63) = ((x + 2^63) mod 2^64)%Z.
Proof.
  intros x Hx. destruct (Z.lt_ge_cases x (2^63)).
  - rewrite zb_lxor_pow2_small by lia. rewrite Z.mod_small by lia. reflexivity.
  - set (y := (x - 2^63)%Z). replace x with (y + 2^63)%Z by lia.
    rewrite <- (zb_lxor_pow2_small y 63) at 1 by lia. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
    replace (y + 2^63 + 2^63)%Z with (y + 1 * 2^64)%Z by lia. rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
Qed.


Lemma zb_signed : forall x : word,
  bv_signed x = (if bv_unsigned x <? 2^63 then bv_unsigned x else bv_unsigned x - 2^64)%Z.
Proof.
  intros x. pose proof (bv_unsigned_in_range 64 x) as Hr. unfold bv_modulus in Hr.
  unfold bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with (2^64)%Z in *. change (2^64 / 2)%Z with (2^63)%Z.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)).
  - rewrite Z.mod_small by lia. lia.
  - rewrite <- (Z.mod_add _ (-1)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma bv_eqb_Z : forall x y : word, bv_eqb x y = (bv_unsigned x =? bv_unsigned y)%Z.
Proof. reflexivity. Qed.
Lemma bv_ltu_Z : forall x y : word, bv_ltu x y = (bv_unsigned x <? bv_unsigned y)%Z.
Proof. reflexivity. Qed.

Lemma bv_lts_lxor : forall x y : word,
  bv_lts x y = (Z.lxor (bv_unsigned x) (2^63) <? Z.lxor (bv_unsigned y) (2^63))%Z.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZBridge ()) [] "p%1p%2p%3p'2g0000g000SS10g0011S11Q11Q11Q11Q11Q11g001VS12O1O1O1O1O1O1S13O1S14O1S15Q15g002;S16g002YS17g0037S18Q17g003WS19g0044S1:Q14f1O2S1;g004^S1<g005;S1=Q11Q12O1O1S1>Q1=g005YS1?Q1?Q1?Q1?Q1?Q12O1O1O1O1O1S1@O1S1AO2S1BO2Q1;g006>S1CQ1;Q1<Q1>Q1=Q13O1S1DO2S1EO2n0100000020000Q17g006[S1FQ18Q19f0g0075S1GQ14f1O2S1HO2Q19g007]S1IQ1:Q14f2O2S1JQ1BO2S1KQ1IQ1;Q1BO2S1LO2S1MO3i201zpB0120Q16Q17Q18Q17Q19Q1:Q14f0O2S1NQ1BO2Q1NQ1CQ1NQ1EO2n0100000020000Q17Q1FQ18Q19Q18Q17Q19Q1JQ1BO2Q1JQ1CQ1JQ1EO2n0100000020000S1Of0O2Q1MO3pB0120g008;Q14f1O2S1Pg008nS1Qg009IS1Rg009eS1SQ1;O2g00:CS1TQ1;g00:_Q14O1O2O2S1UQ1PQ1UQ16Q17g00;HS1Vg00;hS1WQ1:Q14f3O2S1XQ1BO2Q1EO2Q17Q1FQ18Q19Q18Q17Q19Q1:Q14f4O2S1YQ1BO2S1ZQ1YQ1CQ1YQ1EO2n0100000020000Q18Q17Q19Q1XQ1BO2S1[Q1XQ1CQ1XQ1EO2n0100000020000S1\O2S1]Q19f0Q1IQ1XQ1BO2S1^O2O3pB0120Q16Q17Q1VQ1WQ1JQ1BO2Q1EO2Q17Q1FQ18Q1]Q19Q1VQ1WQ1YQ1BO2Q1EO2f0O2O3pB0120g00<ES1_Q1XQ1BO2g00<hS1`Q1TQ1XQ1BO2Q1[O2Q1ZQ18Q1`Q1TQ1:Q14f5O2Q1BO2Q1FQ18Q19Q18Q17f1Q1:Q14f7O2S1aQ1CQ1aQ1EO2n0100000020000Q18Q17Q19Q1:Q14f6O2S1bQ1BO2S1cQ1bQ1CQ1bQ1EO2n0100000020000O2Q19Q1VQ1WQ1aQ1BO2Q1EO2Q1VQ1WQ1bQ1BO2Q1EO2O2O3f1Q1TQ1bQ1BO2S1dQ1_Q1bQ1BO2S1eQ1`Q1dQ1cO2S1fQ19Q1aQ1BO2S1gQ18Q1`Q1TQ1:Q14f8O2Q1BO2S1hQ1FQ18Q19Q1:Q14f;O2S1iQ18Q17f1Q1:Q14f:O2S1jQ1CQ1jQ1EO2S1kn0100000020000S1lO2Q19Q1VQ1WQ1iQ1BO2S1mQ1EO2S1nQ1VQ1WQ1jQ1BO2S1oQ1EO2S1pO2S1qO3f1Q1TQ1:Q14f9O2Q1BO2S1rQ16Q17Q1mQ17Q1FQ18Q19Q1:Q14f<O2S1sQ1iO2S1tQ19f0Q1nO2S1uO3pB0120Q16Q17Q1oQ17Q1FQ18Q1tQ19Q1WQ1sQ1BO2S1vf0O2S1wO3pB0120g00=KS1xQ19Q1iQ1jO2S1yQ19Q1mQ1oO2S1zg00=mS1{Q1FQ18Q1yg00>FS1|O3Q1TQ1iQ1jO2O2g00>fS1}p-0Q1{g00?`S1~Q1FQ18Q1tQ1|O3Q1TQ1sQ1iO2S20f0Q1FQ18Q19Q1vQ1mO2Q1|O3S21Q21g00@QS22p-0Q21O2O9i215lemmapB0121g00A=S23Q1iQ1jO2Q1{Q1FQ18Q1zQ1|O3Q1TQ1mQ1oO2O2g00A]S24p-0Q1{g00BXp-0Q1{g00CJO3S25Q20Q21Q1TQ1vQ1mO2f0O7pB0121Q23Q1mQ1oO2g00D<S26Q1>Q1AO2S27Q1TQ1SQ1>O2S28Q1RQ1SQ1AO2Q1TQ1SQ1BO2pB1000S29pB1000S2:Q1RQ1SQ1>O2S2;g00DdS2<g00E@S2=Q1>Q1Af1O3pB0000i222HapB0122S2>Q2;Q2<Q1RQ1SQ1BO2pB1000pB1122S2?Q26Q1>Q1DO2S2@Q28Q1RQ1SQ1DO2Q1TQ1SQ1EO2pB1000S2ApB1000S2BQ2;Q2<Q2=Q1>Q1Df1O3pB0000pB0122S2CQ2;Q2<Q1RQ1SQ1EO2pB1000pB1122S2Df1g00EdS2Eg00F>g00FdQ1SQ1>O2O2Q28eS2FO1S2GQ2Af4Q2FO1S2HQ29Q17Q17g00GES2Ig00GeS2JO1g00HQS2KQ2JO1g00I1Q17g00IOS2LQ17f2O2f1g00ImS2MQ17O1O4S2Ng00JKS2OQ17O1g00JiS2Pg00KMS2QQ17O1g00L8S2Rg00LWS2SQ2Sg00M7S2Tg00MWS2UQ2QQ17O1Q2RQ2SQ2SQ2Tg00N;S2VQ17g00NfS2WQ17Q12O2S2Xg00OIS2YQ2WQ17Q11Q12O1O2S2ZO4g00P0S2[O7Q2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17g00PPS2\Q17Q2Xg00Q3S2]Q17g00QVS2^Q17Q1>O2S2_Q10Q1@O1O3S2`O3S2aQ2YQ2\Q17Q2ZQ2`O3S2bO4Q2[O7O7g00R9Q2QQ17O1Q2TO2S2cg00R[f0f2Q2EQ18Q1|O2Q1FQ18g00SMf0f2O2Q1|O3dg00T9Q17Q1Sf1O3O4S2di234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127Q17Q17Q1{Q1Tf0f1O2Q1TQ1Wf0Q1BO2S2eQ1Wf1Q1BO2S2fO2O2pB1126pB1127f0Q1:Q14fAO2S2gQ1:Q14fBO2S2hO2S2ii287__arithpB2128i296__sat4pB2129i2:6__sat2pB212:i2;6__sat1pB212;pB212:i2<6__sat3pB212<pB2129O2O2O3Q1pg00TXS2jQ1oQ1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29p-0Q17Q2IQ2JO1Q2KQ2JO1Q2LQ17f1O2S2kQ2OQ17O1g00U;S2lQ2QQ17O1Q2RQ2SQ2SQ2TQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2XQ2YQ2`O4Q2[O7S2mg00U_S2nQ2SO1Q2lQ2QQ17O1Q2RQ2SQ2SQ2Tg00VAS2oQ2QQ17O1Q2RQ2SQ2SQ2TQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2^Q17Q1SO2S2pg00VeS2qQ2XO4Q2[O7S2rg00WLQ2QQ17O1Q2RQ2SQ2SQ2Tf3O6S2sO7Q2nQ2SO1Q2oQ2QQ17O1Q2RQ2SQ2SQ2TQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2pQ2qQ2aO4Q2[O7Q2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2aQ2YQ2]Q17Q2_Q14O3S2tO4Q2[O7O7O8O8Q2cQ2dpB2123pB2124pB2125pB0126i2=4__p1pB012=S2up-0Q17Q1Tf0Q1BO2S2vQ1QQ1RQ1Sf1O2S2wf2O2Q1QQ1RQ1SQ1Wf2Q1BO2S2xO2Q1TQ2xQ1EO2O2pB1000pB1000pB1126pB112=S2yf0Q1TQ2gQ1EO2Q2gf7f?O4pB2128S2zpB2129pB212:pB212;pB212:pB212<pB2129O3O6Q1nQ2jQ1mQ1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q2uQ2yf0Q1TQ2hQ1EO2Q2hf;f@O4pB2128S2{pB2129pB212:pB212;pB212:pB212<pB2129O3O6i2>2l0pB012>f0O1g00X0S2|Q1rO1S2}Q16Q17Q1mQ17Q1FQ18Q19Q1sQ1CQ1iQ1EO2S2~O2S30Q1uO3pB0120g00XIS31Q17Q1VQ1WQ1og00Xeg00YBS32Q12O1Q1EO2S33O2S34Q1EO2S35Q17Q1FQ18Q30Q1wO3pB0120S36Q16Q17Q34Q36Q1xQ19Q1iQ1kO2S37Q19Q1mQ34O2S38Q1{Q1FQ18Q37Q1|O3Q1TQ1iQ1kO2O2Q1}p-0Q1{Q1~Q1FQ18Q30Q1|O3Q1TQ1sQ2~O2S39f0Q1FQ18Q19Q1vQ1WQ1mQ33O2S3:O2Q1|O3S3;Q3;Q22p-0Q3;O2O9pB0121Q23Q1iQ1kO2Q1{Q1FQ18Q38Q1|O3Q1TQ1mQ34O2O2Q24p-0Q1{Q25Q39Q3;Q1TQ1vQ3:O2f0O7pB0121Q23Q1mQ34O2Q27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q17Q17Q2IQ2JO1Q2KQ2JO1Q2NQ2OQ17O1Q2PQ2QQ17O1Q2RQ2SQ2SQ2TQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2XQ2Yg00Y`S3<Q17Q2ZQ2tO3S3=O4Q2[O7Q2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2aQ2YQ2\Q17Q2bg00ZCQ17Q2^Q17Q32Q12O1O2Q2tO3S3>O3S3?O4Q2[O7O7Q2cQ2dpB2123pB2124pB2125pB0126pB0127Q17Q17Q1{Q1Tf0Q1Cf1Q1EO2S3@O2Q1TQ2eQ1WQ2fQ33O2S3AO2O2pB1126pB1127Q2ipB2128pB212<pB212;i2?6__sat0pB212?pB212;pB212:pB212<O2O2O3Q35Q2jQ34Q1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29p-0Q17Q2IQ2JO1Q2KQ2JO1Q2kQ2OQ17O1Q2lQ2QQ17O1Q2RQ2SQ2SQ2Tg00ZfS3BQ2QQ17O1Q2RQ2SQ2SQ2TQ2mO6Q2nQ2SO1Q2lQ2QQ17O1Q2RQ2SQ2SQ2TQ2oQ2QQ17O1Q2RQ2SQ2SQ2TQ2sQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2XQ2YQ2tO4Q2[O7S3CO7Q2nQ2SO1Q2oQ2QQ17O1Q2RQ2SQ2SQ2TQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2pQ2qQ2\Q17Q2aQ3>O3S3DO4Q2[O7Q2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q3DQ2YQ2tO4Q2[O7O7O8O8Q2cQ2dpB2123pB2124pB2125pB0126pB012=S3Ep-0Q17Q2vg00[JS3FpB1000Q1Qf2Q1Tf1Q1EO2S3GO2Q1QQ1RQ1SQ1WQ2xQ33O2S3HO2Q1TQ3HQ1EO2O2pB1000pB1000pB1126pB112=S3If0Q1RQ1SQ2gO2Q2gf7f?O4pB2128S3JpB212<pB212;pB212?pB212;pB212:pB212<O3O6Q1pg00[gS3KQ1oQ32Q12O1Q1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q2IQ2JO1Q2KQ2JO1Q2MQ17O1Q2OQ17O1Q3BQ2QQ17O1Q2RQ2SQ2SQ2TQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q2tg00\HQ2pO4Q2[O7O6Q2cQ2dpB2123pB2124pB2125Q1FQ17Q1EQ1SO3Q3FpB1000f0pB2128S3LpB212<pB212;pB212?pB212;pB212:pB212<S3MO4O6Q1nQ2jQ1mQ1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q2{pB212<pB212;pB212?pB212;pB212:pB212<O3O6i2@1npB012@f0O1i2A1bi2B1ri2C1ln10212A12B01021112C1112@pB212ApB212BpB012Cf0O1Q2|Q1dO1Q1eQ1fQ1gQ18Q1`Q1hQ1FQ18Q19Q2~Q1lO2Q1qO3f1Q1rQ16Q17Q1oQ17Q1FQ18Q19Q1CQ1sQ1EO2S3NQ1iO2S3OQ19Q1VQ1vQ1EO2f0O2O3pB0120Q31Q17Q1VQ3:Q1EO2S3PQ17Q1FQ18Q3OQ19f0Q1mO2O3pB0120S3QQ16Q17Q3:Q3QQ1xQ19Q2~Q1jO2S3RQ19Q3:Q1oO2S3SQ1{Q1FQ18Q3RQ1|O3Q1TQ2~Q1jO2O2Q1}p-0Q1{Q1~Q1FQ18Q3OQ1|O3Q1TQ3NQ1iO2S3Tf0Q1FQ18Q19Q1WQ1vQ33O2S3UQ1mO2Q1|O3S3VQ3VQ22p-0Q3VO2O9pB0121Q23Q2~Q1jO2Q1{Q1FQ18Q3SQ1|O3Q1TQ3:Q1oO2O2Q24p-0Q1{Q25Q3TQ3VQ1TQ3UQ1mO2f0O7pB0121Q23Q3:Q1oO2Q27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q17Q17Q2IQ2JO1Q2KQ2JO1Q2NQ2OQ17O1Q2PQ2QQ17O1Q2RQ2SQ2SQ2TQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q3<Q17Q2XQ2tO3S3WQ2YQ2ZO4Q2[O7Q2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q3DQ2YQ2bO4Q2[O7O7Q2cQ2dpB2123pB2124pB2125pB0126pB0127Q17Q17Q1{Q1TQ1Cf0Q1EO2S3Xf1O2Q1TQ1WQ2eQ33O2S3YQ2fO2O2pB1126pB1127Q2ipB2128pB212<pB212;pB212?pB212;pB212:pB212<O2O2O3Q3PQ2jQ3:Q1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q3EQ3If0Q1RQ1SQ2hO2Q2hf;f@O4pB2128S3ZpB212<pB212;pB212?pB212;pB212:pB212<O3O6Q1nQ3KQ1mQ32Q12O1Q1EQ3MO4O6Q1pQ2jQ1oQ1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q2zpB212<pB212;pB212?pB212;pB212:pB212<O3O6pB012Cf0O1Q2}Q31Q17Q3PQ17Q1FQ18Q19Q3NQ2~O2S3[Q1uO3pB0120S3\Q16Q17Q3:Q3\Q31Q17Q35Q17Q1FQ18Q3[Q19Q3Uf0O2O3pB0120S3]Q16Q17Q34Q3]Q1xQ19Q2~Q1kO2S3^Q19Q3:Q34O2S3_Q1{Q1FQ18Q3^Q1|O3Q1TQ2~Q1kO2O2Q1}p-0Q1{Q1~Q1FQ18Q3[Q1|O3Q1TQ3NQ2~O2S3`f0Q1FQ18Q19Q3UQ3:O2Q1|O3S3aQ3aQ22p-0Q3aO2O9pB0121Q23Q2~Q1kO2Q1{Q1FQ18Q3_Q1|O3Q1TQ3:Q34O2O2Q24p-0Q1{Q25Q3`Q3aQ1TQ3UQ3:O2f0O7pB0121Q23Q3:Q34O2Q27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q17Q17Q2IQ2JO1Q2KQ2JO1Q2NQ2OQ17O1Q2PQ2QQ17O1Q2RQ2SQ2SQ2TQ2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q3WQ2YQ3=O4Q2[O7Q2UQ2QQ17O1Q2RQ2SQ2SQ2TQ2VQ17Q3DQ2YQ3?O4Q2[O7O7Q2cQ2dpB2123pB2124pB2125pB0126pB0127Q17Q17Q1{Q1TQ3XQ3@O2Q1TQ3YQ3AO2O2pB1126pB1127Q2ipB2128pB212<pB212;pB212?pB212;pB212:pB212<O2O2O3Q35Q2jQ34Q1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q3JpB2129pB212:pB212;pB212:pB212<pB2129O3O6Q1pQ3KQ1oQ32Q12O1Q1EQ2@Q2BQ2CQ2DQ2GQ2AQ3LpB212;pB212?pB212;S3bO4O6Q3PQ2jQ3:Q1EQ27Q2:Q2>Q2?Q2@Q2BQ2CQ2DQ2GQ2AQ2HQ29Q3ZpB2129pB212:pB212;pB212:pB212<pB2129O3O6Q1nQ3KQ1mQ32Q12O1Q1EQ3bO4O6i2D2n0pB012Df0O1n10212A12B01021112C1112@pB212ApB212BpB012@f0O1n10212A12B01021112C1112@pB212ApB212BQ1Kg00\oS3cQ1JQ2@Q2BQ2CQ2DQ2GQ2AQ17Q2IQ2JO1Q2KQ2JO1Q2kQ2OQ17O1Q2lQ2QQ17O1Q2RQ2SQ2SQ2TQ2oQ2QQ17O1Q2RQ2SQ2SQ2TQ2rQ3CO7S3dQ2nQ2SO1Q3dO8Q2cQ2dpB2123pB2124pB2125pB0126S3eQ17Q1QQ1RQ1Sf0O2Q1Tf0Q1EO2O2Q1QQ2wQ3GO2pB1000pB1126S3ff0Q1bf4O2pB2128pB212;pB212?pB212;O2O6Q1^Q3cQ1XQ2@Q2BQ2CQ2DQ2GQ2AQ3eQ3ff0Q1af5O2pB2128pB212;pB212?pB212;O2O6Q1FQ18Q19Q1\Q1OO2Q19Q1^Q1KO2O3ei2E2HypB212Ei2F2HxpB212FQ1GQ14f0O2g00^MS3gf0O1O6Q1HQ3gf1O1O6Q1FQ18g00_hQ14f1f0O3Q19Q1LQ1IQ1NQ1BO2O2O3ei2G1ypB012Gi2H1xpB012Ho").
Qed.


Lemma bv_lts_zero_r : forall x : word, bv_lts x (Z_to_bv 64 0) = (2^63 <=? bv_unsigned x)%Z.
Proof.
  intros x. unfold bv_lts. rewrite (zb_signed x). change (bv_signed (Z_to_bv 64 0)) with 0%Z.
  pose proof (bv_unsigned_in_range 64 x) as Hx. unfold bv_modulus in Hx. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Hx.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)); apply eq_true_iff_eq; rewrite Z.ltb_lt, Z.leb_le; lia.
Qed.

Lemma bv_lts_zero_l : forall x : word,
  bv_lts (Z_to_bv 64 0) x = ((0 <? bv_unsigned x) && (bv_unsigned x <? 2^63))%Z.
Proof.
  intros x. unfold bv_lts. rewrite (zb_signed x). change (bv_signed (Z_to_bv 64 0)) with 0%Z.
  pose proof (bv_unsigned_in_range 64 x) as Hx. unfold bv_modulus in Hx. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Hx.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)); apply eq_true_iff_eq; rewrite andb_true_iff, !Z.ltb_lt; lia.
Qed.


Lemma v_sltu_b2z : forall x y : word, v_sltu x y = Z_to_bv 64 (Z.b2z (bv_unsigned x <? bv_unsigned y)%Z).
Proof. intros. unfold v_sltu, c_ltu, bv_ltu. destruct (Z.ltb _ _); reflexivity. Qed.
Lemma v_slt_b2z : forall x y : word,
  v_slt x y = Z_to_bv 64 (Z.b2z (Z.lxor (bv_unsigned x) (2^63) <? Z.lxor (bv_unsigned y) (2^63))%Z).
Proof. intros. unfold v_slt, c_lts. rewrite bv_lts_lxor. destruct (Z.ltb _ _); reflexivity. Qed.
Lemma v_sltiu_b2z : forall (x : word) imm, v_sltiu x imm = Z_to_bv 64 (Z.b2z (bv_unsigned x <? bv_wrap 64 imm)%Z).
Proof. intros. unfold v_sltiu. destruct (Z.ltb _ _); reflexivity. Qed.
Lemma v_slti_b2z : forall (x : word) imm,
  v_slti x imm = Z_to_bv 64 (Z.b2z (Z.lxor (bv_unsigned x) (2^63) <? imm + 2^63)%Z).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZBridge ()) [] "p%1p%2p%3p'2g0000g000SS10g0011S11Q11Q11Q11Q11Q11g001VS12O1O1O1O1O1O1S13O1S14O1S15g002YS16g002;S17Q16g0037S18Q16g003WS19g0044S1:Q14f1O2S1;g004^S1<g005;S1=Q11Q12O1O1S1>Q1=g005YS1?Q1?Q1?Q1?Q1?Q12O1O1O1O1O1S1@O1S1AO2S1BO2Q1;g006>S1CQ1;Q1<Q1>Q1=Q13O1S1DO2S1EO2n0100000020000Q16g006[S1FQ15Q18Q15Q19f0f1O2g00`US1GQ14Q1=Q12O1O2S1HQ1GQ14g009eS1IO2S1Jn0100000020000Q1GQ14g00a;S1KQ19g007]S1LQ1:Q14f2O2S1MQ1BO2S1Ng00;hS1Of1Q1BO2S1PO2O1O2O3i201zpB0120g008;Q14f1O2g008nS1Qg009IS1RQ1IQ1;O2g00:CS1SQ1;g00:_Q14O1O2O2Q17Q16g00;HS1TQ1OQ1MQ1BO2Q1EO2Q16Q1FQ15Q18Q15Q19Q18Q16Q19Q1:Q14f3O2S1UQ1BO2S1VQ1UQ1CQ1UQ1EO2n0100000020000f2O2Q1HQ1Jn0100000020000Q1GQ14Q1KQ19f0Q1Of2Q1BO2S1WO2O1O2O3pB0120g00<ES1XQ1MQ1BO2g00<hS1YQ1SQ1MQ1BO2Q19Q1MQ1BO2O2Q1VQ18Q1YQ1SQ1:Q14f4O2Q1BO2Q1FQ15Q18Q15Q19Q18Q16f1Q1:Q14f6O2S1ZQ1CQ1ZQ1EO2S1[n0100000020000f5O2Q1HQ1Jn0100000020000Q1GQ14Q1KQ19Q1TQ1OQ1ZQ1BO2S1\Q1EO2S1]Q1Of5Q1BO2O2O1O2O3f1Q1SQ1:Q14f5O2Q1BO2S1^Q17Q16Q1\Q16Q1FQ15Q18Q15Q19Q1:Q14f7O2S1_f6O2S1`Q1HQ1Jn0100000020000Q1GQ14Q1KQ19f0Q1Of6Q1BO2O2O1O2S1aO3pB0120Q1XQ1Zf5O2Q1YQ1SQ1Zf5O2Q19Q1Zf5O2O2Q1`Q18Q1YQ1SQ1:Q14f8O2S1bf7O2Q1FQ15Q18Q15f1Q1HQ1Jn0100000020000S1cQ1GQ14Q1KQ19Q1OQ1:Q14f:O2Q1BO2S1dQ1Of9Q1BO2S1eO2S1fO1O2O3f1Q1SQ1:Q14f9O2S1gf8O2S1hQ1XQ1dQ1eO2S1iQ1YQ1SQ1dQ1eO2Q1fO2S1jQ19Q1OQ1:Q14f;O2Q1BO2S1kQ1Of:Q1BO2S1lO2S1mQ18Q1YQ1SQ1OQ1:Q14f<O2Q1BO2S1nQ1Of;Q1BO2S1oO2S1pQ1FQ15Q1HQ1GQ14Q1Kf1O1O2S1qO3S1rf1Q1SQ1OQ1:Q14f=O2S1sQ1BO2S1tQ1Of<Q1BO2S1uO2S1vg00EdS1wQ15Q1GQ14Q1Kg00>FS1xO1O2S1yO2S1zi212l1pB0121f0O1g00X0S1{Q1vO1S1|g00aXS1}Q1FQ15Q1HQ1GQ14Q1Kg00b7O1O2S1~O3S20g00D<S21Q1>Q1AO2S22Q1SQ1IQ1>O2S23Q1RQ1IQ1AO2Q1SQ1IQ1BO2pB1000S24pB1000S25Q1RQ1IQ1>O2S26g00DdS27g00E@S28Q1>Q1Af1O3pB0000i222HapB0122S29Q26Q27Q1RQ1IQ1BO2pB1000pB1122S2:Q21Q1>Q1DO2S2;Q23Q1RQ1IQ1DO2Q1SQ1IQ1EO2pB1000S2<pB1000S2=Q26Q27Q28Q1>Q1Df1O3pB0000pB0122S2>Q26Q27Q1RQ1IQ1EO2pB1000pB1122S2?f1Q1wg00F>g00FdQ1IQ1>O2O2Q23eS2@O1S2AQ2<f4Q2@O1S2BQ24p-0Q16Q16g00GES2Cg00GeS2DO1g00HQS2EQ2DO1g00I1Q16g00IOS2FQ16f2O2f1g00ImS2GQ16O1O4S2Hg00JKS2IQ16O1g00U;S2Jg00KMS2KQ16O1g00L8S2Lg00LWS2MQ2Mg00M7S2Ng00ZfS2OQ2KQ16O1Q2LQ2MQ2MQ2Ng00MWS2PQ2KQ16O1Q2LQ2MQ2MQ2Ng00N;S2QQ16g00PPS2RQ16g00NfS2SQ16Q12O2S2Tg00Q3S2UQ16g00QVS2VQ16Q1>O2S2WQ10Q1@O1O3S2XO3S2Yg00OIS2ZQ2RQ16Q2SQ16Q11Q12O1O2S2[Q2XO3S2\O4g00P0S2]O7S2^O6g00U_S2_Q2MO1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2TQ2ZQ2[O4Q2]O7S2`Q2_Q2MO1g00WLS2aQ2KQ16O1Q2LQ2MQ2MQ2Nf4O6S2bO8O8g00R9Q2KQ16O1Q2NO2S2cg00R[f0f2Q1wQ18Q1xO2Q1FQ18g00SMf0f2O2Q1xO3dg00T9Q16Q1If1O3O4S2di234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127i284__p1pB0128p-0Q16Q16Q1SQ1Of0Q1BO2S2eQ1PO2S2fg00[JS2gpB1000Q1Sf1f2O2S2hf4pB1000pB1000pB1126pB1127pB1128f0Q2gfDQ1:Q14fEO2f7f;O5S2ii297__arithpB2129i2:6__sat4pB212:i2;6__sat2pB212;i2<6__sat1pB212<pB212;i2=6__sat3pB212=pB212:O2i2>1npB012>f0O1i2?1bi2@1ri2A1ln11212?12@00021112A1112>pB212?pB212@i2B2l0pB012Bf0O1Q1{Q1hO1Q1iQ1jQ1mQ18Q1YQ1pQ1FQ15Q1JQ1qO3S2jf1Q1vQ1}Q1FQ15Q1JQ1yO3S2kQ22Q25Q29Q2:Q2;Q2=Q2>Q2?Q2AQ2<Q2BQ24p-0Q16Q16Q2CQ2DO1Q2EQ2DO1Q2HQ2IQ16O1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2^Q2_Q2MO1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2OQ2KQ16O1Q2LQ2MQ2MQ2NQ2`O6Q2_Q2MO1Q2bO8O8Q2cQ2dpB2123pB2124pB2125pB0126pB0127pB0128p-0Q16Q16Q2fQ2hQ2gpB1000f4pB1000pB1000pB1126pB1127pB1128Q2ipB2129pB212:pB212;pB212<pB212;pB212=pB212:O2pB012Bf0O1Q1|Q1wQ15Q1~O2S2li2C2n0pB012Cf0O1n11212?12@00021112A1112>pB212?pB212@pB012>f0O1n10212?12@01021112A1112>pB212?pB212@Q1]g00TXS2mQ1\Q1EQ22Q25Q29Q2:Q2;Q2=Q2>Q2?Q2AQ2<Q2BQ24p-0Q16Q2CQ2DO1Q2EQ2DO1Q2FQ16f1O2S2nQ2IQ16O1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2TQ2ZQ2XO4Q2]O7S2oQ2_Q2MO1Q2JQ2KQ16O1Q2LQ2MQ2MQ2Ng00VAS2pQ2KQ16O1Q2LQ2MQ2MQ2NQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2VQ16Q1IO2S2qg00VeS2rQ2TO4Q2]O7S2sQ2aQ2KQ16O1Q2LQ2MQ2MQ2Nf3O6S2tO7Q2_Q2MO1Q2pQ2KQ16O1Q2LQ2MQ2MQ2NQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2qQ2rQ2YO4Q2]O7Q2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2YQ2ZQ2UQ16Q2WQ14O3S2uO4Q2]O7O7O8O8Q2cQ2dpB2123pB2124pB2125pB0126pB0128p-0Q16Q1Sf0Q1BO2S2vQ1QQ1RQ1If1O2S2wf2O2Q1QQ1RQ1IQ1WO2Q1SQ1WQ1EO2O2pB1000pB1000pB1126pB1128f0Q1SQ1sQ1EO2Q1sf7f;O4pB2129pB212=pB212<i2D6__sat0pB212DpB212<pB212;pB212=O3O6pB012Af0O1Q1{Q1^O1g00XIQ16Q1TQ1OQ1\g00Xeg00YBS2xQ12O1Q1EO2S2yO2S2zQ1EO2S2{Q16Q1FQ15Q18Q15Q19Q1CQ1_Q1EO2f6O2S2|Q1HQ1Jn0100000020000Q1aO3pB0120S2}Q17Q16Q2zQ2}Q1XQ1[f5O2Q1YQ1SQ1[f5O2Q19Q1[f5O2O2Q2|Q18Q1YQ1SQ1CQ1bQ1EO2f7O2Q1FQ15Q1cQ1GQ14Q1KQ19Q1OQ1dQ2yO2S2~Q1eO2S30O1O2O3f1Q1SQ1CQ1gQ1EO2f8O2S31Q1XQ2~Q1eO2S32Q1YQ1SQ2~Q1eO2Q30O2S33Q19Q1OQ1kQ2yO2Q1lO2S34Q18Q1YQ1SQ1OQ1nQ2yO2Q1oO2S35Q1rf1Q1SQ1OQ1tQ2yO2Q1uO2S36Q1zpB012Bf0O1Q1{Q36O1S37Q1}Q20Q22Q25Q29Q2:Q2;Q2=Q2>Q2?Q2AQ2<Q2BQ24p-0Q16Q16Q2CQ2DO1Q2EQ2DO1Q2HQ2IQ16O1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2OQ2KQ16O1Q2LQ2MQ2MQ2NQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2RQ16Q2Yg00ZCQ16Q2VQ16Q2xQ12O1O2Q2uO3O3S38Q2ZQ2\O4Q2]O7S39O6Q2_Q2MO1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16g00Y`Q16Q2TQ2uO3Q2ZQ2[O4Q2]O7S3:Q2_Q2MO1Q2bO8O8Q2cQ2dpB2123pB2124pB2125pB0126pB0127pB0128p-0Q16Q16Q1SQ1OQ2eQ2yO2Q1PO2S3;Q2gpB1000Q1SQ1Cf1Q1EO2f2O2S3<f4pB1000pB1000pB1126pB1127pB1128Q2ipB2129pB212:pB212;pB212<pB212;pB212=pB212:O2pB012Cf0O1n11212?12@00021112A1112>pB212?pB212@pB012Af0O1Q1{Q31O1Q32Q33Q34Q18Q1YQ35Q2jf1Q36Q1}Q2kQ22Q25Q29Q2:Q2;Q2=Q2>Q2?Q2AQ2<Q2BQ24p-0Q16Q16Q2CQ2DO1Q2EQ2DO1Q2HQ2IQ16O1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ39Q2_Q2MO1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2OQ2KQ16O1Q2LQ2MQ2MQ2NQ3:O6Q2_Q2MO1Q2bO8O8Q2cQ2dpB2123pB2124pB2125pB0126pB0127pB0128p-0Q16Q16Q3;Q3<Q2gpB1000f4pB1000pB1000pB1126pB1127pB1128Q2ipB2129pB212:pB212;pB212<pB212;pB212=pB212:O2pB012Af0O1Q37Q2li2E2n1pB012Ef0O1n11212?12@00021112A1112>pB212?pB212@pB012Cf0O1n10212?12@01021112A1112>pB212?pB212@Q2{Q2mQ2zQ1EQ22Q25Q29Q2:Q2;Q2=Q2>Q2?Q2AQ2<Q2BQ24p-0Q16Q2CQ2DO1Q2EQ2DO1Q2nQ2IQ16O1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2OQ2KQ16O1Q2LQ2MQ2MQ2NQ2oO6Q2_Q2MO1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2pQ2KQ16O1Q2LQ2MQ2MQ2NQ2tQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2TQ2ZQ2uO4Q2]O7S3=O7Q2_Q2MO1Q2pQ2KQ16O1Q2LQ2MQ2MQ2NQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2qQ2rQ38O4Q2]O7Q2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q38Q2ZQ2uO4Q2]O7O7O8O8Q2cQ2dpB2123pB2124pB2125pB0126pB0128p-0Q16Q2vQ2gpB1000Q1Qf2Q1Sf1Q1EO2S3>O2Q1QQ1RQ1IQ1OQ1WQ2yO2S3?O2Q1SQ3?Q1EO2O2pB1000pB1000pB1126pB1128f0Q1RQ1IQ1sO2Q1sf7f;O4pB2129pB212=pB212<pB212DpB212<pB212;pB212=O3O6Q1]g00[gQ1\Q2xQ12O1Q1EQ2;Q2=Q2>Q2?Q2AQ2<Q2CQ2DO1Q2EQ2DO1Q2GQ16O1Q2IQ16O1Q2OQ2KQ16O1Q2LQ2MQ2MQ2NQ2PQ2KQ16O1Q2LQ2MQ2MQ2NQ2QQ16Q2ug00\HQ2qO4Q2]O7O6Q2cQ2dpB2123pB2124pB2125Q1FQ16Q1EQ1IO3Q2gpB1000f0pB2129pB212<pB212DpB212<O4O6pB012>f0O1n10212?12@01021112A1112>pB212?pB212@Q1Ng00\oQ1MQ2;Q2=Q2>Q2?Q2AQ2<Q16Q2CQ2DO1Q2EQ2DO1Q2nQ2IQ16O1Q2JQ2KQ16O1Q2LQ2MQ2MQ2NQ2pQ2KQ16O1Q2LQ2MQ2MQ2NQ2sQ3=O7S3@Q2_Q2MO1Q3@O8Q2cQ2dpB2123pB2124pB2125pB0126Q16Q1QQ1RQ1If0O2Q1Sf0Q1EO2O2Q1QQ2wQ3>O2pB1000pB1126f0Q1Zf4O2pB2129pB212<pB212DpB212<O2O6i2F2HxpB212Fg0075Q14f1O2g00^Mf1O1O6Q1FQ15g00bWf1f0O2Q1GQ14Q1KQ19Q1LQ1;Q1BO2Q2eO2O1O2O3ei2G3immpB012Gi2H1xpB012Ho").
Qed.


Lemma zb_b2z_if : forall b, Z.b2z b = (if b then 1 else 0)%Z.
Proof. intros [|]; reflexivity. Qed.
Lemma zb_b2z_nonzero : forall b, Z.b2z b <> 0%Z <-> b = true.
Proof. intros [|]; cbv; split; congruence. Qed.
Lemma zb_b2z_zero : forall b, Z.b2z b = 0%Z <-> b = false.
Proof. intros [|]; cbv; split; congruence. Qed.
Lemma zb_b2z_eqb0 : forall b, (Z.b2z b =? 0)%Z = negb b.
Proof. intros [|]; reflexivity. Qed.
Lemma zb_b2z_range : forall b, (0 <= Z.b2z b <= 1)%Z.
Proof. intros [|]; cbv; split; congruence. Qed.






Lemma zb_land_mask : forall x k, (0 <= k)%Z -> Z.land x (2^k - 1) = (x mod 2^k)%Z.
Proof. intros. rewrite <- Z.land_ones by lia. unfold Z.ones. rewrite Z.shiftl_1_l. f_equal. Qed.
Lemma zb_land_mask_l : forall x k, (0 <= k)%Z -> Z.land (2^k - 1) x = (x mod 2^k)%Z.
Proof. intros. rewrite Z.land_comm. apply zb_land_mask. assumption. Qed.

Lemma zb_shiftl_mul : forall x k, (0 <= k)%Z -> Z.shiftl x k = (x * 2^k)%Z.
Proof. intros. apply Z.shiftl_mul_pow2. assumption. Qed.
Lemma zb_shiftr_div : forall x k, (0 <= k)%Z -> Z.shiftr x k = (x / 2^k)%Z.
Proof. intros. apply Z.shiftr_div_pow2. assumption. Qed.


Lemma zb_shl_shr : forall x k, (0 <= x)%Z -> (0 < k < 64)%Z ->
  Z.shiftr ((Z.shiftl x k) mod 2^64) k = (x mod 2^(64 - k))%Z.
Proof.
  intros x k Hx Hk. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  replace (2^64)%Z with (2^(64-k) * 2^k)%Z by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.mul_mod_distr_r by lia. apply Z.div_mul. lia.
Qed.

Lemma zb_shr_shl : forall x k, (0 <= x)%Z -> (0 <= k)%Z ->
  Z.shiftl (Z.shiftr x k) k = (x - x mod 2^k)%Z.
Proof.
  intros x k Hx Hk. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod x (2^k) ltac:(lia)). lia.
Qed.

Lemma zb_lor_eq0 : forall a b, (Z.lor a b = 0)%Z <-> (a = 0 /\ b = 0)%Z.
Proof. intros. apply Z.lor_eq_0_iff. Qed.
Lemma zb_lor_eqb0 : forall a b, (0 <= a)%Z -> (0 <= b)%Z -> (Z.lor a b =? 0)%Z = ((a =? 0) && (b =? 0))%Z.
Proof.
  intros a b Ha Hb. apply eq_true_iff_eq. rewrite andb_true_iff, !Z.eqb_eq. apply Z.lor_eq_0_iff.
Qed.
Lemma zb_lxor_eq0 : forall a b, (Z.lxor a b = 0)%Z <-> a = b.
Proof. intros. apply Z.lxor_eq_0_iff. Qed.
Lemma zb_lxor_eqb0 : forall a b, (Z.lxor a b =? 0)%Z = (a =? b)%Z.
Proof.
  intros. apply eq_true_iff_eq. rewrite !Z.eqb_eq. apply Z.lxor_eq_0_iff.
Qed.
Lemma zb_land_lor_distr_l : forall a b m, Z.land (Z.lor a b) m = Z.lor (Z.land a m) (Z.land b m).
Proof. intros. apply Z.land_lor_distr_l. Qed.


Lemma zb_lxor_ones : forall x, (0 <= x < 2^64)%Z -> Z.lxor x 18446744073709551615 = (18446744073709551615 - x)%Z.
Proof.
  intros x Hx. change 18446744073709551615%Z with (Z.ones 64).
  pose proof (Z.add_lnot_diag x).
  assert (E : Z.lxor x (Z.ones 64) = ((Z.lnot x) mod 2^64)%Z).
  { rewrite <- Z.land_ones by lia. apply Z.bits_inj'. intros i Hi.
    rewrite Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases i 64).
    - rewrite Z.ones_spec_low by lia. rewrite xorb_true_r, andb_true_r. reflexivity.
    - rewrite Z.ones_spec_high by lia. rewrite xorb_false_r, andb_false_r.
      destruct (Z.eq_dec x 0) as [->|]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 64%Z; [apply Z.log2_lt_pow2; lia|lia]. }
  rewrite E. unfold Z.ones. rewrite Z.shiftl_1_l. change (Z.pred (2^64)) with (2^64 - 1)%Z.
  replace (Z.lnot x) with (-x - 1)%Z by lia.
  rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Ltac mlia := Z.div_mod_to_equations; lia.






Ltac zb_fold_lits :=
  repeat match goal with
  | |- context [Z.shiftr ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.shiftr a b) in change (Z.shiftr a b) with v
  | |- context [Z.shiftl ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.shiftl a b) in change (Z.shiftl a b) with v
  | |- context [Z.land ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v
  | |- context [Z.lor ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  | |- context [Z.lxor ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.lxor a b) in change (Z.lxor a b) with v
  | |- context [Z.modulo ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.modulo a b) in change (Z.modulo a b) with v
  | |- context [Z.pow ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.pow a b) in change (Z.pow a b) with v
  | |- context [Z.sub ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.sub a b) in change (Z.sub a b) with v
  | |- context [bv_wrap ?n ?z] => is_Zlit_zb z; let v := eval vm_compute in (bv_wrap n z) in
        replace (bv_wrap n z) with v by (vm_compute; reflexivity)
  | |- context [Z_to_bv 64 ?z] => is_Zlit_zb z;      
        lazymatch eval vm_compute in (Z.leb 18446744073709551616 z) with true => idtac end;
        let v := eval vm_compute in (z mod 18446744073709551616)%Z in
        replace (Z_to_bv 64 z) with (Z_to_bv 64 v) by (apply bv_eq; vm_compute; reflexivity)
  end.


Lemma unsigned_lit_land : forall e, bv_unsigned (Z_to_bv 64 e) = Z.land e 18446744073709551615.
Proof. intros. rewrite unsigned_lit_wrap. change 18446744073709551615%Z with (Z.ones 64). symmetry. apply Z.land_ones. lia. Qed.
Lemma Z_to_bv_land64 : forall e, Z_to_bv 64 (Z.land e 18446744073709551615) = Z_to_bv 64 e.
Proof. intros. rewrite <- unsigned_lit_land. apply Z_to_bv_bv_unsigned. Qed.
Lemma zb_shl_shr_land : forall x k, (0 <= x)%Z -> (0 < k < 64)%Z ->
  Z.shiftr (Z.land (Z.shiftl x k) 18446744073709551615) k = Z.land x (2^(64 - k) - 1).
Proof.
  intros x k Hx Hk. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite zb_shl_shr, <- zb_land_mask by lia. reflexivity.
Qed.

Ltac zs_wrap e := rewrite (unsigned_lit_wrap e).
Ltac zs_wrap_in e H := rewrite (unsigned_lit_wrap e) in H.
Ltac zs_idioms :=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])   
  end.
Ltac zs_idioms_in H :=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

Ltac zs_wrap_land e := rewrite (unsigned_lit_land e).
Ltac zs_wrap_land_in e H := rewrite (unsigned_lit_land e) in H.
Ltac zs_idioms_land :=
  match goal with
  | |- context [Z.shiftr (Z.land (Z.shiftl ?x ?k) 18446744073709551615) ?k] =>
      rewrite (zb_shl_shr_land x k) by (first [lia | zrange_nonneg])
  end.
Ltac zs_idioms_land_in H :=
  match type of H with
  | context [Z.shiftr (Z.land (Z.shiftl ?x ?k) 18446744073709551615) ?k] =>
      rewrite (zb_shl_shr_land x k) in H by (first [lia | zrange_nonneg])
  end.


Ltac zsimp :=
  rewrite ?v_sltu_b2z, ?v_slt_b2z, ?v_sltiu_b2z, ?v_slti_b2z;
  cbv delta [zxb];
  zb_fold_lits;
  repeat match goal with
  | |- context [bv_unsigned (Z_to_bv 64 ?e)] =>
      first [ rewrite (inr64_unsigned_lit e) by zrange
            | zs_wrap e ]            
  | |- _ => progress zs_idioms
  end; zb_fold_lits.

Ltac zb_fold_lits_in H :=
  repeat match type of H with
  | context [Z.shiftr ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.shiftr a b) in change (Z.shiftr a b) with v in H
  | context [Z.shiftl ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.shiftl a b) in change (Z.shiftl a b) with v in H
  | context [Z.land ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v in H
  | context [Z.lor ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v in H
  | context [Z.lxor ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.lxor a b) in change (Z.lxor a b) with v in H
  | context [Z.pow ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.pow a b) in change (Z.pow a b) with v in H
  | context [Z.sub ?a ?b] => is_Zlit_zb a; is_Zlit_zb b; let v := eval vm_compute in (Z.sub a b) in change (Z.sub a b) with v in H
  | context [bv_wrap ?n ?z] => is_Zlit_zb z; let v := eval vm_compute in (bv_wrap n z) in
        replace (bv_wrap n z) with v in H by (vm_compute; reflexivity)
  end.

Ltac zsimp_in H :=
  rewrite ?v_sltu_b2z, ?v_slt_b2z, ?v_sltiu_b2z, ?v_slti_b2z in H;
  cbv delta [zxb] in H;
  zb_fold_lits_in H;
  repeat match type of H with
  | context [bv_unsigned (Z_to_bv 64 ?e)] =>
      first [ rewrite (inr64_unsigned_lit e) in H by zrange
            | zs_wrap_in e H ]
  | _ => progress (zs_idioms_in H)
  end; zb_fold_lits_in H.


Ltac decide_tests :=
  repeat match goal with
  | |- context [Z.eqb ?x ?y] =>
      first [ rewrite (proj2 (Z.eqb_eq x y)) by mlia | rewrite (proj2 (Z.eqb_neq x y)) by mlia ]
  | |- context [Z.ltb ?x ?y] =>
      first [ rewrite (proj2 (Z.ltb_lt x y)) by mlia | rewrite (proj2 (Z.ltb_ge x y)) by mlia ]
  | |- context [Z.leb ?x ?y] =>
      first [ rewrite (proj2 (Z.leb_le x y)) by mlia | rewrite (proj2 (Z.leb_gt x y)) by mlia ]
  end; cbn [andb orb negb].


Lemma b2z_word_nez : forall b, negb (bv_eqb (Z_to_bv 64 (Z.b2z b)) (Z_to_bv 64 0)) = b.
Proof. intros [|]; reflexivity. Qed.
Lemma b2z_word_eqz : forall b, bv_eqb (Z_to_bv 64 (Z.b2z b)) (Z_to_bv 64 0) = negb b.
Proof. intros [|]; reflexivity. Qed.


Ltac zr_pose e := let H := fresh "R" in assert (H : inr64 e) by zrange; unfold inr64 in H.


Ltac zb_masks :=
  repeat match goal with
  | |- context [Z.land ?x ?m] =>
      is_Zlit_zb m;
      let k := eval vm_compute in (Z.log2 (m + 1)) in
      let m' := eval vm_compute in (2 ^ k - 1)%Z in
      constr_eq m m';
      let p := eval vm_compute in (2 ^ k)%Z in
      replace (Z.land x m) with (x mod p)%Z by (symmetry; change m with (2^k - 1)%Z; change p with (2^k)%Z; apply zb_land_mask; lia)
  | H : context [Z.land ?x ?m] |- _ =>
      is_Zlit_zb m;
      let k := eval vm_compute in (Z.log2 (m + 1)) in
      let m' := eval vm_compute in (2 ^ k - 1)%Z in
      constr_eq m m';
      let p := eval vm_compute in (2 ^ k)%Z in
      replace (Z.land x m) with (x mod p)%Z in H by (symmetry; change m with (2^k - 1)%Z; change p with (2^k)%Z; apply zb_land_mask; lia)
  end.


Ltac pose_word_ranges :=
  repeat match goal with
  | |- context [bv_unsigned ?x] =>
      lazymatch goal with
      | _ : (0 <= bv_unsigned x < _)%Z |- _ => fail
      | _ => pose proof (zr_word x : (0 <= bv_unsigned x < 2^64)%Z)
      end
  | _ : context [bv_unsigned ?x] |- _ =>
      lazymatch goal with
      | _ : (0 <= bv_unsigned x < _)%Z |- _ => fail
      | _ => pose proof (zr_word x : (0 <= bv_unsigned x < 2^64)%Z)
      end
  end.


Ltac zb_bits_norm :=
  intros;
  rewrite ?Z.land_lor_distr_l in *;
  rewrite ?Z.lor_eq_0_iff in *;
  rewrite ?zb_lxor_eq0 in *;
  zb_masks;
  rewrite ?Z.shiftr_div_pow2 in * by lia;
  zb_fold_lits.

Ltac blia := zb_bits_norm; pose_word_ranges; mlia.


Ltac decide_tests_b :=
  repeat match goal with
  | |- context [Z.eqb ?x ?y] =>
      first [ rewrite (proj2 (Z.eqb_eq x y)) by blia | rewrite (proj2 (Z.eqb_neq x y)) by blia ]
  | |- context [Z.ltb ?x ?y] =>
      first [ rewrite (proj2 (Z.ltb_lt x y)) by blia | rewrite (proj2 (Z.ltb_ge x y)) by blia ]
  | |- context [Z.leb ?x ?y] =>
      first [ rewrite (proj2 (Z.leb_le x y)) by blia | rewrite (proj2 (Z.leb_gt x y)) by blia ]
  end; cbn [andb orb negb].

Lemma zb_negb_eqb0 : forall x, (0 <= x)%Z -> negb (x =? 0)%Z = (0 <? x)%Z.
Proof. intros x Hx. destruct (Z.eqb_spec x 0); destruct (Z.ltb_spec0 0 x); cbn; try reflexivity; exfalso; lia. Qed.


Lemma Z_to_bv_eqm : forall e1 e2, (e1 mod 2^64 = e2 mod 2^64)%Z -> Z_to_bv 64 e1 = Z_to_bv 64 e2.
Proof. intros e1 e2 H. rewrite <- (Z_to_bv_mod64 e1), <- (Z_to_bv_mod64 e2), H. reflexivity. Qed.

Ltac word_eq_tac :=
  first [ exact eq_refl
        | f_equal; lia
        | apply Z_to_bv_eqm; Z.div_mod_to_equations; lia
        | apply bv_eq; rewrite ?Z_to_bv_unsigned; cbn; lia ].
