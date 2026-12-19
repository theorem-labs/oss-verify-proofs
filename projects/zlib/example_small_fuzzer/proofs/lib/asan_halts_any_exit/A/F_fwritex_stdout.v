(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/F_fwritex_stdout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 2 of its 571 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Stdio.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fwritex_stdout () := "I47Corelib4Init9Datatypes4list00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim7zlengthI47Corelib4Init5Logic2eq00C47Corelib4Init9Datatypes3appC47Corelib5Lists7ListDef6firstnC56Stdlib6ZArith6BinInt1Z6to_natC47Corelib5Lists7ListDef5skipnC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes?RelationClasses<eq_SymmetricK47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim4znthC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C47Corelib7Classes9Morphisms?eq_proper_proxyC46Stdlib5Lists4List<firstn_skipnC35stdpp7tactics<f_equal_helpK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init9Datatypes3nat00C47Corelib4Init3Nat3addK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3ltbC47Corelib5Lists7ListDef3nthC47Corelib7Classes9MorphismsNtrans_sym_co_inv_impl_morphismC47Corelib7Classes?RelationClasses?Equivalence_PERC47Corelib7Classes?RelationClasses>eq_equivalenceC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC56Stdlib5Arith8PeanoNat3Nat7add_0_rC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalC47Corelib4Init3Nat3subC46Stdlib5Lists4List<length_skipnC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3subC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr04I47Corelib4Init5Logic5False00C46Stdlib5Lists4List9nth_skipnC46Stdlib5Lists4List;skipn_skipn".
Open Scope Z_scope.

Lemma combine_app1 {A B} : forall (l1 : list A) (l2 : list B) a b,
  length l1 = length l2 -> combine (l1 ++ [a]) (l2 ++ [b]) = combine l1 l2 ++ [(a, b)].
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] a b L; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma after_last_nl_snoc : forall s c,
  after_last_nl (s ++ [c]) = if c =? 10 then zlength s + 1 else after_last_nl s.
Proof.
  intros s c. unfold after_last_nl. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app. cbn [map].
  rewrite combine_app1 by (rewrite length_map, length_seq; reflexivity).
  rewrite fold_left_app. cbn [fold_left fst snd]. unfold zlength. rewrite Nat.add_0_l. destruct (c =? 10); reflexivity.
Qed.

Lemma after_last_nl_nil : after_last_nl [] = 0.
Proof. reflexivity. Qed.

Lemma after_last_nl_app_nonl : forall s t, ~ In 10 t -> after_last_nl (s ++ t) = after_last_nl s.
Proof.
  intros s t. induction t as [|c t IH] using rev_ind; intros NI.
  - rewrite app_nil_r. reflexivity.
  - rewrite app_assoc, after_last_nl_snoc. rewrite in_app_iff in NI. cbn in NI.
    destruct (Z.eqb_spec c 10); [exfalso; apply NI; right; left; lia|]. apply IH. intros H; apply NI; left; exact H.
Qed.

Lemma after_last_nl_found : forall s t, ~ In 10 t -> after_last_nl (s ++ 10 :: t) = zlength s + 1.
Proof.
  intros s t NI. change (s ++ 10 :: t) with (s ++ [10] ++ t). rewrite app_assoc, after_last_nl_app_nonl by exact NI.
  rewrite after_last_nl_snoc. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma after_last_nl_range : forall s, 0 <= after_last_nl s <= zlength s.
Proof.
  induction s as [|c s IH] using rev_ind. { rewrite after_last_nl_nil. unfold zlength. cbn. lia. }
  rewrite after_last_nl_snoc. unfold zlength in *. rewrite length_app. cbn [length]. destruct (c =? 10); lia.
Qed.

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ITree Nodes Decode SysStep SFModel MonadX.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import FX_lib F_printf_iface Printf_stdio_iface F_fwritex_gen.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import R_m2s I_consts F_achk F_fwritex_fit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require F_fwritex.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].

Local Ltac lia_ndx xz := first [ (repeat match goal with H : ?T |- _ => lazymatch T with context [xz] => fail | _ \/ _ => clear H end end); lia | lia ].
Ltac chkr_tr C MU := apply (chkr_munch _ _ _ _ _ C MU); intros xz Hxz; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia_ndx xz.
Ltac ictx_tr C MU WM := apply (ictx_munch _ _ _ C MU WM); intros xz Hxz; cbn [in_rl ICR outside] in Hxz |- *; unfold kHighShadowEnd in *; lia_ndx xz.
Import ITree.Exc.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_to_bytes : forall l, zb l = to_bytes l.
Proof. reflexivity. Qed.

Lemma split_at_znth : forall (cs : list Z) i, 0 <= i < zlength cs ->
  cs = firstn (Z.to_nat i) cs ++ znth cs i :: skipn (Z.to_nat (i + 1)) cs.
Proof.
  ltac2:(KReplay.run1 (kr_t_F_fwritex_stdout ()) [] "p%1p%2p%3p'2g0000S10g000PS11O1Q11g000nS12g001IS13g001eS14f0O2g002CS15f0g002_Q11f1O2O2O2g0048S16Q10Q11O1g004RS17Q11g004oS18Q11g005NS19f1O1f2O3S1:g005nS1;Q11Q19f1O1f2O3S1<O3f2O3g006LQ10Q11O1Q16Q10Q11O1O1S1=g007FQ10Q11O1O1f3Q17Q11Q18Q11Q19f2O1f3O3S1>Q1;Q11Q19f2O1f3O3S1?O3S1@g0086S1AQ10Q11O1Q1=g008aS1BQ10Q11O1O1Q1@f3f0O6Q17Q11Q1>g009PS1CQ11g00:0S1Df3f2O2S1EQ1;Q11Q19g00;FS1Ff2g00;cS1Gg00<AS1HO1O2S1IO1S1Jf3O3O3O3S1KQ1Kg00<fS1LQ10Q11O1Q1KO2O9i205lemmapB0120g00=RQ11Q19f1O1f2O3g00>3Q10Q11O1Q10Q11O1Q17Q11Q1:O2S1MQ1MQ1<Q1CQ11Q1Df2f1O2Q1;Q11Q19Q1Ff1Q1GQ1HO1O2S1NO1S1Of2O3O3g00>PS1PQ10Q11O1Q10Q11O1pB1000Q1MO2g00>jQ16g00?US1Qg00@4S1Rg00@KS1Sg00@jS1TO1Q19f1O1O2S1UQ1OO3S1VQ16Q11Q1FQ1GQ1HO1g00AIS1WQ14f1O2S1XO2S1YQ1WQ14Q1NO2S1ZO3g00AfS1[Q1QQ11Q16Q1QO1g00BKS1\Q16Q11O1Q1QQ1Qg00BkQ16Q11Q1\f1O1Q1\f0O1O3Q16Q1Qf1f0O3g00CHf1f0O2O3i211ypB0121i221xpB0122S1]Q1UQ1Yg00CkS1^Q1QQ1QQ1QQ11Q11Q11g00DQS1_Q1\Q1\Q1\Q1Fg00E1Q1SQ1TO1Q1GQ1HO1Q1PQ11Q1GQ1HO1O2Q19f1O1Q1Xg00ETS1`Q11Q1QQ11Q11Q19Q11f0pB0122Q1\Q11Q1WQ14f0O2pB0122S1ag00F9S1bf1f1Q1PQ11f1O2O<OBQ1OQ1ZQ1`Q11Q1QQ11Q11Q19Q11f0pB0122Q1\Q1aQ1bQ1NQ1NQ1PQ11Q1NO2O<O<g00FfS1cg00GKS1dQ11f2O2S1eO1Q13Q14Q1\Q1eO1O2g00GkS1fQ14Q1IO2g00HMS1gQ12Q15Q14Q1IO2Q16Q11Q1WQ14Q1IO2S1hQ1IO3O2Q12Q13Q1IQ14O2Q16Q11Q1hQ14O3O2O2Q1WQ14Q1Ff3Q1GQ1HO1O2S1iO2Q11Q1fQ14f4O2Q1gQ12Q15Q14f4O2Q16Q11Q1WQ14f4O2S1jf4O3O2Q12Q13f4Q14O2Q16Q11Q1jQ14O3O2O2Q1WQ14f5O2Q11p-0p-0p-0Q11Q11Q11Q1Cg00HgS1kg00ISS1lg00J?S1mQ11g00JhS1nQ11Q1SQ1SQ1SQ1SQ1SQ1TO1O1S1oO1S1pO1S1qO1O2S1rQ1mQ11g00KQS1sQ11g00L:Q11g00L[Q1HO1O2S1tQ1nQ11Q1qO2S1uO3S1vQ1mQ11Q1nQ11Q1oO2S1wQ1nQ11Q1TO2S1xO3O3S1yO3g00M9S1zO2Q1CQ1kQ1lQ1mQ11Q1uQ1mQ11Q1nQ11Q1SQ1TO1O2S1{Q1mQ11Q1sQ11Q1tQ1wO3Q1xO3S1|O3O3Q1zO2Q1CQ1kQ1lQ1mQ11Q1uQ1|O3Q1zO2Q1CQ1kQ1lQ1yQ1zO2g00MeS1}Q1kO1O3O3O3O3Q10Q1kO1g00NES1~Q11g00NcS20Q11f2O2f1Q20Q11f3O2S21O4g00OAS22Q11O1g00O_S23g00PCS24Q11O1g00PnS25g00QMS26Q26g00QmS27g00RMS28Q24Q11O1Q25Q26Q26Q27g00S1S29Q24Q11O1Q25Q26Q26Q27g00SUS2:Q24Q11O1Q25Q26Q26Q27f5O6g00T9S2;Q24Q11O1Q25Q26Q26Q27g00T]S2<Q11g00UHS2=Q11Q1HO2S2>g00UkS2?Q2=Q11g00VRQ1HO1O2S2@O4g00W7S2AO7O7Q29Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2@g00WWS2Bg00X>S2CQ11Q14O2S2DO4Q2AO7Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2>Q2?Q2DO4Q2AO7O7O7g00XaS2EQ26O1Q23Q24Q11O1Q25Q26Q26Q27Q28Q24Q11O1Q25Q26Q26Q27Q29Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2Dg00YCS2Fg00YjS2GQ11Q2@Q2CQ11Q1GQ1HO1O2S2HO3S2IO4Q2AO7Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2=Q11g00ZMS2JQ1HO1O2S2KQ2?Q2IO4Q2AO7O7Q29Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2IQ2BQ2DO4Q2AO7Q2:Q24Q11O1Q25Q26Q26Q27f6O6S2LO7O7Q2EQ26O1Q23Q24Q11O1Q25Q26Q26Q27Q29Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2DQ2BQ2@O4Q2AO7Q2:Q24Q11O1Q25Q26Q26Q27f7O6S2MO7Q2EQ26O1Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2GQ11Q2HQ2>O3Q2?Q2KO4Q2AO7O8O8O8g00[2Q24Q11O1Q27O2S2Ng00[Tf0f2Q1Pg00\FS2Og00\fS2PO2Q16Q2Og00]Ff0f2O2Q2PO3dg00^2Q11Q14f1O3O4S2Qi234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127i284__x3pB0128i294__p1pB0129i2:4__p2pB012:i2;4__p3pB012;p-0p-0p-0Q11Q11Q11Q1gQ12f3Q16Q11f0f2O3O2Q12Q13f2Q14O2Q16Q11f0Q14O3O2O2Q1gQ12Q15Q14Q1iO2Q16Q11f2Q1iO3O2Q12Q13Q1iQ14O2f5O2O2Q12Q13Q14f4O2S2Rf7O2Q16Q11Q1FQ1GQ1HO1f3O2f4O3pB1000pB1000pB1000pB1126pB1127pB1128pB1129pB112:pB112;f0Q15f7Q1\Q1dQ11f8O2O1O2Q16Q11f3Q14O3Q15Q14f7O2f7f3f1f2f4f6O9i2<7__arithpB212<i2=2z1pB212=i2>2H1pB212>i2?2z0pB212?i2@2H0pB212@i2A4cstrpB212AO4Q1Vg00^QS2SQ1QQ1RQ1SQ1TO1Q19f2O1O2S2TQ1QQ16Q10Q11O1Q1;Q11Q19f3O1f4O3S2UQ1CQ11Q1Df4f3O2S2VQ1;Q11f0f4O3O3O3i2B1npB012BQ2SQ10Q11O1Q1;Q11Q1SQ1TO1Q1?O3S2WQ10Q11O1Q16Q10Q11O1Q2UQ1CQ11Q2Vf0O3O3i2C1lpB012Cg00^mf2Q14O2g00_OS2XQ15f2Q14O2Q13Q14f2O2g00`3S2Yf2Q14O2O3Q2Yf3Q14O2Q2OQ2XQ15f4Q14O2Q2RQ16Q10Q11O1Q1;Q11Q19f6O1f7O3S2ZQ1CQ11Q2OQ11f1Q14g00`PS2[Q11Q19f6O1f7Q14O4n0100000020000Q1;Q11Q1SQ1TO1Q2ZO3O3O3f1Q15f5Q14O2Q1cQ1dQ11f7O2S2\O1Q13Q14Q1\Q2\O1O2p-0p-0Q11Q1}Q1kO1Q10Q1kO1Q20Q11f1O2Q22Q11O1Q23Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2>Q2FQ2DO4Q2AO7Q2EQ26O1Q23Q24Q11O1Q25Q26Q26Q27Q29Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2DQ2BQ2>O4Q2AO7S2]Q2:Q24Q11O1Q25Q26Q26Q27f3O6O7Q2EQ26O1Q2:Q24Q11O1Q25Q26Q26Q27f4O6O8O8Q2NQ2QpB2123pB2124pB2125pB0126pB0129pB012:p-0p-0Q11Q15f0Q14O2Q12Q13Q14f1O2f2O2f4pB1000pB1000pB1126pB1129pB112:f0Q16Q10Q11O1Q1;Q11Q19f8O1f9O3S2^Q1CQ11Q14Q1;Q11Q1SQ1TO1Q2^O3O3O3Q15f8Q1\Q1dQ11f9O2O1O2f8f2f7O5pB212<pB212Ai2D1HpB012Df0O1Q13Q14f5O2Q16Q1QQ1_Q19f6O1Q1TO2Q19f6O1O3g00`lQ10Q11O1Q1=g00agQ10Q11O1Q1=g00bYQ10Q11O1O1O3Q1;Q11Q19f7O1f8O3S2_Q1CQ11Q2[Q11Q19f7O1f8Q14O4S2`Q1;Q11Q1SQ1TO1Q2_O3S2aO3Q1CQ11Q2[Q11Q1_Q19f7O1Q1TO2S2bf8Q14O4S2cQ2aO3g00cJS2dQ11Q10Q11O1Q10Q11O1pB112CS2ei2E1apB112ES2fg00d7S2gQ11Q2eQ16Q11O1Q2gQ10Q11O1Q10Q11O1Q1=Q1=O4S2hO4S2ig00d^S2jQ2fQ2ig00eTS2kQ11Q2eQ2hQ2kQ10Q11O1Q10Q11O1Q1=g00fKS2lQ10Q11O1O1O4O4O3Q1CQ11O1Q2`Q2cQ2dQ1QQ10Q11O1Q11Q11i2F7defaultpB112FpB112CS2mpB112BS2nQ2gQ1QQ2mQ16Q1QO1Q2gQ10Q11O1Q11Q11pB112FQ1=Q2gQ11Q11Q16Q11O1Q16Q11O1O4S2oO4S2pO4S2qQ2jQ2nQ2qQ2kQ1QQ2mQ2pQ2kQ10Q11O1Q11Q11pB112FQ2oQ2kQ11Q11Q16Q11O1Q2lQ11O1O4O4O4O3Q2[Q11O1Q19f7O1Q2bQ1AQ1QQ16Q1QO1Q1BQ1QO1Q2bQ19f7O1f0O6f8f8Q1LQ10Q11O1f8O2Q14Q14Q1LQ11Q14O2O=Q2aQ2aQ1LQ10Q11O1Q2aO2O:O7pB0120g00g:Q19f6O1O1Q2SQ11Q2[Q11Q1TQ2ZQ14O4Q11Q16Q10Q11O1Q2_Q1CQ11f0Q2aO3O3i2G1zpB012GQ2ZQ10Q11O1Q1PQ10Q11O1f0O2Q16Q10Q11O1Q2_f0O3Q10Q11Q16Q10Q11O1Q1;Q11Q19f9O1f:O3S2rf0O3Q16Q10Q11O1f1Q1CQ11Q2[Q11Q1Tf1Q14O4Q1;Q11Q1SQ1TO1f1O3O3O3i2H1EpB112Hf1Q16Q10Q11O1Q2^Q1}Q11O1O3g00g^Q16Q10Q11O1Q1}Q11O1Q1CQ11Q2[Q11Q1TQ1}Q11O1Q14O4Q1;Q11Q1SQ1TO1Q1}Q11O1O3O3O3g00h=Q10Q11O1Q1QQ1dQ11O1Q2rQ1}Q11O1f0O6Q16Q1QQ1dQ11Q2rO2Q1dQ11Q1}Q11O1O2S2sO3Q2SQ1QQ1dQ11Q1;Q11Q19f:O1f;O3O2Q1QQ16Q1Qf0Q2sO3pB012Bf0g00hZS2tQ1dQ11f;O2Q19f:O1O2S2ug00i1Q11Q19f:O1f;O3O6Q16Q1QQ2uQ2sO3g00iRQ16Q1QQ2tQ1dQ11f<O2S2vQ19f;O1O2S2wQ1TO3Q16Q11Q1WQ14g00j9S2xQ1\Q2vO1S2yQ1WQ14f;O2O2O2Q14O3S2zQ1[Q1QQ11Q16Q1QO1Q1\Q16Q11O1Q1]Q2wQ11Q11Q1WQ14Q2xf1f0O2O2i2I1mpB012IpB012BS2{Q2yQ1af;O1S2|O2Q1^Q1QQ1QQ1QQ11Q11Q11g00jVQ1\Q1\Q1\Q2{g00k6Q2vQ2yQ1PQ11Q2yO2Q19f;O1Q2|Q1`Q11Q1QQ11Q11Q19Q11f0pB0122Q1\Q1aQ1bf;f;Q1PQ11f;O2O<OBQ1TQ14Q1PQ11Q14O2O<f0O4Q2zQ1cQ1dQ11f=O2S2}O1Q13Q14Q1\Q2}O1O2Q1fQ14f=O2Q1gQ12Q15Q14f=O2Q16Q11Q1WQ14f=O2S2~f=O3O2Q12Q13f=Q14O2Q16Q11Q2~Q14O3O2O2Q1WQ14f>O2Q11Q1fQ14Q2xQ1\Q1dQ11f@O2O1f0O2S30O2Q1gQ12Q15Q14Q30O2Q16Q11Q1WQ14Q30O2S31Q30O3O2Q12Q13Q30Q14O2Q16Q11Q31Q14O3O2O2Q1WQ14Q2xQ1\Q1dQ11fAO2O1f1O2O2Q11p-0p-0p-0p-0p-0Q11Q11Q11Q11Q1CQ1kQ1lQ1mQ11Q1uQ1mQ11Q1nQ11Q1pO2S32Q1mQ11Q1{Q1xO3O3O3Q1zO2Q1CQ1kQ1lQ1mQ11Q1uQ1mQ11Q32Q1xO3O3Q1zO2Q1CQ1kQ1lQ1mQ11Q1rQ1mQ11Q1vQ1wO3O3Q1zO2S33Q1CQ1kQ33Q1}Q1kO1O3O3O3O3Q10Q1kO1Q1~Q11Q1~Q11Q20Q11f4O2f2g00k]Q11O1O4f1Q21O4Q22Q11O1Q23Q24Q11O1Q25Q26Q26Q27Q28Q24Q11O1Q25Q26Q26Q27Q29Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2DQ2Fg00l;Q11Q2KQ2=Q11Q2JQ2JQ1HO1O1O2S34O3S35O4Q2AO7Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2@Q2?Q35O4Q2AO7O7Q29Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q35Q2BQ2DO4Q2AO7Q2LO7O7Q2EQ26O1Q23Q24Q11O1Q25Q26Q26Q27Q28Q24Q11O1Q25Q26Q26Q27Q29Q24Q11O1Q25Q26Q26Q27Q2MQ2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q34Q2?Q2>O4Q2AO7O7Q29Q24Q11O1Q25Q26Q26Q27Q2:Q24Q11O1Q25Q26Q26Q27f8O6Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q34Q2?Q2DO4Q2AO7O7O7Q2EQ26O1Q23Q24Q11O1Q25Q26Q26Q27Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2@Q2?Q2DO4Q2AO7Q2EQ26O1Q23Q24Q11O1Q25Q26Q26Q27Q2]Q2EQ26O1Q23Q24Q11O1Q25Q26Q26Q27Q29Q24Q11O1Q25Q26Q26Q27Q2:Q24Q11O1Q25Q26Q26Q27f9O6Q2;Q24Q11O1Q25Q26Q26Q27Q2<Q11Q2>Q2FQ2KO4Q2AO7O7Q2EQ26O1Q2:Q24Q11O1Q25Q26Q26Q27f:O6O8O8O8O8O8Q2NQ2QpB2123pB2124pB2125pB0126pB0127pB0128i2J4__x4pB012JpB0129pB012:pB012;i2K4__p4pB012Ki2L4__p5pB012Lp-0p-0p-0p-0p-0Q11Q11Q11Q11Q1gQ12Q15Q14Q2xf1f3O2S36O2Q16Q11f2Q36O3O2Q12Q13Q36Q14O2f4O2O2Q1gQ12f6Q16Q11f4f1O3O2Q12f7Q16Q11f4Q14O3S37O2O2Q37Q13Q14f3O2Q12f;Q15f4f5O2O2f=pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB1129pB112:pB112;pB112KpB112Lf0g00l^Q13Q14fBO2Q13fBQ14O2Q15Q14fBO2Q16Q11f1Q14O3f3f1Q1\Q1dQ11fCO2O1fBf2f4f6f<fAO>pB212<pB212=pB212>pB212?pB212@pB212Ai2M2E0pB212MpB212HpB212HO2pB012HQ11Q10Q11O1Q16Q10Q11O1Q1;Q11Q19f<O1f=O3Q1CQ11f1f0O3O3Q1PQ10Q11O1Q1CQ11Q2[Q11Q1TQ1CQ11f2f1O3S38Q14O4Q1;Q11Q1SQ1TO1Q38O3O3O2pB012Hi2N4restpB012Ni2O1cpB012Of1f0O2n10112C0002012012G12Cf0O1pB212HpB212CQ2[Q11Q1RQ19f6O1Q1TO2f7Q14O4g00m;Q11Q19f6O1f7Q1TQ14O5O6O2pB012Df0O1i2P1bn200212P00000021100011000i2Q2b0pB212QpB212PQ16Q10Q11O1Q1?Q1CQ11Q1EQ2WO3O3eQ1;Q11Q2Tf3O3g00mYQ11Q1SQ1TO1Q19f2O1f3O4O6Q1Jf0O6pB212DO8O2i2R2HipB012Ri2S1ipB012Si2T2cspB012To").
Qed.

Lemma unsigned_lit8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.

Section Scan.
  Variables (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at asegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xb0908) fc None m (seg_rom asegs).

  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evt asegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xb0920) fc None m (seg_rom asegs)).

  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evt asegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xb0944) fc None m (seg_rom asegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evt asegs POST (scan_st k a3).
  Proof.
    induction n as [|n IH]; intros k a3 Hn Hk NI; [lia|].
    unfold scan_st.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS. unfold zlength in LEN.
    assert (RD : ov_read_bytes asegs m (wa (S + (l - 1 - k))) 1 = Some [Z_to_bv 8 (znth bs (l - 1 - k))]).
    { rewrite (bytes_at_read asegs m S (zb bs) (l - 1 - k) 1 SRC) by (rewrite ?zb_length; lia).
      f_equal. unfold zb. rewrite skipn_map, firstn_map. unfold znth.
      destruct (Z.ltb_spec (l - 1 - k) 0); [lia|].
      destruct (skipn (Z.to_nat (l - 1 - k)) bs) as [|c rest] eqn:E.
      - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
      - cbn [firstn map]. f_equal. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat (l - 1 - k))), <- (nth_skipn _ bs 0 0%Z), E. reflexivity. }
    pose proof (proj1 (List.Forall_forall _ _) BYT) as BYT'.
    assert (CR : 0 <= znth bs (l - 1 - k) < 256).
    { unfold znth. destruct (Z.ltb_spec (l - 1 - k) 0); [lia|]. apply BYT'. apply nth_In. lia. }
    pose proof (split_at_znth bs (l - 1 - k) ltac:(unfold zlength; lia)) as SPL.
    replace (l - 1 - k + 1) with (l - k) in SPL by lia.
    step.
    replace (Z_to_bv 64 (S + l + (-1 - k)) : word) with (wa (S + (l - 1 - k))) by (unfold wa; f_equal; lia).
    step.
    unfold zxb. rewrite (unsigned_lit8 _ CR).
    step. if_cases Hnl; zify_cond Hnl.
    -   apply FD; [lia|].
      rewrite Hnl in SPL. rewrite SPL at 1. rewrite after_last_nl_found by exact NI.
      unfold zlength. rewrite length_firstn. lia.
    - step. step. step.
      if_cases Hend; zify_cond Hend.
      +
        replace (Z_to_bv 64 (-1 - k + -1) : word) with (Z_to_bv 64 (-1 - (k + 1)) : word) by (f_equal; lia).
        apply (IH (k + 1)).
        { clear - Hn. lia. }
        { clear - Hk Hend. lia. }
        { replace (Z.to_nat (l - (k + 1))) with (Z.to_nat (l - 1 - k)) by (clear - Hk; lia).
          rewrite SPL at 1. rewrite skipn_app. rewrite skipn_firstn_comm, Nat.sub_diag, firstn_O, length_firstn.
          replace (Z.to_nat (l - 1 - k) - Nat.min (Z.to_nat (l - 1 - k)) (length bs))%nat with 0%nat by (clear - Hk LEN; lia).
          cbn [skipn app]. intros [H|H]; [clear - H Hnl; lia| exact (NI H)]. }
      +
        replace (Z_to_bv 64 (-1 - k + -1) : word) with (Z_to_bv 64 (-1 - l) : word) by (f_equal; clear - Hend; lia).
        replace (Z_to_bv 64 (k + 1) : word) with (Z_to_bv 64 l : word) by (f_equal; exact Hend).
        apply NF.
        rewrite <- (app_nil_l bs). rewrite after_last_nl_app_nonl; [reflexivity|].
        rewrite SPL at 1. replace (Z.to_nat (l - 1 - k)) with 0%nat by (clear - Hend Hk; lia). cbn [firstn app].
        intros [H|H]; [clear - H Hnl; lia | exact (NI H)].
  Qed.
End Scan.

Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof.
  intros e k. apply ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells asegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at asegs m A p.
Proof.
  intros m A n bb p H E.
  pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite <- E. rewrite <- (firstn_skipn (length p) bb) in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.

Theorem fwritex_stdout_proof : rip_stmt ->
  (forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
     (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
     stdout_writefn_stmt get_so set_so) ->
  fwritex_stdout_stmt.
Proof.
  intros RIP stdout_writefn_spec.
  unfold fwritex_stdout_stmt, out_stmt. intros St get_so set_so GS SS. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3 HSH IC CHS CHB.
  destruct SINK as (ACT & flags & mode & tail & bufbytes & FC & FL104 & BUF & BUFP & BUFL).
  unfold OUT_DEPTH, GLOBALS_TOP, STDOUT_BUFSIZ in *.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  remember (get_so st) as so eqn:ESO.
  set (buf := so_buf so) in *.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
  assert (LBB : length bufbytes = 1024%nat) by (destruct BUF as [[WF _] _]; cbn in WF; exact (proj1 WF)).
  assert (LTB : length (to_bytes buf) = length buf) by (unfold to_bytes; apply length_map).
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec i 6) as [->|NE].
    - pose proof (f_equal (fun z => Z.testbit z 6) FL104) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
      change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 104 6) with true in T. exact T.
    - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
      destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }
  assert (BUFB : bytes_at asegs m RSTDOUT_BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
  unfold zlength in *. unfold file_cells in FC.

  unfold OUT_stdout. destruct (Z.ltb_spec0 OUT_MAX (zlength bs)) as [BIG|SMALL]; [apply implM_unr|]. unfold OUT_MAX, zlength in SMALL.
  unfold stdout_fwritex, stdout_towrite.
  apply (implM_updso asegs get_so set_so). rewrite <- ESO, ACT.
  apply (implM_rdso asegs get_so). rewrite GS.
  set (st1 := set_so so st).
  assert (ESO1 : get_so st1 = so) by (unfold st1; apply GS).
  change (so_buf so) with buf. unfold STDOUT_BUFSIZ. cbv beta. unfold zlength.
  destruct (1024 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
  -
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
    eapply implM_evt.
    { eapply fwx_nofit with (lo := lo); [exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | lia | lia
        | destruct (so_first so); lia | destruct (so_first so); reflexivity | exact ST | lia | lia | exact MI | lia]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call asegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then 723700 else 721136) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    eapply implM_mono.
    { eapply (stdout_writefn_spec St get_so set_so GS SS) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | rewrite <- zb_to_bytes; exact SRC
        | reflexivity | reflexivity | reflexivity
        | exact ST1 | unfold STDOUT_WRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT | exact GUARD] | exact MI1
        | unfold zlength; lia | lia | unfold zlength; lia
        | right; unfold zlength; lia
        | right; unfold zlength; split; lia ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESO1 in FC2 |- *.
    pose proof (rw_cells_transport asegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport asegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post, SR. do 16 eexists. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia_nd.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    {
      unfold SINK_stdout. rewrite GS. split; [reflexivity|].
      exists flags, mode, tail, bufbytes.
      split; [unfold stdout_cells, wfn_of, lbf_of in FC2; cbn [so_after so_buf so_first so_lbf_nl] in FC2; exact FC2|].
      split; [exact FL104|]. split; [exact BUF2|]. split; [reflexivity|]. unfold zlength; cbn; lia. }
    split; [exact SSP2 | exact SRC2].
  - pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.

    pose proof BUF as BUF0.
    apply (rw_cells_split_CB asegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (F_fwritex.rw_cells_app asegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: {
      apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evt_mono.
      { eapply (fwx_fit_plain RIP ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | try lia .. ].
        all: first [exact ST | exact MI | exact IC | exact CHS | (apply (chkr_sub m RSTDOUT_BUF 1024 _ _ CHB); lia)]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : ro_cells asegs m2 769920 [C8 (Z_to_bv 64 6386456)]).
      { eapply (ro_cells_transport asegs _ m m2); [exact GOT | exact MU2 | cbn; lia]. }
      assert (GUARD2 : ro_cells asegs m2 6386456 [C8 canary]).
      { eapply (ro_cells_transport asegs _ m m2); [exact GUARD | exact MU2 | cbn; lia]. }
      assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport asegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }

    pose proof (after_last_nl_range bs) as IR. unfold zlength in IR.
    pose proof BUFa as BUFam. change (rw_cells asegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)]) with (boxed (rw_cells asegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)])) in BUFam.
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: {
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implM_retb. apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
      pose proof (wmono_refl asegs m) as WM.
      rewrite EA0.
      carve_frame 64%nat ST.
      zidle_begin sp 64%Z MUz WMz.
      do 8 step.
      zidle_end MUz WMz.
      do 5 step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      do 3 step.
      if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
      do 3 step.
      if_cases Hl; zify_cond Hl.
      1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
      step. if_cases Hz; zify_cond Hz.
      1:{
        eapply evt_mono.
        { eapply (fwx_tail RIP) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m);
            [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
            | clear - LO GLO; lia | exact SPHI | exact MU | exact WM | exact MI
            | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ].
          all: first [ exact HSH | chkr_tr CHS MU | ictx_tr IC MU WM
                     | (eapply chkr_munch; [eapply (chkr_sub m RSTDOUT_BUF 1024); [exact CHB | lia | lia | lia] | exact MU
                                           | intros xz Hxz; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia_ndx xz]) ]. }
        cbv beta. intros ms' PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
        unfold out_post, SR. do 16 eexists.
        split. { reflexivity. }
        split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
        split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
        destruct SSP0 as [GOTm GUARDm]. unfold got_ssp, ssp_guard in GOTm, GUARDm.
        assert (GOT2 : ro_cells asegs m2 769920 [C8 (Z_to_bv 64 6386456)]).
        { eapply (ro_cells_transport asegs _ m m2); [exact GOTm | exact MU2 | cbn; lia]. }
        assert (GUARD2 : ro_cells asegs m2 6386456 [C8 canary]).
        { eapply (ro_cells_transport asegs _ m m2); [exact GUARDm | exact MU2 | cbn; lia]. }
        assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport asegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        {
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
              cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
            apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
            rewrite LSB in J |- *.
            replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
          split.
          { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
            rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
          change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ Hz. lia. }
        split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }

      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      2:{ intros k a3x Hk Hanl. exfalso. clear - Hk Hanl CI'. lia. }
      cbv beta. intros a3x _.
      step. step.
      eapply evt_mono.
      { eapply (fwx_tail RIP) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m);
          [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
          | clear - LO GLO; lia | exact SPHI | exact MU | exact WM | exact MI
          | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ].
        all: first [ exact HSH | chkr_tr CHS MU | ictx_tr IC MU WM
                   | (eapply chkr_munch; [eapply (chkr_sub m RSTDOUT_BUF 1024); [exact CHB | lia | lia | lia] | exact MU
                                         | intros xz Hxz; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia_ndx xz]) ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      destruct SSP0 as [GOTm GUARDm]. unfold got_ssp, ssp_guard in GOTm, GUARDm.
      assert (GOT2 : ro_cells asegs m2 769920 [C8 (Z_to_bv 64 6386456)]).
      { eapply (ro_cells_transport asegs _ m m2); [exact GOTm | exact MU2 | cbn; lia]. }
      assert (GUARD2 : ro_cells asegs m2 6386456 [C8 canary]).
      { eapply (ro_cells_transport asegs _ m m2); [exact GUARDm | exact MU2 | cbn; lia]. }
      assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport asegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }

    pose proof (proj1 (Z.ltb_lt _ _) CI) as CI'.
    set (i := after_last_nl bs) in *.
    eapply (implM_evt asegs) with (P := fun ms1 => exists (k : Z) (a3x : word) (j8 : list byte) (m1 : mem),
        0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
        ms1 = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xb0944) fc None m1 (seg_rom asegs) /\
        rw_cells asegs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\
        munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\
        stk asegs m1 lo (bv_unsigned sp + -64)).
    { pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
      pose proof (wmono_refl asegs m) as WM.
      rewrite EA0.
      carve_frame 64%nat ST.
      zidle_begin sp 64%Z MUz WMz.
      do 8 step.
      zidle_end MUz WMz.
      do 5 step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      do 3 step.
      if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
      do 3 step.
      if_cases Hl; zify_cond Hl.
      1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
      step. if_cases Hz; zify_cond Hz.
      1:{ exfalso. clear - Hz CI' IR. lia. }
      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      1:{ intros a3x Hanl. exfalso. clear - Hanl CI'. subst i. lia. }
      cbv beta. intros k a3x Hk Hanl.
      apply evt_done. exists k, a3x. eexists. exists m0.
      split; [exact Hk|]. split; [subst i; exact Hanl|]. split; [reflexivity|].
      split; [exact FR|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. exact ST. }
    intros ms1 (k & a3x & j8 & m1 & Hk & Hik & -> & FR1 & MU1 & WM1 & MI1 & ST1).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    transport_after_call asegs m m1 MU1 WM1.
    eapply (implM_evt asegs). 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then 723700 else 721136) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at asegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
    { rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in SRC. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRC)). }
    apply evt_done.
    eapply implM_bind.
    { eapply (stdout_writefn_spec St get_so set_so GS SS) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1, LBF; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | exact SRCa
        | reflexivity | reflexivity | reflexivity
        | rewrite ESP; exact ST1 | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | unfold GLOBALS_TOP; exact GLO
        | split; [exact GOT | exact GUARD] | exact MI1
        | clear - LFI BSL Hk SMALL; lia | cbn in RA0; clear - RA0; lia | clear - LFI BS Hk; lia
        | right; lia
        | right; rewrite ESP; clear - LFI Hk SEPS1 SEPS2; split; lia ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESP in MU2, ST2. rewrite ESO1 in FC2 |- *.
    apply implM_upd. cbv beta. rewrite GS. unfold st1. rewrite !SS. cbn [so_active so_buf so_lbf_nl so_first so_after].
    assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport asegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells asegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport asegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at asegs m2 S (zb bs)).
    { eapply (bytes_at_transport asegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 723292) by (cbn; lia).
    step. if_cases Hn; zify_cond Hn. 1:{ exfalso. clear - Hn. lia. }
    step. step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (S + Z.of_nat (length bs)) k).
    set (S2 := (S + Z.of_nat (length bs) - k) mod 2^64).
    replace (Z_to_bv 64 (S + Z.of_nat (length bs) - k) : word) with (Z_to_bv 64 S2 : word) by (subst S2; apply ZBridge.Z_to_bv_mod64).
    assert (HS2 : 0 <= S2 < 2^64) by (subst S2; apply Z.mod_pos_bound; reflexivity).
    assert (HS2c : S2 = S + Z.of_nat (length bs) - k \/ (S2 = 0 /\ k = 0 /\ S + Z.of_nat (length bs) = 2^64)).
    { subst S2. cbn in RA0. destruct (Z.eq_dec (S + Z.of_nat (length bs) - k) (2^64)) as [E|E].
      - right. rewrite E. rewrite Z_mod_same_full. clear - E Hk BS RA0. lia.
      - left. rewrite Z.mod_small; [clear; lia|]. clear - BS Hk E RA0. lia. }
    assert (SRCk : bytes_at asegs m2 S2 (zb (skipn (Z.to_nat i) bs))).
    { destruct (Z.eq_dec k 0) as [K0|K0].
      - replace (skipn (Z.to_nat i) bs) with (@nil Z) by (symmetry; apply skipn_all2; clear - Hik K0 IR; lia).
        apply bytes_at_nil. clear - HS2; lia.
      - destruct HS2c as [E|[_ [E _]]]; [| exfalso; exact (K0 E)]. rewrite E.
        pose proof SRC2 as X. rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in X.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X]. rewrite zb_length, length_firstn in X.
        replace (S + Z.of_nat (length bs) - k) with (S + Z.of_nat (Nat.min (Z.to_nat i) (length bs))) by (clear - Hik Hk IR; lia). exact X. }
    eapply evt_mono.
    assert (CHS2 : chkr m2 S2 k).
    { assert (CS1 : chkr m1 S (Z.of_nat (length bs))) by chkr_tr CHS MU1.
      assert (CS2 : chkr m2 S (Z.of_nat (length bs))) by chkr_tr CS1 MU2.
      destruct HS2c as [E|[E1 [E2 E3]]].
      - apply (chkr_sub m2 S (Z.of_nat (length bs)) _ _ CS2); clear - E Hk; lia.
      - exfalso. pose proof (chkr_bound m S _ CHS) as (_ & XB). unfold kHighMemEnd in XB. clear - XB E3. lia. }
    assert (CHB2 : chkr m2 RSTDOUT_BUF (Z.of_nat 1024)).
    { assert (CB1 : chkr m1 RSTDOUT_BUF 1024) by chkr_tr CHB MU1. chkr_tr CB1 MU2. }
    assert (IC2 : ictx m2).
    { assert (IC1 : ictx m1) by ictx_tr IC MU1 WM1. ictx_tr IC1 MU2 WM2. }
    { eapply (fwx_tail RIP) with (lo := lo) (cap := 1024%nat) (src := zb (skipn (Z.to_nat i) bs)) (m0 := m2) (S := S2);
        [ exact FR2 | exact FC2 | exact BUF2
        | rewrite zb_length, length_skipn; clear - CMP' LZ; lia
        | exact SRCk
        | rewrite zb_length, length_skipn; clear - Hik Hk IR; lia
        | exact ST2
        | clear - LO GLO; lia | exact SPHI | apply munch_refl | apply wmono_refl | exact MI2
        | try (cbn in RA0; clear - RA0 HS2 HS2c LFI Hik Hk IR LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ].
      all: first [exact HSH | exact CHS2 | exact CHB2 | exact IC2]. }
    cbv beta. intros ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 & -> & MU3 & WM3 & MI3 & ST3 & FC3 & DST3 & SRC3).
    unfold out_post, SR. do 16 eexists.
    split. { reflexivity. }
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia_nd.
             - apply (munch_trans _ m1 m2 m3).
               + eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd.
               + eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    assert (SRC3f : bytes_at asegs m3 S (zb bs)).
    { eapply (bytes_at_transport asegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : ro_cells asegs m3 769920 [C8 (Z_to_bv 64 6386456)]).
    { eapply (ro_cells_transport asegs _ m2 m3); [exact GOT2 | exact MU3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : ro_cells asegs m3 6386456 [C8 canary]).
    { eapply (ro_cells_transport asegs _ m2 m3); [exact GUARD2 | exact MU3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (6388200 + Z.of_nat (length bs - Z.to_nat i)) with (6388200 + k) by (clear - Hik Hk IR; lia). exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells asegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)] ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with 1024%nat in J
          by (rewrite zb_length, length_skipn; clear - Hik Hk IR CMP' LZ; lia).
        exact J. }
      split. { rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
      unfold zlength. rewrite length_skipn. clear - CMP' LZ Hik IR Hk; lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
