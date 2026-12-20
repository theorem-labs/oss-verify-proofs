(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/F_printf_core_common.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 4 of its 1699 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel StrFun.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require F_fwritex.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require F_memset F_memcpy.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Str_memset.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Str_memset.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require F_fwritex.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require F_printf_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Printf_mlib Printf_zfacts F_printf_iface.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_fwritex.Printf_lib OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_memset OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_memcpy OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.F_memchr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.F_strnlen OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_fwritex OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_printf_iface.F_pop_arg OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Printf_mlib OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Printf_zfacts OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_printf_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import PrintfModel. 
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_printf_core_common () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim7zlengthC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes3nat00C47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00C47Corelib5Lists7ListDef5skipnK47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim4znthK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1PDF_printf_core_common>znth_nth_errorI47Corelib4Init9Datatypes6option00C46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr?nth_error_splitI47Corelib4Init5Logic2ex00C47Corelib4Init9Datatypes3appC47Corelib4Init9Datatypes6lengthC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib4Init3Nat3subK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes3nat01C47Corelib4Init5Logic6eq_indC35stdpp7tactics<f_equal_helpK47Corelib4Init5Logic2eq01C47Corelib7Classes9MorphismsNtrans_sym_co_inv_impl_morphismC47Corelib7Classes?RelationClasses?Equivalence_PERC47Corelib7Classes?RelationClasses>eq_equivalenceC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith4Znat5Nat2Z8inj_succC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib5Lists4List:length_appC46Stdlib5Lists4List:skipn_all2I47Corelib4Init5Peano2le00C56Stdlib6ZArith4Znat5Nat2Z6inj_leK46Stdlib9micromega=RingMicromega3Op203C46Stdlib5Lists4List9skipn_appC46Stdlib5Lists4List9app_assocC56Stdlib5Arith8PeanoNat3Nat8sub_diagC56Stdlib5Arith8PeanoNat3Nat7add_1_rC56Stdlib6ZArith4Znat5Z2Nat7inj_addC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1PDF_printf_core_common3Sfx3sfxC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec;PrintfModel:digits_auxC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z9mod_smallK46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z9div_smallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1PDF_printf_core_common<digits_aux_SC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec;PrintfModel:dec_digitsI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image5psegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem;ro_bytes_atC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P9F_fwritex:Printf_lib2zbC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1PDF_printf_core_common:PrintfCore3JT1C56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image@ro_bytes_b_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image:ro_bytes_b".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.

Ltac showall := let x10 := getreg 10%Z in let x11 := getreg 11%Z in let x12 := getreg 12%Z in let x13 := getreg 13%Z in let x14 := getreg 14%Z in let x15 := getreg 15%Z in let x16 := getreg 16%Z in let x17 := getreg 17%Z in let x5 := getreg 5%Z in let x6 := getreg 6%Z in let x7 := getreg 7%Z in let x8 := getreg 8%Z in let x9 := getreg 9%Z in let x18 := getreg 18%Z in let x19 := getreg 19%Z in let x20 := getreg 20%Z in let x21 := getreg 21%Z in let x22 := getreg 22%Z in let x23 := getreg 23%Z in let x24 := getreg 24%Z in let x25 := getreg 25%Z in let x26 := getreg 26%Z in let x27 := getreg 27%Z in let x28 := getreg 28%Z in let x29 := getreg 29%Z in let x30 := getreg 30%Z in let x31 := getreg 31%Z in let x2 := getreg 2%Z in let x1 := getreg 1%Z in
    idtac "a0=" x10; idtac "a1=" x11; idtac "a2=" x12; idtac "a3=" x13; idtac "a4=" x14; idtac "a5=" x15; idtac "a6=" x16; idtac "a7=" x17; idtac "t0=" x5; idtac "t1=" x6; idtac "t2=" x7; idtac "s0=" x8; idtac "s1=" x9; idtac "s2=" x18; idtac "s3=" x19; idtac "s4=" x20; idtac "s5=" x21; idtac "s6=" x22; idtac "s7=" x23; idtac "s8=" x24; idtac "s9=" x25; idtac "s10=" x26; idtac "s11=" x27; idtac "t3=" x28; idtac "t4=" x29; idtac "t5=" x30; idtac "t6=" x31; idtac "sp=" x2; idtac "ra=" x1.
Ltac show_hyp H := let T := type of H in idtac H ":" T.
Ltac show_goal := match goal with |- ?G => idtac "GOAL:" G end.
Ltac dlia := first [lia | match goal with |- ?g => idtac "LIA FAILED:"; idtac g; fail 1 end].
Ltac zl := unfold zlength in *; cbn [length] in *; lia.
Ltac plia := unfold zlength, got_ssp, ssp_guard, PC_DEPTH, OUT_DEPTH, GLOBALS_TOP, FMT_FP_DEPTH, INT_MAX in *; lia.

Ltac hyp_cells :=
  lazymatch goal with |- rw_cells _ ?m ?A ?cs =>
    match goal with H : rw_cells _ m A ?cs' |- _ =>
      replace cs with cs' by (repeat (reflexivity || lazymatch goal with |- @eq Z _ _ => fail | _ => f_equal end); lia); exact H end
  end.

Tactic Notation "callw" tactic3(tac) :=
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ ?m _) => eapply evt_cut; [ tac | post_call segs m ]
  end.
Ltac fix_stk := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
  match goal with H : stk _ m _ _ |- _ => let n := fresh "ST" in rename H into n end end.
Tactic Notation "callx" tactic3(tac) := callw tac; try fix_stk.

Ltac fixK K := try (rewrite ?swrap32_small in K by lia); try (rewrite ?signed_of_Z in K by lia); try (rewrite ?Z.add_0_r in K).
Ltac brf K := if_cases K; zify_cond K; fixK K.
Ltac br K := brf K; try (exfalso; lia).

Ltac fixr := try (rewrite !swrap32_small by lia); try (rewrite !Z.add_0_r).

Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.


Definition hide (P : Prop) := P.
Ltac stash H := lazymatch type of H with hide _ => idtac | ?T => change T with (hide T) in H end.
Ltac stash_mods := repeat match goal with H : context [Z.modulo _ _] |- _ =>
  lazymatch type of H with hide _ => fail | ?T => change T with (hide T) in H end end.
Ltac unstash := unfold hide in *.


Ltac ienter := lazymatch goal with |- Monad.implM _ _ _ _ _ => unfold Monad.implM; apply impl_from_evt | |- ITree.impl _ _ _ _ _ => apply impl_from_evt | _ => idtac end.
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM psegs c s Q ms) | _ => idtac end.


Lemma zb_length : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma nth_error_zb : forall l i c, nth_error l i = Some c -> nth_error (zb l) i = Some (Z_to_bv 8 c).
Proof. intros l i c H. unfold zb. rewrite nth_error_map, H. reflexivity. Qed.
Lemma znth_nth_error : forall l i, (0 <= i < zlength l)%Z -> nth_error l (Z.to_nat i) = Some (znth l i).
Proof.
  intros l i Hi. unfold znth. destruct (Z.ltb_spec0 i 0); [lia|].
  destruct (nth_error l (Z.to_nat i)) as [c|] eqn:E.
  - rewrite (nth_error_nth _ _ _ E). reflexivity.
  - apply nth_error_None in E. unfold zlength in Hi. lia.
Qed.
Lemma zbytes_read : forall m A l i a,
  bytes_at psegs m A (zb l) -> (0 <= i < zlength l)%Z -> a = wa (A + i) ->
  ov_read_bytes psegs m a 1 = Some [Z_to_bv 8 (znth l i)].
Proof.
  intros m A l i a HB Hi ->.
  eapply (u8ro_read psegs m A (zb l) i); [exact HB | | lia | reflexivity].
  apply nth_error_zb. apply znth_nth_error. exact Hi.
Qed.
Lemma Forall_znth : forall (P : Z -> Prop) l i, Forall P l -> (0 <= i < zlength l)%Z -> P (znth l i).
Proof.
  intros P l i HF Hi. apply (proj1 (Forall_forall P l) HF). unfold znth. destruct (Z.ltb_spec0 i 0); [lia|].
  apply nth_In. unfold zlength in Hi. lia.
Qed.


Lemma land_lxor_distr : forall a b m, Z.land (Z.lxor a b) m = Z.lxor (Z.land a m) (Z.land b m).
Proof. intros. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.lxor_spec, !Z.land_spec. destruct (Z.testbit a n), (Z.testbit b n), (Z.testbit m n); reflexivity. Qed.


Section Sfx.
  Variable fmt : list Z.
  Definition sfx (k : Z) : list Z := skipn (Z.to_nat k) fmt.
  Lemma sfx_cons : forall k, (0 <= k < zlength fmt)%Z -> sfx k = znth fmt k :: sfx (k + 1).
  Proof.
    ltac2:(KReplay.run1 (kr_t_F_printf_core_common ()) [] "p%1p%2p%3p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?Q10p,3fmtO2S16O2O2g003XS17g0046S18g004US19g004lS1:f1O1Q1:g005LS1;g005jS1<O1O1O2Q18g006OS1=g006iS1>Q10O1g007IS1?Q10Q1:f2O1p,3fmtO3g007gS1@Q10g008GS1Ap,3fmtf2O2S1BQ1?Q10f0p,3fmtO3O3O3i201npB0120S1CQ17Q18g009]S1DQ1:f1O1O1Q1Cg00:<p,3fmtf1f0O3Q1=g00;gQ10O1g00<IQ10p,3fmtQ1:f1O1O3g00<gQ10Q1Ap,3fmtf1O2S1EO2O3g00=IQ10p,3fmtQ1:f2O1Q1Bf0O5g00>fS1FQ1>Q10O1Q1>Q10O1Q1FQ1>Q10O1Q1>Q10O1Q11Q1=Q1>Q10O1p,3fmtg00?@S1GQ10f1Q1@Q10Q1Ap,3fmtf4O2S1Hf0O3O3O3Q1=Q18g00?]S1IQ10f1O2S1JQ1:f4O1O3O2i214postpB0121O2i223prepB0122O2Q1FQ1>Q10O1Q1>Q10O1Q1FQ1>Q10O1Q1>Q10O1Q11Q1=Q1>Q10O1p,3fmtQ1GQ10f1Q1@Q10Q1Ap,3fmtf5O2f0O3O3O3Q1=Q18Q1JQ1:f5O1O3O2pB0121O2pB0122Q1=Q1>Q10O1Q1?Q10Q1:f4O1p,3fmtO3Q1@Q10Q1HQ1?Q10Q1DQ1:f4O1O1p,3fmtO3O3O3f0Q1>Q10O1Q1FQ1>Q10O1Q1>Q10O1Q11Q1=Q1>Q10O1p,3fmtQ1GQ10f1Q1@Q10Q1Ap,3fmtf7O2f0O3O3O3Q1=Q18Q1JQ1:f7O1O3O2pB0121O2Q1FQ1>Q10O1Q1>Q10O1Q11Q1=Q1>Q10O1p,3fmtQ1GQ10f2Q1@Q10Q1Ap,3fmtf8O2S1Kf0O3O3O3Q1=Q18Q1IQ10f2O2Q1:f8O1O3O2pB0121Q1=Q1>Q10O1Q1?Q10Q1:f8O1p,3fmtO3Q1@Q10Q1KQ1?Q10Q1DQ1:f8O1O1p,3fmtO3O3O3f0Q1>Q10O1Q11Q1=Q1>Q10O1p,3fmtQ1GQ10f4Q1@Q10Q1Ap,3fmtf:O2f0O3O3O3Q1=Q18Q1IQ10f4O2Q1:f:O1O3O2Q11Q1=Q1>Q10O1p,3fmtQ1GQ10f5Q1@Q10Q1Ap,3fmtf;O2f1O3O3O3Q1=Q18Q1IQ10f5O2Q1:f;O1O3Q1=Q1>Q10O1Q1?Q10Q1:f<O1p,3fmtO3Q1@Q10Q1Ap,3fmtf<O2Q1?Q10Q1DQ1:f<O1O1p,3fmtO3O3O3f0Q1=Q1>Q10O1p,3fmtQ1GQ10f7Q1@Q10Q1Ap,3fmtf=O2f3O3O3O3Q1=Q18Q1IQ10f8O2Q1:f>O1O3Q1=Q1>Q10O1p,3fmtQ1GQ10f9Q1@Q10Q1Ap,3fmtf?O2S1Lf5O3S1MO3S1NO3S1Og00@=Q1>Q10O1Q1=Q1>Q10O1O1S1Pg00A7Q1>Q10O1O1Q1?Q10Q1:f@O1p,3fmtO3Q1?Q10Q1:f@O1Q1GQ10f:Q1@Q10Q1Ap,3fmtf@O2S1Qf6O3S1RO3S1SO3g00AgS1TQ18Q1>Q10O1Q1>Q10O1i231lpB1123S1UQ1=Q18O1g00BbS1VQ1>Q10O1Q1>Q10O1Q1PQ1PO4S1WQ1?Q10O1g00CIS1XQ18Q1UpB1000S1YQ1VQ18Q1UQ1=Q18O1Q1WO4S1Zg00D6S1[Q1YQ1Zg00DlS1\Q18Q1UQ1WQ1\Q1>Q10O1Q1>Q10O1Q1Pg00EcS1]Q1>Q10O1O1O4S1^O4O3Q1?Q10O1O4S1_Q1:f@O1g00FRS1`Q18Q1:f@O1O2p,3fmtQ1Sf0O;Q1@Q10Q1QQ1?Q10Q1DQ1:f@O1O1S1ap,3fmtO3S1bO3Q1@Q10Q1AQ1Sf@O2S1cQ1bO3S1dQ1XQ10Q1Ui241apB1124S1eQ1VQ10Q1UQ1=Q10O1Q1WO4S1fQ1[Q1eQ1fQ1\Q10Q1UQ1WQ1^O4O3Q1@Q10O1Q1QQ1cQ1XQ1>Q10O1Q10Q10i251ipB1125pB1123S1gQ1VQ1>Q10O1Q10Q10pB1125Q1PQ1VQ10Q10Q1=Q10O1Q1=Q10O1O4S1hO4S1iQ1[Q1gQ1iQ1\Q1>Q10O1Q10Q10pB1125Q1hQ1\Q10Q10Q1=Q10O1Q1]Q10O1O4O4O3Q1Ap,3fmtQ1Sf0f@f@Q1`Q10f@O2O:Q1bQ1bQ1`Q1>Q10O1Q1bO2O:O9i265lemmapB0126f1Q17Q1>Q10O1Q1GQ10Q1?Q10Q1:f?O1f9O3S1jQ1?Q10g00G>S1kQ1:f?O1Q1IQ10f9O2S1lO2Q1MO3O3Q1>Q10O1Q1=Q1>Q10O1f0Q1dO3pB0123Q17Q1>Q10O1g00GUS1mQ10O1Q1>Q10O1Q1=Q1>Q10O1Q1GQ10f0Q1?Q10Q1kQ1:f@O1Q1IQ10f:O2S1nO2Q1RO3O3Q1dO3pB0123Q17Q18Q1:f?O1Q18Q1=Q1>Q10O1Q1GQ10Q1mQ10O1Q1?Q10Q1kQ1:f@O1f0O2Q1RO3O3Q1dO3pB0120Q17Q18g00H5S1oQ18Q1=Q1>Q10O1Q1GQ10Q1mQ10O1Q1?Q10f0Q1RO3O3Q1dO3pB0120g00HTS1pQ1>Q10O1p,3fmtQ1>Q10O1Q1=Q1>Q10O1Q1RQ1@Q10Q1Af0f@O2Q1bO3O3pB0123g00I0Q1>Q10O1Q1>Q10O1Q1@Q10Q1LO2S1qQ1qf5Q1?Q10Q1DQ1:f?O1O1S1rp,3fmtO3S1sg00IMS1tQ1>Q10O1Q1>Q10O1pB1000Q1qO2Q1Og00IgQ1>Q10O1Q1Pg00JbQ1>Q10O1Q1Pg00KTQ1>Q10O1O1O3f6Q1bQ1?Q10Q1aQ1SO3Q1TQ18Q1UQ1=Q18O1Q1WQ1?Q10O1Q1_Q1aQ1`Q18Q1aO2p,3fmtQ1Sf0O;O7pB0126f1Q17Q1>Q10O1Q1GQ10Q1GQ10f9Q1@Q10Q1LQ1mQ10O1O3S1uO3S1vf5O3S1wQ1>Q10O1Q1=Q1>Q10O1f6Q1?Q10Q1af0O3O3pB0123Q17Q1>Q10O1Q1GQ10Q1?Q10Q1rQ1vO3S1xQ1?Q10Q1kQ1rQ1IQ10Q1vO2S1yO2f5O3O3Q1>Q10O1Q1=Q1>Q10O1f6f0O3pB0123Q17Q1>Q10O1Q1mQ10O1Q1>Q10O1Q1=Q1>Q10O1f6Q1GQ10f0Q1?Q10Q1kQ1aQ1IQ10Q1GQ10f:Q1@Q10Q1QQ1mQ10O1O3O3O2O2f6O3O3O3pB0123Q17Q18Q19Q1lQ1IQ10Q1uO2O2S1zQ18Q1=Q1>Q10O1f6Q1GQ10Q1mQ10O1Q1?Q10Q1kQ1af0O2f6O3O3O3pB0120g00LES1{Q1=Q18Q1oQ1kQ1rQ19Q1lQ1DQ1oO1O2S1|O2S1}O3S1~Q1=Q10Q13g00M0S20Q13g00MMS21g00MjS22Q20Q13f?O2S23Q1;Q1<O1O2S24Q22g00NGS25Q1lO1S26Q1;Q1<O1O2S27O2O2S28O3g00NgS29Q18Q10Q1=Q18O1Q25Q1=Q10O1Q18Q18g00OLQ1=Q10Q25f1O1Q25f0O1O3Q1=Q18f1f0O3g00Oif1f0O2O3i271ypB0127i281xpB0128S2:Q1oQ13Q1tQ10Q13O2Q1}Q28g00PLS2;Q18Q18Q18Q10Q10Q10g00Q2S2<Q25Q25Q25Q10Q10Q20Q13Q21f1f0O2O2i291mpB0129pB0120g00QRQ1rQ24g00R9S2=Q18Q18Q10Q10Q1DQ25Q25Q10Q22f0Q1;Q1<O1O2S2>pB0128g00R^Q1:f?O1Q23Q2=Q10Q18Q10Q10Q1:Q10f0pB0128Q25Q10Q20Q13f0O2pB0128S2?g00SBf?f?Q1tQ10f?O2O<S2@O<S2AQ1|Q27Q2;Q18Q18Q18Q10Q10Q10g00SoS2BQ25Q25Q25Q22g00TOQ1lQ26Q1tQ10Q26O2S2CQ1DQ1oO1Q1;Q1<O1Q1tQ10Q1;Q1<O1O2OBS2DOBO<g00U2Q1=Q18Q1lQ1:f?O1O3Q1=Q10Q26Q23O3S2EQ29Q18Q10Q1=Q18O1Q25Q1=Q10O1Q2:Q1lQ26Q2CQ1:f?O1Q2?f?O1Q2@O<f0O4S2FQ2Eg00UYQ1nO1S2GQ12Q13Q25Q1nO1O2S2Hg00V>S2IQ13fAO2S2Jg00V`S2KQ11Q15Q13fAO2Q1=Q10Q20Q13fAO2S2LfAO3O2Q11Q12fAQ13O2Q1=Q10Q2LQ13O3O2O2S2MQ20Q13fBO2S2NQ10Q2IQ13Q21Q2>Q22Q25Q1IQ10f=O2O1Q1;Q1<O1O2O2S2OO2Q2KQ11Q15Q13Q2OO2Q1=Q10Q20Q13Q2OO2S2PQ2OO3O2Q11Q12Q2OQ13O2Q1=Q10Q2PQ13O3O2O2Q20Q13Q21Q22f1Q1;Q1<O1O2S2QQ22Q25Q1IQ10f>O2O1S2RQ1;Q1<O1O2O2O2Q10p-0p-0Q10Q10Q10Q1@g00W:S2Sg00WfS2Tg00XRS2UQ10g00Y;S2VQ10g00YdQ10g00ZEQ1<O1O2S2Wg00ZcS2XQ10Q1DQ1DQ1oO1O1O2S2YO3S2ZQ2XQ10Q1oO2S2[O3g00[LS2\O2Q1@Q2SQ2TQ2UQ10Q2YQ2UQ10Q2VQ10Q2WQ2XQ10Q1DQ1oO1O2S2]O3Q2[O3O3Q2\O2Q1@Q2SQ2TQ2UQ10Q2ZQ2UQ10Q2]Q2[O3O3Q2\O2Q1mQ2SO1O3O3O3Q1>Q2SO1g00\8S2^Q10Q2^Q10g00\VS2_Q10f2O2S2`f3g00]4S2aQ10O1O4f1Q2^Q10Q2_Q10f3O2f3Q2aQ10O1O4O4g00]RS2bQ10O1g00^0S2cg00^TS2dQ10O1g00_?S2eg00_^S2fQ2fg00`>S2gg00`^Q2dQ10O1Q2eQ2fQ2fQ2gg00aBS2hQ2dQ10O1Q2eQ2fQ2fQ2gg00afS2iQ2dQ10O1Q2eQ2fQ2fQ2gf5O6g00bJS2jQ2dQ10O1Q2eQ2fQ2fQ2gg00bnS2kQ10g00cYS2lQ10Q1<O2S2mg00d<S2ng00dcQ10g00eFS2oQ10Q2lQ10g00eig00fNS2pQ1<O1O1O2S2qg00g3S2rQ10Q1;Q1<O1O2S2sO3Q2oQ10Q2lQ10Q2pQ2pQ1<O1O1O2S2tQ2sO3O3O4g00gVS2uO7O7Q2hQ2dQ10O1Q2eQ2fQ2fQ2gQ2iQ2dQ10O1Q2eQ2fQ2fQ2gf6O6Q2jQ2dQ10O1Q2eQ2fQ2fQ2gQ2kQ10Q2mQ2nQ2rQ10Q13O2S2vO4Q2uO7O7O7g00h6S2wQ2fO1Q2cQ2dQ10O1Q2eQ2fQ2fQ2gQ2jQ2dQ10O1Q2eQ2fQ2fQ2gQ2kQ10Q2tQ2nQ2qO4Q2uO7Q2wQ2fO1Q2jQ2dQ10O1Q2eQ2fQ2fQ2gQ2kQ10Q2vQ2nQ2mO4Q2uO7O8O8g00hXQ2dQ10O1Q2gO2S2xg00i:f0f2Q1tg00ilS2yg00jLS2zO2Q1=Q2yg00jlf0f2O2Q2zO3dg00kXQ10Q13f1O3O4S2{i2:4__ffpB212:i2;8__varmappB212;i2<5__witpB212<i2=4__x1pB012=i2>4__x2pB012>i2?4__x3pB012?i2@4__p1pB012@i2A4__p2pB012Ap-0p-0Q10Q10Q10Q2KQ11f3Q1=Q10f0Q21Q22f2Q1;Q1<O1O2S2|Q2QO2O3O2Q11f4Q1=Q10f0Q13O3O2O2Q1=Q10f2f3O3Q1=Q10Q13f2O3pB1000pB1000pB112=pB112>pB112?pB112@pB112Af0Q12Q21Q22f3Q1;Q1<O1O2Q22Q25Q1IQ10f@O2O1S2}Q1;Q1<O1O2O2S2~Q13O2Q15Q13Q2~O2f3Q2}f1f2f6O7i2B7__arithpB212Bi2C2z1pB212Ci2D2H1pB212Di2E2z0pB212Ei2F2H0pB212Fi2G4cstrpB212Gi2H5Hlen0pB212HO4Q1~Q1pQ18Q1oQ18Q1=Q1>Q10O1f7Q1GQ10Q1mQ10O1Q1?Q10f0f7O3O3O3pB0120Q1tQ1>Q10O1Q1GQ10Q1mQ10O1Q1?Q10Q1of6O3O3O2Q1kQ1aQ19Q1nQ1DQ1oO1O2O2f0O6i2I1HpB212IQ1=Q1>Q10O1f5Q1GQ10Q1mQ10O1Q1?Q10Q1kQ1rQ1zO2f5O3O3O3eQ1yg00l7Q10f9Q1uO3S30O6Q1xg00lVS31Q10Q1rQ1vQ17Q18Q1zQ18g00m5S32f0Q1aO2pB0120Q1{Q32Q1|Q1rO2Q12Q27Q24O2Q29Q18Q10Q32Q25Q12g00mOS33Q1|Q27Q2DQ1rQ24Q2AO<Q2FQ2EQ2GQ2HQ2JQ2MQ2NQ10Q10Q10Q1mQ2SO1Q1>Q2SO1Q2^Q10Q2`f1Q2aQ10O1O4S34Q2bQ10O1Q2cQ2dQ10O1Q2eQ2fQ2fQ2gQ2jQ2dQ10O1Q2eQ2fQ2fQ2gQ2kQ10Q2mQ2nQ2lQ10Q2pQ1<O1O2S35O4Q2uO7S36Q2wQ2fO1Q2jQ2dQ10O1Q2eQ2fQ2fQ2gQ2kQ10Q2oQ10Q2mQ2sO3g00n1S37Q2oQ10Q35Q2sO3O4Q2uO7O8Q2xQ2{pB212:pB212;pB212<pB012=pB012>Q10Q10Q1=Q10f0f1O3S38Q12Q2QQ2|O2pB1000pB112=pB112>f0f1Q2Rf4O3S39pB212BpB212EpB212FpB212GpB212HO4Q32Q1zQ1rO2eQ1yQ30O6O4O6Q1?Q10Q1rQ1wO3g00nXS3:Q10Q1rQ1vf5O4O6Q1GQ10f9Q1GQ10Q1uf5O3O3g00o6Q10f9Q1uf5O4O6O2O8Q1Nf1O6Q1=Q1>Q10O1Q1GQ10Q1mQ10O1Q1?Q10Q1oQ1MO3O3Q1@Q10Q1AQ1Nf?O2Q1sO3O3eQ2<Q1:f?O1Q1:f?O1O2g00oTQ1:f?O1O1O6Q1lf0O6Q1jQ31Q10Q1:f?O1f9Q1{Q32Q1lQ1:f?O1O2Q12Q26Q23O2Q29Q18Q10Q32Q25Q12Q33Q1lQ26Q2CQ1:f?O1Q23Q2@O<Q2FQ2EQ2GQ2HQ2JQ2MQ2NQ10Q10Q10Q1mQ2SO1Q1>Q2SO1Q34Q2bQ10O1Q2cQ2dQ10O1Q2eQ2fQ2fQ2gQ36Q2wQ2fO1Q2jQ2dQ10O1Q2eQ2fQ2fQ2gQ2kQ10Q2mQ37Q35O4Q2uO7O8Q2xQ2{pB212:pB212;pB212<pB012=pB012>Q10Q10Q38Q12f1f2O2pB1000pB112=pB112>Q39pB212BpB212EpB212FpB212GpB212HO4O4O6Q1?Q10Q1:f?O1Q1NO3Q3:Q10Q1:f?O1f9Q1MO4O6O2i2J4HlenpB012Ji2K4EfmtpB012Kf1f0O2n2001000000121000000pB012IpB0121f1f0O2n2001000000121128000pB012IpB0122f1f0O2n2001000000121128000i2L1epB212Li2M1EpB212MQ2BQ1:f1O1Q1DQ1oO1O2g0109Q1:f1O1O1O6Q1:Q2QO1g010]f1Q1;Q1<O1p-0Q10Q1mQ2SO1Q1>Q2SO1Q2_Q10f1O2Q2bQ10O1Q2cQ2dQ10O1Q2eQ2fQ2fQ2gQ2hQ2dQ10O1Q2eQ2fQ2fQ2gQ2jQ2dQ10O1Q2eQ2fQ2fQ2gQ2kQ10Q2vQ37Q2mO4Q2uO7S3;Q2iQ2dQ10O1Q2eQ2fQ2fQ2gf3O6O7Q2wQ2fO1Q3;O8Q2xQ2{pB212:pB212;pB212<pB012=pB012@p-0Q10Q11Q14f1O2Q12Q13f1O2pB1000pB112=pB112@f0Q15f2Q16O2f2f1O3pB212BQ1mQ2SO1Q1>Q2SO1Q2aQ10O1Q2bQ10O1Q2jQ2dQ10O1Q2eQ2fQ2fQ2gQ2kQ10Q2vQ37Q2sO4Q2uO7Q2xQ2{pB212:pB212;pB212<Q12Q13Q1;Q1<O1O2f0pB212BO4O6Q1=Q1>Q10O1g011@S3<f1O1Q1@Q10Q1EQ3<Q2QO1O3O3ei2N2HkpB012Ni2O1kpB012Oo").
Qed.
  Lemma sfx_nil : forall k, (zlength fmt <= k)%Z -> sfx k = [].
  Proof. intros k Hk. unfold sfx. apply skipn_all2. unfold zlength in Hk. lia. Qed.
  Lemma sfx_skipn : forall n k, (0 <= k)%Z -> skipn n (sfx k) = sfx (k + Z.of_nat n).
  Proof. intros n k Hk. unfold sfx. rewrite skipn_skipn. f_equal. lia. Qed.
  Lemma sfx_length : forall k, (0 <= k <= zlength fmt)%Z -> zlength (sfx k) = (zlength fmt - k)%Z.
  Proof. intros k Hk. unfold sfx, zlength in *. rewrite length_skipn. lia. Qed.
  Lemma sfx_cons_inv : forall k c s, (0 <= k)%Z -> sfx k = c :: s -> (k < zlength fmt)%Z /\ c = znth fmt k /\ s = sfx (k + 1).
  Proof.
    intros k c s Hk E. destruct (Z.lt_ge_cases k (zlength fmt)) as [Hlt|Hge].
    - rewrite sfx_cons in E by lia. injection E as <- <-. split; [exact Hlt| split; reflexivity].
    - rewrite sfx_nil in E by lia. discriminate.
  Qed.

  
  Lemma conv_state_at : forall k d ps n, (0 <= k)%Z -> conv_state (sfx k) = Some (d_ty d, ps, n) ->
    (k + Z.of_nat n <= zlength fmt)%Z /\ (1 <= n)%nat
    /\ nth (n - 1)%nat (sfx k) 0%Z = znth fmt (k + Z.of_nat n - 1)
    /\ skipn n (sfx k) = sfx (k + Z.of_nat n)
    /\ dir_ps d = ps.
  Proof.
    intros k d ps n Hk CS. unfold dir_ps. rewrite sfx_skipn by exact Hk.
    destruct (conv_state_cases _ _ _ _ CS) as [(t & s' & Es & NE & CT & -> & ->) | (t2 & s' & Es & CZ & -> & ->)].
    - destruct (sfx_cons_inv k t s' Hk Es) as (Hk1 & Et & Es'). rewrite Es. cbn [nth Nat.sub].
      split; [lia|]. split; [lia|]. split; [rewrite Et; f_equal; lia|]. split; [reflexivity|].
      pose proof (conv_type_ty _ _ CT) as TY. unfold PrintfModel.T_SIZET. destruct (Z.eqb_spec (d_ty d) 20); [lia | reflexivity].
    - destruct (sfx_cons_inv k 122%Z (t2 :: s') Hk Es) as (Hk1 & Ez & Es'). symmetry in Es'.
      destruct (sfx_cons_inv (k + 1) t2 s' ltac:(lia) Es') as (Hk2 & Et2 & Es''). rewrite Es. cbn [nth Nat.sub].
      split; [lia|]. split; [lia|]. split; [rewrite Et2; f_equal; lia|]. split; [reflexivity|].
      destruct (conv_type_z_inv _ _ CZ) as [_ ->]. reflexivity.
  Qed.

  Lemma lit_run_firstn : forall s, lit_run s = firstn (length (lit_run s)) s.
  Proof. induction s as [|c s IH]; cbn; [reflexivity|]. destruct ((c =? 0) || (c =? 37))%Z; cbn; [reflexivity|]. f_equal. exact IH. Qed.
  Lemma lit_run_length : forall s, (length (lit_run s) <= length s)%nat.
  Proof. induction s as [|c s IH]; cbn; [lia|]. destruct ((c =? 0) || (c =? 37))%Z; cbn; lia. Qed.
  Lemma lit_run_in : forall s j c, nth_error (lit_run s) j = Some c -> c <> 0%Z /\ c <> 37%Z.
  Proof.
    induction s as [|c s IH]; intros j c' H; cbn in H. { destruct j; discriminate. }
    destruct (Z.eqb_spec c 0); [destruct j; discriminate|]. destruct (Z.eqb_spec c 37); [destruct j; discriminate|]. cbn in H.
    destruct j as [|j]; cbn in H. { injection H as <-. lia. } eapply IH. exact H.
  Qed.
  Lemma lit_run_stop : forall s c s', skipn (length (lit_run s)) s = c :: s' -> c = 0%Z \/ c = 37%Z.
  Proof.
    induction s as [|c s IH]; intros c' s' H; cbn in H; [discriminate|].
    destruct (Z.eqb_spec c 0); [cbn in H; injection H as <- _; lia|]. destruct (Z.eqb_spec c 37); [cbn in H; injection H as <- _; lia|].
    cbn in H. eapply IH. exact H.
  Qed.
  
  Lemma lit_run_sfx : forall i, (0 <= i)%Z -> let n := zlength (lit_run (sfx i)) in
    (i + n <= Z.max i (zlength fmt))%Z /\ skipn (length (lit_run (sfx i))) (sfx i) = sfx (i + n)
    /\ (forall j, 0 <= j < n -> znth fmt (i + j) <> 0 /\ znth fmt (i + j) <> 37)%Z
    /\ lit_run (sfx i) = firstn (Z.to_nat n) (sfx i).
  Proof.
    intros i Hi. cbv zeta. pose proof (lit_run_length (sfx i)) as L. unfold zlength.
    split. { unfold sfx in L |- *. rewrite length_skipn in L. lia. }
    split. { rewrite sfx_skipn by lia. reflexivity. }
    split.
    - intros j Hj.
      assert (E : nth_error (lit_run (sfx i)) (Z.to_nat j) = Some (znth fmt (i + j))).
      { rewrite lit_run_firstn. rewrite nth_error_firstn. destruct (Nat.ltb_spec0 (Z.to_nat j) (length (lit_run (sfx i)))); [|lia].
        unfold sfx. rewrite nth_error_skipn. replace (Z.to_nat i + Z.to_nat j)%nat with (Z.to_nat (i + j)) by lia.
        apply znth_nth_error. unfold sfx in *. rewrite length_skipn in L. unfold zlength. lia. }
      exact (lit_run_in _ _ _ E).
    - rewrite Nat2Z.id. apply lit_run_firstn.
  Qed.
End Sfx.

Lemma land_M64_id : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma landM64_zero : forall p, (-2^63 <= p < 2^63)%Z -> (Z.land p 18446744073709551615 = 0 <-> p = 0)%Z.
Proof.
  intros p Hp. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
  split; intros H; [|subst p; reflexivity]. Z.div_mod_to_equations. nia.
Qed.
Lemma if_false_Z : forall a b : Z, (if false then a else b) = b. Proof. reflexivity. Qed.
Lemma if_true_Z : forall a b : Z, (if true then a else b) = a. Proof. reflexivity. Qed.


Lemma div10_magic : forall x, (0 <= x < 2^64)%Z ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64) 3 = (x / 10)%Z.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia. change (2^64 * 2^3)%Z with (2^67)%Z.
  pose proof (Z.div_mod x 10 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 10 ltac:(lia)) as R.
  pose proof (Z.div_pos x 10 ltac:(lia) ltac:(lia)) as Q0. pose proof (Z.div_lt_upper_bound x 10 (2^64) ltac:(lia) ltac:(lia)) as Q1.
  set (q := (x / 10)%Z) in *. set (s := (x mod 10)%Z) in *. clearbody q s. subst x.
  symmetry. apply (Z.div_unique_pos _ _ _ (2 * q + s * 14757395258967641293)%Z).
  - change (2^67)%Z with 147573952589676412928%Z. change (2^64)%Z with 18446744073709551616%Z in Q1. lia.
  - change (2^67)%Z with 147573952589676412928%Z. lia.
Qed.
Lemma lor48_digit : forall d, (0 <= d < 10)%Z -> Z.lor d 48 = (48 + d)%Z.
Proof.
  intros d Hd.
  assert (H : (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)%Z) by lia.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; reflexivity.
Qed.
Lemma le1_small : forall v, (0 <= v < 256)%Z -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. reflexivity. Qed.


Lemma digits_aux_S : forall f b d y acc,
  digits_aux (S f) b d y acc = if y =? 0 then acc else digits_aux f b d (y / b) (d (y mod b) :: acc).
Proof. reflexivity. Qed.
Lemma digits_aux_acc : forall f b d y acc, digits_aux f b d y acc = digits_aux f b d y [] ++ acc.
Proof.
  induction f as [|f IH]; intros b d y acc; [reflexivity|]. rewrite !digits_aux_S.
  destruct (y =? 0)%Z; [reflexivity|]. rewrite (IH _ _ _ (d (y mod b)%Z :: acc)), (IH _ _ _ [d (y mod b)%Z]). rewrite <- app_assoc. reflexivity.
Qed.
Lemma digits_aux_fuel : forall b f d y acc, (1 < b)%Z -> (0 <= y < b ^ Z.of_nat f)%Z ->
  digits_aux f b d y acc = digits_aux (S f) b d y acc.
Proof.
  intros b. induction f as [|f IH]; intros d y acc Hb Hy.
  - rewrite digits_aux_S. rewrite Z.pow_0_r in Hy. replace y with 0%Z by lia. reflexivity.
  - rewrite !digits_aux_S. destruct (Z.eqb_spec y 0); [reflexivity|].
    apply IH; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm. lia.
Qed.
Lemma dec_digits_0 : dec_digits 0 = [].
Proof. reflexivity. Qed.
Lemma dec_digits_small : forall x, (1 <= x <= 9)%Z -> dec_digits x = [48 + x]%Z.
Proof.
  ltac2:(KReplay.run1 (kr_t_F_printf_core_common ()) [] "p%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g005LS13g005jS14O1f0O2Q12f0Q13g00eiS15g00fNS16Q16Q14O1O1O1O1S17O2O2S18g003XS19g006iS1:Q10O1g00ilS1;Q1:Q10O1g012dS1<f1g001ES1=O2S1>g00GUS1?Q10O1g013AS1@g009]S1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1Ag00H5S1BO1O1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TQ13Q16Q15Q16Q14O1O1O1O1S1UQ10g00MjS1VQ13Q16Q16Q16Q16Q15Q14O1O1O1O1O1O1S1Wf0O2S1Xi201vpB0120S1Yg014bS1Zf1Q1UO2S1[g007gS1\Q10Q1VQ1Wg015?S1]f1Q1UO2O2Q1?Q10O1O3S1^O5S1_n0100000020001Q1:Q10O1g006OS1`Q1:Q10O1f0Q1\Q10Q1VQ1Wf2O2Q1?Q10O1O3S1aO3i211lpB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q1[Q1=O2Q1^Q1@Q1SQ1UQ1YQ1ZQ1[Q1UO2S1bQ1\Q10Q1VQ1WQ1]Q1[Q1UO2O2Q1^O3S1cO5S1dn0100000020001Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1<f2Q1=O2S1eQ1?Q10O1f0n0100000020000Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q1bQ1=O2Q1cQ1@Q1RQ1UQ1YQ1ZQ1bQ1UO2S1fQ1\Q10Q1VQ1WQ1]Q1bQ1UO2O2Q1cO3S1gO5S1hn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1<Q1Zf2Q1UO2S1iQ1=O2S1jQ1\Q10Q1VQ1WQ1]f2Q1UO2O2Q1?Q10O1O3S1kf0n0100000020000n0100000020000Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q1fQ1=O2Q1gQ1@Q1QQ1UQ1YQ1ZQ1fQ1UO2S1lQ1\Q10Q1VQ1WQ1]Q1fQ1UO2O2Q1gO3S1mO5S1nn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1<Q1ZQ1iQ1UO2S1oQ1=O2S1pQ1\Q10Q1VQ1WQ1]Q1iQ1UO2O2Q1kO3S1qf0n0100000020100n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q1lQ1=O2Q1mQ1@Q1PQ1UQ1YQ1ZQ1lQ1UO2S1rQ1\Q10Q1VQ1WQ1]Q1lQ1UO2O2Q1mO3S1sO5S1tn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1<Q1ZQ1oQ1UO2S1uQ1=O2S1vQ1\Q10Q1VQ1WQ1]Q1oQ1UO2O2Q1qO3S1wf0n0100000020100n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q1rQ1=O2Q1sQ1@Q1OQ1UQ1YQ1ZQ1rQ1UO2S1xQ1\Q10Q1VQ1WQ1]Q1rQ1UO2O2Q1sO3S1yO5S1zn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1<Q1ZQ1uQ1UO2S1{Q1=O2S1|Q1\Q10Q1VQ1WQ1]Q1uQ1UO2O2Q1wO3S1}f0n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q1xQ1=O2Q1yQ1@Q1NQ1UQ1YQ1ZQ1xQ1UO2S1~Q1\Q10Q1VQ1WQ1]Q1xQ1UO2O2Q1yO3S20O5S21n0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q1<Q1ZQ1{Q1UO2S22Q1=O2S23Q1\Q10Q1VQ1WQ1]Q1{Q1UO2O2Q1}O3S24f0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q1~Q1=O2Q20Q1@Q1MQ1UQ1YQ1ZQ1~Q1UO2S25Q1\Q10Q1VQ1WQ1]Q1~Q1UO2O2Q20O3S26O5S27n0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q1<Q1ZQ22Q1UO2S28Q1=O2S29Q1\Q10Q1VQ1WQ1]Q22Q1UO2O2Q24O3S2:f0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q25Q1=O2Q26Q1@Q1LQ1UQ1YQ1ZQ25Q1UO2S2;Q1\Q10Q1VQ1WQ1]Q25Q1UO2O2Q26O3S2<O5S2=n0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q1<Q1ZQ28Q1UO2S2>Q1=O2S2?Q1\Q10Q1VQ1WQ1]Q28Q1UO2O2Q2:O3S2@f0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2;Q1=O2Q2<Q1@Q1KQ1UQ1YQ1ZQ2;Q1UO2S2AQ1\Q10Q1VQ1WQ1]Q2;Q1UO2O2Q2<O3S2BO5S2Cn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q1<Q1ZQ2>Q1UO2S2DQ1=O2S2EQ1\Q10Q1VQ1WQ1]Q2>Q1UO2O2Q2@O3S2Ff0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2AQ1=O2Q2BQ1@Q1JQ1UQ1YQ1ZQ2AQ1UO2S2GQ1\Q10Q1VQ1WQ1]Q2AQ1UO2O2Q2BO3S2HO5S2In0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q1<Q1ZQ2DQ1UO2S2JQ1=O2S2KQ1\Q10Q1VQ1WQ1]Q2DQ1UO2O2Q2FO3S2Lf0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2GQ1=O2Q2HQ1@Q1IQ1UQ1YQ1ZQ2GQ1UO2S2MQ1\Q10Q1VQ1WQ1]Q2GQ1UO2O2Q2HO3S2NO5S2On0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q1<Q1ZQ2JQ1UO2S2PQ1=O2S2QQ1\Q10Q1VQ1WQ1]Q2JQ1UO2O2Q2LO3S2Rf0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2MQ1=O2Q2NQ1@Q1HQ1UQ1YQ1ZQ2MQ1UO2S2SQ1\Q10Q1VQ1WQ1]Q2MQ1UO2O2Q2NO3S2TO5S2Un0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q2QQ2RQ1;Q1:Q10O1Q1<Q1ZQ2PQ1UO2S2VQ1=O2S2WQ1\Q10Q1VQ1WQ1]Q2PQ1UO2O2Q2RO3S2Xf0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2SQ1=O2Q2TQ1@Q1GQ1UQ1YQ1ZQ2SQ1UO2S2YQ1\Q10Q1VQ1WQ1]Q2SQ1UO2O2Q2TO3S2ZO5S2[n0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q2QQ2RQ1;Q1:Q10O1Q2WQ2XQ1;Q1:Q10O1Q1<Q1ZQ2VQ1UO2S2\Q1=O2S2]Q1\Q10Q1VQ1WQ1]Q2VQ1UO2O2Q2XO3S2^f0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2YQ1=O2Q2ZQ1@Q1FQ1UQ1YQ1ZQ2YQ1UO2S2_Q1\Q10Q1VQ1WQ1]Q2YQ1UO2O2Q2ZO3S2`O5S2an0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q2QQ2RQ1;Q1:Q10O1Q2WQ2XQ1;Q1:Q10O1Q2]Q2^Q1;Q1:Q10O1Q1<Q1ZQ2\Q1UO2S2bQ1=O2S2cQ1\Q10Q1VQ1WQ1]Q2\Q1UO2O2Q2^O3S2df0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2_Q1=O2Q2`Q1@Q1EQ1UQ1YQ1ZQ2_Q1UO2S2eQ1\Q10Q1VQ1WQ1]Q2_Q1UO2O2Q2`O3S2fO5S2gn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q2QQ2RQ1;Q1:Q10O1Q2WQ2XQ1;Q1:Q10O1Q2]Q2^Q1;Q1:Q10O1Q2cQ2dQ1;Q1:Q10O1Q1<Q1ZQ2bQ1UO2S2hQ1=O2S2iQ1\Q10Q1VQ1WQ1]Q2bQ1UO2O2Q2dO3S2jf0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2eQ1=O2Q2fQ1@Q1DQ1UQ1YQ1ZQ2eQ1UO2S2kQ1\Q10Q1VQ1WQ1]Q2eQ1UO2O2Q2fO3S2lO5S2mn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q2QQ2RQ1;Q1:Q10O1Q2WQ2XQ1;Q1:Q10O1Q2]Q2^Q1;Q1:Q10O1Q2cQ2dQ1;Q1:Q10O1Q2iQ2jQ1;Q1:Q10O1Q1<Q1ZQ2hQ1UO2S2nQ1=O2S2oQ1\Q10Q1VQ1WQ1]Q2hQ1UO2O2Q2jO3S2pf0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2kQ1=O2Q2lQ1@Q1CQ1UQ1YQ1ZQ2kQ1UO2S2qQ1\Q10Q1VQ1WQ1]Q2kQ1UO2O2Q2lO3S2rO5S2sn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q2QQ2RQ1;Q1:Q10O1Q2WQ2XQ1;Q1:Q10O1Q2]Q2^Q1;Q1:Q10O1Q2cQ2dQ1;Q1:Q10O1Q2iQ2jQ1;Q1:Q10O1Q2oQ2pQ1;Q1:Q10O1Q1<Q1ZQ2nQ1UO2S2tQ1=O2S2uQ1\Q10Q1VQ1WQ1]Q2nQ1UO2O2Q2pO3S2vf0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2qQ1=O2Q2rQ1@Q1AQ1BO1Q1UQ1YQ1ZQ2qQ1UO2S2wQ1\Q10Q1VQ1WQ1]Q2qQ1UO2O2Q2rO3S2xO5S2yn0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q2QQ2RQ1;Q1:Q10O1Q2WQ2XQ1;Q1:Q10O1Q2]Q2^Q1;Q1:Q10O1Q2cQ2dQ1;Q1:Q10O1Q2iQ2jQ1;Q1:Q10O1Q2oQ2pQ1;Q1:Q10O1Q2uQ2vQ1;Q1:Q10O1Q1<Q1ZQ2tQ1UO2S2zQ1=O2S2{Q1\Q10Q1VQ1WQ1]Q2tQ1UO2O2Q2vO3S2|f0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121Q19Q1:Q10O1Q1;Q1:Q10O1Q1<Q2wQ1=O2Q2xQ1@Q1BQ1UQ1YQ1ZQ2wQ1UO2Q1\Q10Q1VQ1WQ1]Q2wQ1UO2O2Q2xO3O5n0100000020101Q1:Q10O1Q1`Q1:Q10O1Q1;Q1:Q10O1Q1eQ1?Q10O1Q1;Q1:Q10O1Q1jQ1kQ1;Q1:Q10O1Q1pQ1qQ1;Q1:Q10O1Q1vQ1wQ1;Q1:Q10O1Q1|Q1}Q1;Q1:Q10O1Q23Q24Q1;Q1:Q10O1Q29Q2:Q1;Q1:Q10O1Q2?Q2@Q1;Q1:Q10O1Q2EQ2FQ1;Q1:Q10O1Q2KQ2LQ1;Q1:Q10O1Q2QQ2RQ1;Q1:Q10O1Q2WQ2XQ1;Q1:Q10O1Q2]Q2^Q1;Q1:Q10O1Q2cQ2dQ1;Q1:Q10O1Q2iQ2jQ1;Q1:Q10O1Q2oQ2pQ1;Q1:Q10O1Q2uQ2vQ1;Q1:Q10O1Q2{Q2|Q1;Q1:Q10O1Q1<Q1ZQ2zQ1UO2Q1=O2Q1\Q10Q1VQ1WQ1]Q2zQ1UO2O2Q2|O3f0n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1aO3pB0121g015_f1Q1=O2g016AS2}Q1`Q10f1Q1=O3Q1>O2Q1eQ1;Q2}Q1`Q10f3Q1=O3Q1`Q1:Q10O1Q1;Q1:Q10O1f1Q1?Q10O1Q1;Q1:Q10O1Q1<Q1Zf5Q1UO2S2~Q1=O2Q1\Q10Q1VQ1WQ1]f5Q1UO2S30O2Q1?Q10O1O3S31Q1;Q1:Q10O1Q1<Q1ZQ2~Q1UO2S32Q1=O2Q1\Q10Q1VQ1WQ1]Q2~Q1UO2O2Q31O3S33Q1;Q1:Q10O1Q1<Q1ZQ32Q1UO2S34Q1=O2Q1\Q10Q1VQ1WQ1]Q32Q1UO2O2Q33O3S35Q1;Q1:Q10O1Q1<Q1ZQ34Q1UO2S36Q1=O2Q1\Q10Q1VQ1WQ1]Q34Q1UO2O2Q35O3S37Q1;Q1:Q10O1Q1<Q1ZQ36Q1UO2S38Q1=O2Q1\Q10Q1VQ1WQ1]Q36Q1UO2O2Q37O3S39Q1;Q1:Q10O1Q1<Q1ZQ38Q1UO2S3:Q1=O2Q1\Q10Q1VQ1WQ1]Q38Q1UO2O2Q39O3S3;Q1;Q1:Q10O1Q1<Q1ZQ3:Q1UO2S3<Q1=O2Q1\Q10Q1VQ1WQ1]Q3:Q1UO2O2Q3;O3S3=Q1;Q1:Q10O1Q1<Q1ZQ3<Q1UO2S3>Q1=O2Q1\Q10Q1VQ1WQ1]Q3<Q1UO2O2Q3=O3S3?Q1;Q1:Q10O1Q1<Q1ZQ3>Q1UO2S3@Q1=O2Q1\Q10Q1VQ1WQ1]Q3>Q1UO2O2Q3?O3S3AQ1;Q1:Q10O1Q1<Q1ZQ3@Q1UO2S3BQ1=O2Q1\Q10Q1VQ1WQ1]Q3@Q1UO2O2Q3AO3S3CQ1;Q1:Q10O1Q1<Q1ZQ3BQ1UO2S3DQ1=O2Q1\Q10Q1VQ1WQ1]Q3BQ1UO2O2Q3CO3S3EQ1;Q1:Q10O1Q1<Q1ZQ3DQ1UO2S3FQ1=O2Q1\Q10Q1VQ1WQ1]Q3DQ1UO2O2Q3EO3S3GQ1;Q1:Q10O1Q1<Q1ZQ3FQ1UO2S3HQ1=O2Q1\Q10Q1VQ1WQ1]Q3FQ1UO2O2Q3GO3S3IQ1;Q1:Q10O1Q1<Q1ZQ3HQ1UO2S3JQ1=O2Q1\Q10Q1VQ1WQ1]Q3HQ1UO2O2Q3IO3S3KQ1;Q1:Q10O1Q1<Q1ZQ3JQ1UO2S3LQ1=O2Q1\Q10Q1VQ1WQ1]Q3JQ1UO2O2Q3KO3S3MQ1;Q1:Q10O1Q1<Q1ZQ3LQ1UO2S3NQ1=O2Q1\Q10Q1VQ1WQ1]Q3LQ1UO2O2Q3MO3S3OQ1;Q1:Q10O1Q1<Q1ZQ3NQ1UO2S3PQ1=O2Q1\Q10Q1VQ1WQ1]Q3NQ1UO2O2Q3OO3S3QQ1;Q1:Q10O1Q1<Q1ZQ3PQ1UO2S3RQ1=O2Q1\Q10Q1VQ1WQ1]Q3PQ1UO2O2Q3QO3S3SQ1;Q1:Q10O1Q1<Q1ZQ3RQ1UO2S3TQ1=O2Q1\Q10Q1VQ1WQ1]Q3RQ1UO2O2Q3SO3S3UQ1@Q1BQ1UQ1YQ1ZQ3TQ1UO2Q1\Q10Q1VQ1WQ1]Q3TQ1UO2O2Q3UO3O5n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q1\Q10Q1VQ1Wf5O2Q1?Q10O1O3S3VO3f1Q1`Q10f4Q1=O3S3Wp-0p-0Q10Q1?g00W:S3XO1Q1:Q3XO1g00\VQ10f1O2S3Yg00]RS3ZQ10O1g00^0S3[g00^TS3\Q10O1g00_?S3]g00_^S3^Q3^g00`>S3_g00bJS3`Q3\Q10O1Q3]Q3^Q3^Q3_g00bnS3aQ10g00cYQ10Q14O2S3bg00d<g00g3S3cQ10Q1=O2S3dO4g00gVS3eO7g00h6S3fQ3^O1Q3[Q3\Q10O1Q3]Q3^Q3^Q3_g00aBS3gQ3\Q10O1Q3]Q3^Q3^Q3_Q3`Q3\Q10O1Q3]Q3^Q3^Q3_Q3aQ10Q3cQ10Q13Q14O1O2g00n1S3hQ3bO4Q3eO7S3ig00afS3jQ3\Q10O1Q3]Q3^Q3^Q3_f3O6O7Q3fQ3^O1Q3jQ3\Q10O1Q3]Q3^Q3^Q3_f4O6O8O8g00hXQ3\Q10O1Q3_O2S3kg00i:f0f2g00IMS3lQ1;g00jLS3mO2Q1`Q1;g00jlf0f2O2Q3mO3dg00kXQ10Q1=f1O3O4S3ni224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__p1pB0126i274__p2pB0127p-0p-0Q10Q1`Q10f0Q1=O3Q11Q12Q13Q14O1f1O2f2O2f4pB1000pB1000pB1125pB1126pB1127f0Q1`Q1:Q10O1Q1?Q10O1Q1\Q10Q1VQ1Wf6O2Q1?Q10O1O3S3oO3Q12f6Q17O2f6f1f5O5i287__arithpB2128i291epB0129f0O1g016dQ3WO1Q19Q10Q1=Q10Q1`Q1:Q10O1Q1;Q1:Q10O1Q1<f0Q1=O2Q1\Q10Q1VQ1WQ1]f6Q1UO2O2Q1?Q10O1O3S3pQ1;Q1:Q10O1Q1<Q1Zf0Q1UO2S3qQ1=O2Q1\Q10Q1VQ1WQ1]f0Q1UO2O2Q3pO3S3rQ1;Q1:Q10O1Q1<Q1ZQ3qQ1UO2S3sQ1=O2Q1\Q10Q1VQ1WQ1]Q3qQ1UO2O2Q3rO3S3tQ1;Q1:Q10O1Q1<Q1ZQ3sQ1UO2S3uQ1=O2Q1\Q10Q1VQ1WQ1]Q3sQ1UO2O2Q3tO3S3vQ1;Q1:Q10O1Q1<Q1ZQ3uQ1UO2S3wQ1=O2Q1\Q10Q1VQ1WQ1]Q3uQ1UO2O2Q3vO3S3xQ1;Q1:Q10O1Q1<Q1ZQ3wQ1UO2S3yQ1=O2Q1\Q10Q1VQ1WQ1]Q3wQ1UO2O2Q3xO3S3zQ1;Q1:Q10O1Q1<Q1ZQ3yQ1UO2S3{Q1=O2Q1\Q10Q1VQ1WQ1]Q3yQ1UO2O2Q3zO3S3|Q1;Q1:Q10O1Q1<Q1ZQ3{Q1UO2S3}Q1=O2Q1\Q10Q1VQ1WQ1]Q3{Q1UO2O2Q3|O3S3~Q1;Q1:Q10O1Q1<Q1ZQ3}Q1UO2S40Q1=O2Q1\Q10Q1VQ1WQ1]Q3}Q1UO2O2Q3~O3S41Q1;Q1:Q10O1Q1<Q1ZQ40Q1UO2S42Q1=O2Q1\Q10Q1VQ1WQ1]Q40Q1UO2O2Q41O3S43Q1;Q1:Q10O1Q1<Q1ZQ42Q1UO2S44Q1=O2Q1\Q10Q1VQ1WQ1]Q42Q1UO2O2Q43O3S45Q1;Q1:Q10O1Q1<Q1ZQ44Q1UO2S46Q1=O2Q1\Q10Q1VQ1WQ1]Q44Q1UO2O2Q45O3S47Q1;Q1:Q10O1Q1<Q1ZQ46Q1UO2S48Q1=O2Q1\Q10Q1VQ1WQ1]Q46Q1UO2O2Q47O3S49Q1;Q1:Q10O1Q1<Q1ZQ48Q1UO2S4:Q1=O2Q1\Q10Q1VQ1WQ1]Q48Q1UO2O2Q49O3S4;Q1;Q1:Q10O1Q1<Q1ZQ4:Q1UO2S4<Q1=O2Q1\Q10Q1VQ1WQ1]Q4:Q1UO2O2Q4;O3S4=Q1;Q1:Q10O1Q1<Q1ZQ4<Q1UO2S4>Q1=O2Q1\Q10Q1VQ1WQ1]Q4<Q1UO2O2Q4=O3S4?Q1;Q1:Q10O1Q1<Q1ZQ4>Q1UO2S4@Q1=O2Q1\Q10Q1VQ1WQ1]Q4>Q1UO2O2Q4?O3S4AQ1;Q1:Q10O1Q1<Q1ZQ4@Q1UO2S4BQ1=O2Q1\Q10Q1VQ1WQ1]Q4@Q1UO2O2Q4AO3S4CQ1;Q1:Q10O1Q1<Q1ZQ4BQ1UO2S4DQ1=O2Q1\Q10Q1VQ1WQ1]Q4BQ1UO2O2Q4CO3S4EQ1@Q1BQ1UQ1YQ1ZQ4DQ1UO2Q1\Q10Q1VQ1WQ1]Q4DQ1UO2O2Q4EO3O5n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q3oO3i2:1zpB012:Q19Q10f5Q10Q1`Q1:Q10O1Q1\Q10Q1XQ1?Q10O1O3Q3oO3pB012:Q3lQ1:Q10O1Q3VO2Q30g017=f5Q1UQ10Q1?Q3XO1Q1:Q3XO1Q3YQ3ZQ10O1Q3[Q3\Q10O1Q3]Q3^Q3^Q3_Q3gQ3\Q10O1Q3]Q3^Q3^Q3_Q3iQ3`Q3\Q10O1Q3]Q3^Q3^Q3_Q3aQ10Q3bQ3hQ3cQ10Q17O2O4Q3eO7O7Q3fQ3^O1Q3gQ3\Q10O1Q3]Q3^Q3^Q3_Q3`Q3\Q10O1Q3]Q3^Q3^Q3_Q3aQ10Q3dQ3hQ3bO4Q3eO7Q3`Q3\Q10O1Q3]Q3^Q3^Q3_Q3aQ10Q3bg017`Q3cQ10Q1UO2O4Q3eO7O7O8Q3kQ3npB2122pB2123pB2124pB0125Q10Q18Q11Q12Q1=f1O2g001cf1Q1UO2O2pB1000pB1125f0f6f5O2pB2128S4FO3O6Q1`Q1:Q10O1Q1;Q1:Q10O1Q1<Q1=Q1=O2Q31Q1;Q1:Q10O1Q1<Q1ZQ1=Q1UO2S4GQ1=O2Q1\Q10Q1VQ1WQ1]Q1=Q1UO2O2Q31O3S4HQ1;Q1:Q10O1Q1<Q1ZQ4GQ1UO2S4IQ1=O2Q1\Q10Q1VQ1WQ1]Q4GQ1UO2O2Q4HO3S4JQ1;Q1:Q10O1Q1<Q1ZQ4IQ1UO2S4KQ1=O2Q1\Q10Q1VQ1WQ1]Q4IQ1UO2O2Q4JO3S4LQ1;Q1:Q10O1Q1<Q1ZQ4KQ1UO2S4MQ1=O2Q1\Q10Q1VQ1WQ1]Q4KQ1UO2O2Q4LO3S4NQ1;Q1:Q10O1Q1<Q1ZQ4MQ1UO2S4OQ1=O2Q1\Q10Q1VQ1WQ1]Q4MQ1UO2O2Q4NO3S4PQ1;Q1:Q10O1Q1<Q1ZQ4OQ1UO2S4QQ1=O2Q1\Q10Q1VQ1WQ1]Q4OQ1UO2O2Q4PO3S4RQ1;Q1:Q10O1Q1<Q1ZQ4QQ1UO2S4SQ1=O2Q1\Q10Q1VQ1WQ1]Q4QQ1UO2O2Q4RO3S4TQ1;Q1:Q10O1Q1<Q1ZQ4SQ1UO2S4UQ1=O2Q1\Q10Q1VQ1WQ1]Q4SQ1UO2O2Q4TO3S4VQ1;Q1:Q10O1Q1<Q1ZQ4UQ1UO2S4WQ1=O2Q1\Q10Q1VQ1WQ1]Q4UQ1UO2O2Q4VO3S4XQ1;Q1:Q10O1Q1<Q1ZQ4WQ1UO2S4YQ1=O2Q1\Q10Q1VQ1WQ1]Q4WQ1UO2O2Q4XO3S4ZQ1;Q1:Q10O1Q1<Q1ZQ4YQ1UO2S4[Q1=O2Q1\Q10Q1VQ1WQ1]Q4YQ1UO2O2Q4ZO3S4\Q1;Q1:Q10O1Q1<Q1ZQ4[Q1UO2S4]Q1=O2Q1\Q10Q1VQ1WQ1]Q4[Q1UO2O2Q4\O3S4^Q1;Q1:Q10O1Q1<Q1ZQ4]Q1UO2S4_Q1=O2Q1\Q10Q1VQ1WQ1]Q4]Q1UO2O2Q4^O3S4`Q1;Q1:Q10O1Q1<Q1ZQ4_Q1UO2S4aQ1=O2Q1\Q10Q1VQ1WQ1]Q4_Q1UO2O2Q4`O3S4bQ1;Q1:Q10O1Q1<Q1ZQ4aQ1UO2S4cQ1=O2Q1\Q10Q1VQ1WQ1]Q4aQ1UO2O2Q4bO3S4dQ1;Q1:Q10O1Q1<Q1ZQ4cQ1UO2S4eQ1=O2Q1\Q10Q1VQ1WQ1]Q4cQ1UO2O2Q4dO3S4fQ1;Q1:Q10O1Q1<Q1ZQ4eQ1UO2S4gQ1=O2Q1\Q10Q1VQ1WQ1]Q4eQ1UO2O2Q4fO3S4hQ1;Q1:Q10O1Q1<Q1ZQ4gQ1UO2S4iQ1=O2Q1\Q10Q1VQ1WQ1]Q4gQ1UO2O2Q4hO3S4jQ1@Q1BQ1UQ1YQ1ZQ4iQ1UO2Q1\Q10Q1VQ1WQ1]Q4iQ1UO2O2Q4jO3O5n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q3VO3eQ2~g018Gf5Q1UQ4FO3O6i2;1npB012;f0O1i2<1bi2=1rn10212<12=0102111291112;pB212<pB212=Q2yg018jS4kQ1BQ1UQ1YQ2wQ2xO5O6Q2sQ4kQ1AQ1BO1Q1UQ1YQ2qQ2rO5O6Q2mQ4kQ1CQ1UQ1YQ2kQ2lO5O6Q2gQ4kQ1DQ1UQ1YQ2eQ2fO5O6Q2aQ4kQ1EQ1UQ1YQ2_Q2`O5O6Q2[Q4kQ1FQ1UQ1YQ2YQ2ZO5O6Q2UQ4kQ1GQ1UQ1YQ2SQ2TO5O6Q2OQ4kQ1HQ1UQ1YQ2MQ2NO5O6Q2IQ4kQ1IQ1UQ1YQ2GQ2HO5O6Q2CQ4kQ1JQ1UQ1YQ2AQ2BO5O6Q2=Q4kQ1KQ1UQ1YQ2;Q2<O5O6Q27Q4kQ1LQ1UQ1YQ25Q26O5O6Q21Q4kQ1MQ1UQ1YQ1~Q20O5O6Q1zQ4kQ1NQ1UQ1YQ1xQ1yO5O6Q1tQ4kQ1OQ1UQ1YQ1rQ1sO5O6Q1nQ4kQ1PQ1UQ1YQ1lQ1mO5O6Q1hQ4kQ1QQ1UQ1YQ1fQ1gO5O6Q1dQ4kQ1RQ1UQ1YQ1bQ1cO5O6Q1_Q4kQ1SQ1UQ1YQ1[Q1^O5O6Q1@Q1AQ1TO1Q1UQ1Yf1Q1?Q10O1O5Q4kQ1TQ1UQ1Yf1Q1?Q10O1O5O6Q1`Q1:Q10O1g01:Sf1O1Q1\Q10Q1VQ1Wf1O2Q1?Q10O1O3O3ei2>2HxpB012>i2?1xpB012?o").
Qed.
Lemma dec_digits_step : forall x, (10 <= x < 2^64)%Z -> dec_digits x = dec_digits (x / 10) ++ [48 + x mod 10]%Z.
Proof.
  intros x Hx. unfold dec_digits at 1. change 20%nat with (S 19). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold dec_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  apply Z.lt_trans with (2^64)%Z; [lia|]. vm_compute. reflexivity.
Qed.
Lemma digits_aux_length : forall f b d y acc, (length (digits_aux f b d y acc) <= f + length acc)%nat.
Proof.
  induction f as [|f IH]; intros b d y acc; [cbn; lia|]. rewrite digits_aux_S.
  destruct (y =? 0)%Z; [cbn; lia|]. specialize (IH b d (y / b)%Z (d (y mod b)%Z :: acc)). cbn [length] in IH. lia.
Qed.
Lemma dec_digits_length : forall x, (length (dec_digits x) <= 20)%nat.
Proof. intros x. unfold dec_digits. pose proof (digits_aux_length 20 10 (fun v => 48 + v)%Z x []) as L. cbn [length Nat.add] in L. exact L. Qed.
Lemma dec_digits_range : forall x, Forall (fun c => 48 <= c < 58)%Z (dec_digits x).
Proof.
  intros x. unfold dec_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 58)%Z acc -> Forall (fun c => 48 <= c < 58)%Z (digits_aux f 10 (fun v => 48 + v)%Z y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. pose proof (Z.mod_pos_bound y 10 ltac:(lia)). lia. }
  apply G. constructor.
Qed.

Lemma rw_CB_length : forall m A n (bs : list byte), rw_cells psegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[[H _] _] _]. exact H. Qed.
Lemma upd_firstn_part : forall {X} (l : list X) i x n, (n <= i < length l)%nat -> firstn n (upd l i x) = firstn n l.
Proof.
  intros X l i x n H. rewrite upd_firstn_skipn by lia. rewrite firstn_app, firstn_firstn, length_firstn.
  replace (Nat.min n i) with n by lia. replace (n - Nat.min i (length l))%nat with 0%nat by lia. cbn. apply app_nil_r.
Qed.
Lemma upd_skipn_at : forall {X} (l : list X) i x, (i < length l)%nat -> skipn i (upd l i x) = x :: skipn (S i) l.
Proof.
  intros X l i x H. rewrite upd_firstn_skipn by lia. rewrite skipn_app, length_firstn.
  replace (Nat.min i (length l)) with i by lia. rewrite Nat.sub_diag, skipn_all2 by (rewrite length_firstn; lia). reflexivity.
Qed.

Lemma hex_digits_0 : forall l, hex_digits l 0 = [].
Proof. reflexivity. Qed.
Lemma hex_digits_step : forall l x, (0 < x < 2^64)%Z ->
  hex_digits l x = hex_digits l (x / 16) ++ [Z.lor (znth XDIGITS (x mod 16)) l].
Proof.
  intros l x Hx. unfold hex_digits at 1. change 16%nat with (S 15). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold hex_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  change (16 * 16 ^ Z.of_nat 15)%Z with (2^64)%Z. lia.
Qed.
Lemma hex_digits_length : forall l x, (length (hex_digits l x) <= 16)%nat.
Proof. intros l x. unfold hex_digits. pose proof (digits_aux_length 16 16 (fun v => Z.lor (znth XDIGITS v) l) x []) as L. cbn [length Nat.add] in L. exact L. Qed.
Lemma hexchar_ok0 : forall n, (0 <= n < 0 + Z.of_nat 16)%Z -> ((48 <=? Z.lor (znth XDIGITS n) 0) && (Z.lor (znth XDIGITS n) 0 <? 103))%Z = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma hexchar_ok32 : forall n, (0 <= n < 0 + Z.of_nat 16)%Z -> ((48 <=? Z.lor (znth XDIGITS n) 32) && (Z.lor (znth XDIGITS n) 32 <? 103))%Z = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma hexchar_range : forall l v, (l = 0 \/ l = 32)%Z -> (0 <= v < 16)%Z -> (48 <= Z.lor (znth XDIGITS v) l < 103)%Z.
Proof.
  intros l v [-> | ->] Hv.
  - pose proof (hexchar_ok0 v ltac:(cbn; lia)) as E. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
  - pose proof (hexchar_ok32 v ltac:(cbn; lia)) as E. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.
Lemma hex_digits_range : forall l x, (l = 0 \/ l = 32)%Z -> Forall (fun c => 48 <= c < 103)%Z (hex_digits l x).
Proof.
  intros l x Hl. unfold hex_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 103)%Z acc -> Forall (fun c => 48 <= c < 103)%Z (digits_aux f 16 (fun v => Z.lor (znth XDIGITS v) l) y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. apply hexchar_range; [exact Hl|]. pose proof (Z.mod_pos_bound y 16 ltac:(lia)). lia. }
  apply G. constructor.
Qed.

Lemma ift : forall (X : Type) (a b : X), (if true then a else b) = a. Proof. reflexivity. Qed.
Lemma iff : forall (X : Type) (a b : X), (if false then a else b) = b. Proof. reflexivity. Qed.


Lemma sx32_int : forall (slot : word) i, (-2^31 <= i < 2^31)%Z -> (bv_unsigned slot mod 2^32 = i mod 2^32)%Z ->
  sx32 slot = Z_to_bv 64 (i mod 2^64).
Proof.
  intros slot i Hi E. unfold sx32. rewrite Z_to_bv_mod64. apply Z_to_bv_eqm. f_equal.
  change (2^32)%Z with 4294967296%Z in E.
  rewrite swrap32_eq. rewrite <- Zplus_mod_idemp_l, E, Zplus_mod_idemp_l.
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma zx32_uint : forall (slot : word) u, (bv_unsigned slot mod 2^32 = u)%Z -> zx32 slot = Z_to_bv 64 u.
Proof. intros slot u E. unfold zx32. rewrite E. reflexivity. Qed.

Lemma land_land_same : forall a m, Z.land (Z.land a m) m = Z.land a m.
Proof. intros. rewrite <- Z.land_assoc, Z.land_diag. reflexivity. Qed.


Lemma le8_of_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.
Lemma cb8_c8_in : forall m A pre post bs, rw_cells psegs m A (pre ++ CB 8 bs :: post) -> rw_cells psegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite le8_of_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Ltac c8ify H := lazymatch type of H with rw_cells _ ?m ?A ?cs =>
  let rec go pre l := lazymatch l with
     | CB 8 ?b :: ?post => apply (cb8_c8_in m A pre post b) in H; cbn [app] in H
     | ?c :: ?l' => go constr:(pre ++ [c]) l'
     | [] => idtac end in
  go constr:(@nil cell) cs end.


Lemma printf_loop_S : forall {St : Type} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fuel s args cnt,
  printf_loop OUT OUTFP (S fuel) s args cnt =
      match s with
      | [] => munr
      | c :: _ =>
        if (c =? 0)%Z then mret cnt else
        let lit := lit_run s in
        let l := zlength lit in
        let s1 := skipn (Datatypes.length lit) s in
        match s1 with
        | [] => munr
        | c1 :: s2 =>
          if ((c1 =? 37) && match s2 with [] => true | c2 :: _ => (c2 =? 37) end)%Z
          then munr
          else if (0 <? l)%Z then
            (if (INT_MAX - cnt <? l)%Z then munr
             else OUT lit ;;; printf_loop OUT OUTFP fuel s1 args (cnt + l))
          else
            match parse_dir s2, args with
            | Some (d, s3), a :: args' =>
                OUT [] ;;;
                cnt' <- conv OUT OUTFP cnt d a ;;
                printf_loop OUT OUTFP fuel s3 args' cnt'
            | _, _ => munr
            end
        end
      end.
Proof. reflexivity. Qed.
Lemma fp_calls_S : forall fuel s args,
  fp_calls (S fuel) s args =
    match s with
    | [] => []
    | c :: _ =>
      if (c =? 0)%Z then [] else
      let lit := lit_run s in
      let s1 := skipn (Datatypes.length lit) s in
      if (0 <? zlength lit)%Z then fp_calls fuel s1 args
      else match s1 with
           | _ :: s2 =>
             match parse_dir s2, args with
             | Some (d, s3), a :: args' =>
                 match a with
                 | PA_g dd =>
                     let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                     (dd, d_w d, d_p d, fl, d_t d) :: fp_calls fuel s3 args'
                 | _ => fp_calls fuel s3 args'
                 end
             | _, _ => []
             end
           | _ => []
           end
    end.
Proof. reflexivity. Qed.

Lemma In_firstn_w : forall {A} (x : A) n l, In x (firstn n l) -> In x l.
Proof. intros A x n l. revert n. induction l as [|y l IH]; intros [|n] H; cbn in H; try contradiction. destruct H as [->|H]; [left; reflexivity | right; eapply IH; exact H]. Qed.
Lemma In_skipn_w : forall {A} (x : A) n l, In x (skipn n l) -> In x l.
Proof. intros A x n l. revert n. induction l as [|y l IH]; intros [|n] H; cbn in H; try contradiction; [exact H|]. right. eapply IH. exact H. Qed.
Lemma Forall_sub : forall {A} (P : A -> Prop) (l : list A) n k, Forall P l -> Forall P (firstn n (skipn k l)).
Proof.
  intros A P l n k H. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall P l) H).
  eapply In_skipn_w. eapply In_firstn_w. exact Hx.
Qed.
Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof. intros. unfold zb. rewrite firstn_map. reflexivity. Qed.
Lemma zb_skipn : forall n l, zb (skipn n l) = skipn n (zb l).
Proof. intros. unfold zb. rewrite skipn_map. reflexivity. Qed.
Lemma bytes_at_sub : forall m A (l : list byte) k n,
  bytes_at psegs m A l -> (k <= length l)%nat ->
  bytes_at psegs m (A + Z.of_nat k) (firstn n (skipn k l)).
Proof.
  intros m A l k n H Hk.
  rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [_ H]. rewrite length_firstn, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn n (skipn k l)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.


Definition dir_tyok (d : dir) : Prop :=
  (conv_type (d_t d) = Some (d_ty d) /\ d_t d <> 122%Z) \/ (d_t d = 117%Z /\ d_ty d = T_SIZET).

Lemma conv_state_tyok : forall s2 ty ps n, conv_state s2 = Some (ty, ps, n) ->
  let t := nth (n - 1)%nat s2 0%Z in (conv_type t = Some ty /\ t <> 122%Z) \/ (t = 117%Z /\ ty = T_SIZET).
Proof.
  intros s2 ty ps n CS. destruct (conv_state_cases _ _ _ _ CS) as [(t & s' & -> & NE & CT & _ & ->) | (t2 & s' & -> & CZ & _ & ->)]; cbn.
  - left. split; [exact CT | exact NE].
  - right. exact (conv_type_z_inv _ _ CZ).
Qed.

Lemma parse_dir_conv_type : forall s d rest, parse_dir s = Some (d, rest) -> dir_tyok d.
Proof.
  intros s d rest PD. destruct (parse_dir_shape _ _ _ PD) as (_ & SH). destruct (parse_flags s 0) as [fl0 s1'].
  destruct SH as (_ & c1 & s1b & _ & _ & s2 & _ & c2 & s2b & _ & ps & n & PX). unfold dir_tyok.
  destruct PX as [(_ & _ & _ & CS & Ht & _) | (_ & _ & c3 & s3b & _ & _ & s3 & _ & CS & Ht & _)]; rewrite Ht; exact (conv_state_tyok _ _ _ _ CS).
Qed.

Lemma parse_dir_xp : forall s d rest, parse_dir s = Some (d, rest) ->
  ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z.
Proof.
  intros s d rest PD. destruct (parse_dir_shape _ _ _ PD) as (_ & SH). destruct (parse_flags s 0) as [fl0 s1'].
  destruct SH as (_ & c1 & s1b & _ & _ & s2 & _ & c2 & s2b & _ & ps & n & PX).
  destruct PX as [(_ & Hp & Hx & _) | (_ & Hx & c3 & s3b & _ & _ & s3 & G & _)].
  - left. split; [exact Hx | exact Hp].
  - right. split; [exact Hx|]. eapply getint_some_range; [|exact G]. unfold INT_MAX. lia.
Qed.


Lemma dir_ps_cases : forall d, dir_tyok d ->
  (dir_ps d = 0%Z /\ conv_type (d_t d) = Some (d_ty d)) \/ (dir_ps d = ZTPRE /\ d_t d = 117%Z /\ d_ty d = T_SIZET).
Proof.
  intros d [[CT NE] | [Ht Hty]]; unfold dir_ps, PrintfModel.T_SIZET, OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_printf_iface.F_pop_arg.T_SIZET.
  - left. pose proof (conv_type_ty _ _ CT) as TY. destruct (Z.eqb_spec (d_ty d) 20); [lia|]. split; [reflexivity | exact CT].
  - right. rewrite Hty. cbn. auto.
Qed.


Lemma c8_read4 : forall m A pre (w : word) post a,
  rw_cells psegs m A (pre ++ C8 w :: post) -> a = wa (A + Z.of_nat (cells_size pre)) ->
  ov_read_bytes psegs m a 4 = Some (le4 w).
Proof.
  intros m A pre w post a H ->.
  apply (proj1 (rw_cells_app psegs m A pre (C8 w :: post))) in H. destruct H as [_ H].
  pose proof (rw_cells_bytes_at' _ _ _ _ H) as Hb. cbn [cells_bytes cbytes] in Hb.
  pose proof (bytes_at_ov_read psegs m _ _ 0 4 Hb) as R. rewrite Z.add_0_r in R.
  rewrite R. 2:{ cbn [skipn]. rewrite length_app, length_le8. lia. }
  change (skipn 0 (le8 w ++ cells_bytes post)) with (le8 w ++ cells_bytes post).
  rewrite firstn_app, length_le8. change (4 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r, firstn4_le8. reflexivity.
Qed.

Lemma bytes_at_nil : forall m a, (0 <= a)%Z -> (a <= 2^64)%Z -> bytes_at psegs m a [].
Proof. intros m a H0 H1. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^63)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  
  Hypothesis HA : (A + zlength fmt <= 163840)%Z.          
  
  Hypothesis SEP_F : ((0x29108 <= Fp /\ Fp + 232 <= 370424) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((370432 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.

  Notation sfx := (sfx fmt).
  Definition ctx_all : unit :=
    let _ := (ra, q, gp, tp, s0e, s1e, s2e, s3e, s4e, s5e, s6e, s7e, s8e, s9e, s10e, s11e, F, fc0, m0,
              lo, canary, A, fmt, AP, VA, slots, nla, nlt) in tt.

  
  Definition W : list (Z * Z) := [(lo, q); (AP, AP + 8); (Fp, Fp + 232); (B, B + BS)]%Z.
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).

  Definition Fokd (F1 F2 : bvmap 5 word) : Prop := forall k : reg, bv_unsigned k <> 10%Z -> reg_get F2 k = reg_get F1 k.
  Definition Fok (Ft : bvmap 5 word) : Prop := forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k.
  Lemma Fok_refl : Fok F. Proof. intros k _. reflexivity. Qed.
  Lemma Fok_trans : forall F1 F2, Fok F1 -> (forall k : reg, bv_unsigned k <> 10%Z -> reg_get F2 k = reg_get F1 k) -> Fok F2.
  Proof. intros F1 F2 H1 H2 k Hk. rewrite (H2 k Hk). apply H1. exact Hk. Qed.

  Definition POST : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (apv : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch W m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
      /\ frm0 fc' /\ Fok Ft
      /\ stk psegs m' lo q
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ rw_cells psegs m' AP [C8 apv]
      /\ (0 <= r <= INT_MAX)%Z.

  
  Definition hi_cells : list cell :=
    [C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].

  
  Definition lo_cells (pfx s2s za pl plp l10n alo ahi : word) (j128 : list byte) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 75913); C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364);
     C8 alo; C8 ahi; CB 24 j128].

  
  Definition finv (m : word -> option byte) : Prop :=
    mem_inv psegs m /\ munch W m0 m /\ wmono psegs m0 m
    /\ rw_cells psegs m (q + -112) hi_cells
    /\ stk psegs m lo (q + -544)
    /\ bytes_at psegs m A (zb fmt)
    /\ va_area m VA slots
    /\ rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 canary].
  
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  
  Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
  Ltac zst := hush; seps; zstep; try (fix_litstore; mem_after_store_opt); hush.

  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let BY := fresh "BY" in let VAA := fresh "VAA" in let SSP1 := fresh "SSP1" in let SSP2 := fresh "SSP2" in
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (zb_length fmt) as LT;
         lazymatch goal with _ : length (zb fmt) = length fmt, _ : length (zb fmt) = length fmt |- _ => clear LT | _ => idtac end);
    try (let LT := fresh "LU" in pose proof (u64s_length slots) as LT;
         lazymatch goal with _ : length (u64s slots) = _, _ : length (u64s slots) = _ |- _ => clear LT | _ => idtac end);
    unfold zlength in *; hush.
  Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Ltac mk_finv := unfold finv, W, hi_cells, got_ssp, ssp_guard, va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.

  
  Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).

  Lemma u8_lit : forall c, (0 <= c < 256)%Z -> bv_unsigned (Z_to_bv 8 c) = c.
  Proof. intros c Hc. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.
  Lemma fmt_rng : forall i, (0 <= i < zlength fmt)%Z -> (0 <= znth fmt i < 256)%Z.
  Proof. intros i Hi. exact (Forall_znth _ fmt i HF Hi). Qed.
  
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).

  
  Ltac rd_fmt idx :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;
        
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.

  
  Lemma states0_bytes : forall m, mem_inv psegs m -> bytes_at psegs m 0x13144 (zb STATES0).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  
  Lemma states0_read : forall m t ty, mem_inv psegs m -> conv_type t = Some ty ->
    ov_read_bytes psegs m (wa (t + 78148 + -65)) 1 = Some [Z_to_bv 8 ty].
  Proof.
    clear. intros m t ty MI CT. pose proof (conv_type_range t ty CT) as R.
    rewrite <- (states0_conv t ty CT).
    eapply (zbytes_read m 0x13144 STATES0 (t - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
  Qed.
  
  Lemma states0_read_z : forall m t, mem_inv psegs m -> t = 122%Z ->
    ov_read_bytes psegs m (wa (t + 78148 + -65)) 1 = Some [Z_to_bv 8 ZTPRE].
  Proof.
    clear. intros m t MI ->.
    eapply (zbytes_read m 0x13144 STATES0 (122 - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
  Qed.
  
  Lemma states6_bytes : forall m, mem_inv psegs m -> bytes_at psegs m 0x132a0 (zb STATES6).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma states6_read : forall m t ty a, mem_inv psegs m -> conv_type_z t = Some ty ->
    a = wa (t + 78496 + -65) ->
    ov_read_bytes psegs m a 1 = Some [Z_to_bv 8 ty].
  Proof.
    clear. intros m t ty a MI CT ->. destruct (conv_type_z_inv t ty CT) as [-> ->].
    eapply (zbytes_read m 0x132a0 STATES6 (117 - 65)); [apply states6_bytes; exact MI | change (zlength STATES6) with 58%Z; lia | f_equal; lia].
  Qed.

  
  Definition NULLSLACK : list Z := [0; 0; 0; 0; 0; 0]%Z.
  Lemma nullstr_bytes : forall m, mem_inv psegs m -> bytes_at psegs m A_NULLSTR (zb NULLSTR ++ Z_to_bv 8 0 :: zb NULLSLACK).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { unfold A_NULLSTR. lia. } { unfold A_NULLSTR. cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma nullstr_arg_ok : forall m (w : word), mem_inv psegs m -> bv_unsigned w = 0%Z ->
    exists slack : list byte,
        bytes_at psegs m A_NULLSTR (zb NULLSTR ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256)%Z NULLSTR
        /\ ((- (A_NULLSTR + zlength NULLSTR + 1)) mod 8 <= zlength slack)%Z
        /\ (A_NULLSTR + zlength NULLSTR + 1 + zlength slack <= lo \/ q <= A_NULLSTR)%Z
        /\ (A_NULLSTR + zlength NULLSTR + 1 + zlength slack <= Fp \/ Fp + 232 <= A_NULLSTR)%Z
        /\ (A_NULLSTR + zlength NULLSTR + 1 + zlength slack <= B \/ B + BS <= A_NULLSTR)%Z.
  Proof.
    clear - GLO LO SEP_F SEP_B HAP. intros m w MI _. exists (zb NULLSLACK). split; [apply nullstr_bytes; exact MI|].
    replace NULLSTR with [40; 110; 117; 108; 108; 41]%Z by (vm_compute; reflexivity).
    unfold NULLSLACK, A_NULLSTR, GLOBALS_TOP, PC_DEPTH in *. unfold zlength. cbn [zb map length Z.of_nat Pos.of_succ_nat Pos.succ].
    split; [repeat constructor|]. lia.
  Qed.

  
  Definition PFXSTR : list Z := [45; 43; 32; 32; 32; 48; 88; 48; 120]%Z.
  Lemma pfx_bytes : forall m, mem_inv psegs m -> bytes_at psegs m 66213 (zb PFXSTR).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma pfx_sub : forall m k n, mem_inv psegs m -> (k + n <= 9)%nat ->
    bytes_at psegs m (66213 + Z.of_nat k) (zb (firstn n (skipn k PFXSTR))).
  Proof.
    clear. intros m k n MI Hk. rewrite zb_firstn, zb_skipn. apply bytes_at_sub; [apply pfx_bytes; exact MI|]. cbn. lia.
  Qed.
  Lemma xdigits_bytes : forall m, mem_inv psegs m -> bytes_at psegs m 78612 (zb XDIGITS).
  Proof.
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma xdigits_read : forall m v, mem_inv psegs m -> (0 <= v < 16)%Z ->
    ov_read_bytes psegs m (wa (78612 + v)) 1 = Some [Z_to_bv 8 (znth XDIGITS v)].
  Proof.
    clear. intros m v MI Hv. eapply (zbytes_read m 78612 XDIGITS v); [apply xdigits_bytes; exact MI | change (zlength XDIGITS) with 16%Z; lia | reflexivity].
  Qed.

  
  Definition JT1 : list Z := [52; 2; 1; 0; 180; 2; 1; 0; 212; 3; 1; 0; 180; 2; 1; 0; 52; 2; 1; 0; 52; 2; 1; 0; 52; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 152; 4; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 52; 4; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 52; 2; 1; 0; 180; 2; 1; 0; 244; 3; 1; 0; 132; 2; 1; 0; 52; 2; 1; 0; 52; 2; 1; 0; 52; 2; 1; 0; 180; 2; 1; 0; 132; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 224; 2; 1; 0; 128; 3; 1; 0; 44; 3; 1; 0; 32; 4; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 204; 2; 1; 0; 180; 2; 1; 0; 188; 3; 1; 0; 180; 2; 1; 0; 180; 2; 1; 0; 52; 4; 1; 0]%Z.
  Lemma jt1_bytes : forall m, mem_inv psegs m -> bytes_at psegs m 77820 (zb JT1).
  Proof.
    ltac2:(KReplay.run1 (kr_t_F_printf_core_common ()) [] "p%1p'2g01<4S10g01<WS11g00fNS12Q12Q12Q12Q12Q12g005jS13O1O1S14O1S15O1O1O1S16O1S17O1g00;gQ10Q11Q15O1O1S18O1pB1000g01=5g01>JS19f0O2g01?_Q19f1g005LS1:Q12Q12g00eiS1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q12Q1;Q14O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1<g01A8S1=g01BWS1>O1f0g00GUS1?g00W:S1@O1g006iS1AQ1@O1g00]4S1Bg0000S1CO1g00]RS1DQ1CO1g00bJS1Eg00^TS1FQ1CO1g00_?S1Gg00_^S1HQ1Hg00`>S1Ig00bnS1JQ1Cg00g3S1KQ1Cg001ES1LO2g00n1S1MQ1KQ1CQ1<O2S1NO4g00gVS1OO7g00hXQ1FQ1CO1Q1IO2S1Pg00i:f0f2g00IMS1Qg00ilS1Rg00jLS1SO2S1Tg006OS1UQ1Rg00jlf0f2O2Q1SO3dg00kXQ1CQ1Lf1O3O4S1Vi204__ffpB2120i218__varmappB2121i225__witpB2122g000iS1WQ1LQ1<O2f0i237__arithpB2123g00LEQ1Wg00MjS1XQ1<g00NGS1Yg009]S1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1ZQ1Zg00H5O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1[O1S1\O2S1]g01DBQ1:Q12Q13O1O1S1^Q1:Q16O1S1_O2S1`O2Q1WQ1XQ1<Q1:Q12Q12Q12Q12Q12Q1;Q1;Q13O1O1O1O1O1O1O1O1S1aO2S1bQ1`O2S1cg00NgQ1CQ1CQ1WQ1Cf0i241xpB0124Q1WQ1CQ1Cg01D_Q1Wf1f0O2O1i251ypB0125pB0124Q1]Q1bg00PLQ1CQ1CQ1CQ1CQ1CQ1CQ1XQ1Cf0pB0124Q1Cf0pB0124Q1Cf0pB0124Q1XQ1CQ1CQ1QQ1Cg01E=Q1CQ1Cg01E`Q1Xf1f0O2O4O2i261mpB0126i271npB0127Q1<Q1<Q1QQ1CQ1<O2Q1\Q1ag00R9g0046S1dQ1CQ1CQ1CQ1YQ1YQ1Cf0pB0124Q1Cf0pB0124Q1dQ1QQ1CQ1Yf0O1O2pB0124Q1[Q1aQ1QQ1CQ1aO2O<OBQ1`Q1`Q1QQ1CQ1`O2O<g01FDQ1^Q1_O2g001cS1eQ1LQ1^O2Q1WQ1LQ1_O2Q1eQ1LQ1`O2pB1000pB1000Q1WQ1LQ1^O2S1fg01FlS1gg01GHQ1^Q1_f1O3pB0000i282HapB0128Q1fQ1gQ1WQ1LQ1`O2pB1000pB1128Q1?Q1@O1Q1AQ1@O1Q1BQ1CO1Q1DQ1CO1Q1EQ1FQ1CO1Q1GQ1HQ1HQ1IQ1JQ1Cg00eFQ1CQ1NQ1KQ1CQ1aO2O3Q1Mg01GlQ1CQ1KQ1CQ1^O2Q17O3O4Q1OO7Q1PQ1VpB2120pB2121pB2122Q1cf0pB2123i296__sat0pB2129i2:6__sat1pB212:O4Q1WQ1XQ1<Q1Yg00?]Q18Q1=Q1>O1O2O1O2Q1`O2eg01HOQ19Q1=Q1>O1Q1<Q1TQ1UQ1Rg01IoQ19Q1<Q1=Q1>O1O3Q1SO3dO4O8i2;2MIpB012;pB0126o").
Qed.
  Lemma jt1_read_lit : forall m (t : Z) bs, mem_inv psegs m -> (65 <= t <= 120)%Z ->
    firstn 4 (skipn (Z.to_nat (4 * (t - 65))) (zb JT1)) = bs ->
    ov_read_bytes psegs m (wa (77820 + 4 * (t - 65))) 4 = Some bs.
  Proof.
    clear. intros m t bs MI Ht <-.
    pose proof (bytes_at_ov_read psegs m 77820 (zb JT1) (Z.to_nat (4 * (t - 65))) 4 (jt1_bytes m MI)) as R.
    rewrite Z2Nat.id in R by lia. apply R.
    rewrite zb_length. cbn [length JT1]. lia.
  Qed.
  Lemma jt1_read_s : forall m t, mem_inv psegs m -> t = 115%Z -> ov_read_bytes psegs m (wa (77820 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 204; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0].
  Proof. clear. intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_d : forall m t, mem_inv psegs m -> (t = 100 \/ t = 105)%Z -> ov_read_bytes psegs m (wa (77820 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 132; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0].
  Proof. clear. intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma jt1_read_u : forall m t, mem_inv psegs m -> t = 117%Z -> ov_read_bytes psegs m (wa (77820 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 188; Z_to_bv 8 3; Z_to_bv 8 1; Z_to_bv 8 0].
  Proof. clear. intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_x : forall m t, mem_inv psegs m -> (t = 120 \/ t = 88)%Z -> ov_read_bytes psegs m (wa (77820 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 52; Z_to_bv 8 4; Z_to_bv 8 1; Z_to_bv 8 0].
  Proof. clear. intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma conv_type_dbl : forall t, conv_type t = Some T_DBL -> False.
  Proof.
    clear. intros t CT. unfold conv_type, T_PTR, T_INT, T_UINT, T_DBL in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c; [discriminate CT|] end. discriminate CT.
  Qed.
  Lemma jt1_read_fp : forall m t, mem_inv psegs m -> conv_type t = Some T_DBL -> ov_read_bytes psegs m (wa (77820 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 52; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0].
  Proof. clear. intros m t MI CT. exfalso. exact (conv_type_dbl t CT). Qed.

  Lemma dir_tyok_cases : forall d, dir_tyok d ->
    (d_ty d = T_PTR /\ d_t d = 115%Z) \/ (d_ty d = T_INT /\ (d_t d = 100 \/ d_t d = 105)%Z) \/ (d_ty d = T_UINT /\ (d_t d = 117 \/ d_t d = 120 \/ d_t d = 88)%Z) \/ (d_ty d = T_SIZET /\ d_t d = 117%Z).
  Proof.
    clear. intros d [[CT _] | [Ht Hty]]; [|right; right; right; auto].
    unfold conv_type in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [injection CT as <-|] end; try discriminate CT;
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      auto 10.
  Qed.
  Lemma conv_type_cases : forall t ty, conv_type t = Some ty ->
    (ty = T_PTR /\ t = 115%Z) \/ (ty = T_INT /\ (t = 100 \/ t = 105)%Z) \/ (ty = T_UINT /\ (t = 117 \/ t = 120 \/ t = 88)%Z) \/ (ty = T_DBL).
  Proof.
    clear. intros t ty CT. unfold conv_type in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [injection CT as <-|] end; try discriminate CT;
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      subst; auto 10.
  Qed.

  
  Lemma fl_shl50 : forall fl, (0 <= fl < 131072)%Z ->
    (Z.land (Z.shiftl fl 50) 18446744073709551615 < 9223372036854775808 <-> Z.land fl 8192 = 0)%Z.
  Proof.
    clear. intros fl Hfl. rewrite Z.shiftl_mul_pow2 by lia.
    change 8192%Z with (2^13)%Z. rewrite zb_land_pow2 by lia.
    change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
    split; intros H; Z.div_mod_to_equations; nia.
  Qed.
  Lemma nzmask_bits' : forall n, (0 <= n < 0 + Z.of_nat 64)%Z -> Bool.eqb (Z.testbit 18446744073709486079 n) (negb (Z.testbit 65536 n)) = true.
  Proof. clear. apply Zrange_forallb. vm_compute. reflexivity. Qed.
  Lemma nzmask_eq : forall fl, (0 <= fl < 131072)%Z -> Z.land fl 18446744073709486079 = Z.land fl (Z.lnot 65536).
  Proof.
    clear. intros fl Hfl. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases n 64).
    - pose proof (nzmask_bits' n ltac:(cbn; lia)) as E. destruct (Z.testbit 18446744073709486079 n), (Z.testbit 65536 n); cbn in E; try discriminate; reflexivity.
    - replace (Z.testbit fl n) with false; [reflexivity|]. symmetry.
      destruct (Z.eq_dec fl 0) as [->|]; [apply Z.bits_0|]. apply Z.bits_above_log2; [lia|].
      apply Z.lt_le_trans with 17%Z; [apply Z.log2_lt_pow2; cbn in *; lia|lia].
  Qed.
  Lemma land_bound' : forall a m, (0 <= a)%Z -> (0 <= m)%Z -> (0 <= Z.land a m <= a)%Z.
  Proof.
    clear. intros a m Ha Hm. split; [apply Z.land_nonneg; left; exact Ha|].
    pose proof (Z.sub_land_same_l a m) as E.
    assert (0 <= Z.land a (Z.lnot m))%Z by (apply Z.land_nonneg; left; exact Ha). lia.
  Qed.

  
  Lemma sextw_small : forall p, (-2147483648 <= p < 2147483648)%Z -> bv_swrap 32 (Z.land p 18446744073709551615 + 0) = p.
  Proof.
    clear. intros p Hp. rewrite Z.add_0_r. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
    rewrite swrap32_eq.
    replace (p mod 2 ^ 64)%Z with (p + 2^64 * (- (p / 2^64)))%Z by (Z.div_mod_to_equations; lia).
    change (2^64)%Z with (4294967296 * 4294967296)%Z.
    set (kq := (- (p / (4294967296 * 4294967296)))%Z). clearbody kq. Z.div_mod_to_equations. nia.
  Qed.

  
  Lemma pad_test_xor : forall fl b, Z.land b 73728 = b ->
    (Z.land (Z.lxor fl b) 73728 =? 0)%Z = (Z.land fl 73728 =? b)%Z.
  Proof.
    clear. intros fl b Hb. rewrite land_lxor_distr, Hb.
    destruct (Z.eqb_spec (Z.lxor (Z.land fl 73728) b) 0) as [E|E]; destruct (Z.eqb_spec (Z.land fl 73728) b) as [E2|E2]; try reflexivity; exfalso.
    - apply E2. apply Z.lxor_eq. exact E.
    - apply E. rewrite E2. apply Z.lxor_nilpotent.
  Qed.

  
  Ltac the_mi k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.

  
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | lazymatch goal with |- @eq Z _ _ => zl | |- @eq nat _ _ => zl end | progress f_equal ].
  
  Tactic Notation "jump" tactic3(tac) := eapply evt_eq; [ | tac ]; [ mseq | .. ].
  Lemma implM_eq_ms : forall {X} (c : M St X) s Q ms ms', ms = ms' -> implM psegs c s Q ms' -> implM psegs c s Q ms.
  Proof. intros X c s Q ms ms' -> H. exact H. Qed.
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
    eapply implM_eq_ms; [ | tac ]; [ mseq | .. ].

  
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.

  
  Lemma sink_store : forall m st a (bs : list byte),
    SINK m st -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
    (a + Z.of_nat (length bs) <= Fp \/ Fp + 232 <= a)%Z -> (a + Z.of_nat (length bs) <= B \/ B + BS <= a)%Z ->
    SINK (write_to_mem m (wa a) bs) st.
  Proof.
    intros m st a bs HS Ha Hb D1 D2.
    apply (SFR [(a, a + Z.of_nat (length bs))]%Z m _ st HS).
    - apply munch_write; [apply munch_refl | lia | lia | cbn; lia].
    - apply wmono_write. apply wmono_refl.
    - constructor; [cbn; lia | constructor].
    - constructor; [cbn; lia | constructor].
  Qed.
  Lemma sink_call : forall Wc m m' st,
    SINK m st -> munch Wc m m' -> wmono psegs m m' ->
    Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv)%Z Wc ->
    Forall (fun iv => snd iv <= B \/ B + BS <= fst iv)%Z Wc ->
    SINK m' st.
  Proof. intros Wc m m' st HS MU WM D1 D2. exact (SFR Wc m m' st HS MU WM D1 D2). Qed.

  
  Lemma arg_ok_W : forall m m' w a, arg_ok Fp B BS m lo q AP w a -> munch W m m' -> arg_ok Fp B BS m' lo q AP w a.
  Proof.
    intros m m' w a H MU. destruct a as [s| |i|u|u|d]; cbn in H |- *; try exact H.
    destruct H as (slack & BYs & Hs & PAD & NZ & D1 & D2 & D3 & D4). exists slack.
    split; [|repeat (split; [assumption|]); assumption].
    eapply bytes_at_transport; [exact BYs | exact MU |].
    unfold W. cbn [disjoint_from]. rewrite length_app, zb_length. cbn [length]. unfold zlength in *. lia.
  Qed.
  Lemma args_ok_W : forall m m' ws args, args_ok Fp B BS m lo q AP ws args -> munch W m m' -> args_ok Fp B BS m' lo q AP ws args.
  Proof.
    intros m m' ws args. revert ws. induction args as [|a args IH]; intros ws H MU; [destruct ws; exact I|].
    cbn [args_ok] in H |- *.
    destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2]. split; [eapply arg_ok_W; eauto | apply IH; assumption].
  Qed.

  
  Definition lo_cells14 (pfx s2s za pl plp l10n : word) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 75913); C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364)].
  Lemma lo_split : forall m pfx s2s za pl plp l10n alo ahi j128,
    rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
    rw_cells psegs m (q + -544) (lo_cells14 pfx s2s za pl plp l10n) /\
    rw_cells psegs m (q + -544 + 112) [C8 alo; C8 ahi] /\ rw_cells psegs m (q + -544 + 128) [CB 24 j128].
  Proof.
    clear. intros. unfold lo_cells in H.
    apply (proj1 (rw_cells_app psegs m _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in H. destruct H as [H1 H2]. cbn [cells_size csize Nat.add app] in H2.
    change (Z.of_nat 112) with 112%Z in H2.
    apply (proj1 (rw_cells_app psegs m _ [_;_] _)) in H2. destruct H2 as [H2 H3]. cbn [cells_size csize Nat.add app] in H3.
    change (Z.of_nat 16) with 16%Z in H3.
    split; [exact H1|]. split; [exact H2|]. replace (q + -544 + 128)%Z with (q + -544 + 112 + 16)%Z by lia. exact H3.
  Qed.
  Lemma lo_join : forall m pfx s2s za pl plp l10n alo ahi j128,
    rw_cells psegs m (q + -544) (lo_cells14 pfx s2s za pl plp l10n) ->
    rw_cells psegs m (q + -544 + 112) [C8 alo; C8 ahi] -> rw_cells psegs m (q + -544 + 128) [CB 24 j128] ->
    rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128).
  Proof.
    clear. intros. unfold lo_cells.
    apply (proj2 (rw_cells_app psegs m _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)). split; [exact H|]. cbn [cells_size csize Nat.add app].
    change (Z.of_nat 112) with 112%Z.
    apply (proj2 (rw_cells_app psegs m _ [_;_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 16) with 16%Z. split; [exact H0|].
    replace (q + -544 + 112 + 16)%Z with (q + -544 + 128)%Z by lia. exact H1.
  Qed.

  
  Ltac transport_chunks segs m a bs ::=
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | lia | simpl_sizes; slia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Ltac transport_after_call segs m m' MU WM ::=
    let W := lazymatch type of MU with munch ?W _ _ => W end in
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : stk segs m ?loq ?hiq |- _ =>
        first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
              | clear H ]
    | H : munch ?Wq ?mq m |- _ =>
        first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
              | fail 100 "callee footprint not inside caller footprint" ]
    | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
    end.

  
  
  Lemma pop_arg_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (a0v k ty : Z) (slot x y : word),
    a0v = (q + -544 + 112)%Z ->
    rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] ->
    va_area m VA slots -> nth_error slots (Z.to_nat k) = Some slot -> (0 <= k)%Z ->
    rw_cells psegs m (q + -544 + 112) [C8 x; C8 y] ->
    stk psegs m lo (q + -544) ->
    mem_inv psegs m ->
    (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_printf_iface.F_pop_arg.T_SIZET)%Z ->
    evt psegs (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft' (ret_pc ra') fc None m' (seg_rom psegs)
                 /\ munch [(q + -544 - 16, q + -544); (AP, AP + 8); (q + -544 + 112, q + -544 + 112 + 16)]%Z m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ stk psegs m' lo (q + -544)
                 /\ rw_cells psegs m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))]
                 /\ rw_cells psegs m' (q + -544 + 112) [C8 (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_printf_iface.F_pop_arg.pop_arg_lo ty slot); C8 (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.F_printf_iface.F_pop_arg.pop_arg_hi ty slot y)]
                 /\ Fokd Ft Ft')
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a0v) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x23b18) fc None m (seg_rom psegs)).
  Proof.
    clear SFR SFL TOK HOUT HF.
    intros until y. intros -> APC VAA NTH Hk ARGC ST MI TY. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (va_area_bound _ _ _ VAA) as VB. unfold zlength in *.
    destruct (stk_split _ _ _ (q + -544 - 16) _ ST ltac:(lia)) as [ST1 ST2].
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Ea : bv_unsigned (Z_to_bv 64 (q + -544 + 112)) = (q + -544 + 112)%Z) by (apply unsigned_lit; lia).
    assert (Ep : bv_unsigned (Z_to_bv 64 AP) = AP) by (apply unsigned_lit; lia).
    assert (IL : (Z.to_nat k < length slots)%nat) by (apply nth_error_Some; rewrite NTH; discriminate).
    eapply evt_mono.
    { eapply (pop_arg_spec ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (q + -544 + 112)) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m VA slots k ty slot x y);
        rewrite ?Eq, ?Ea, ?Ep.
      all: first [exact ST2 | exact APC | exact VAA | exact NTH | exact ARGC | exact MI | exact TY | reflexivity | lia]. }
    cbv beta. intros ms' P. unfold pop_arg_post in P. rewrite !Eq, !Ea, !Ep in P.
    destruct P as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft' & m' & -> & MU & WM & MI' & ST' & APC' & ARGC' & VAA' & HF).
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
    split.
    { eapply stk_merge; [ eapply stk_transport_disjoint; [exact ST1 | exact MU | exact WM | cbn [disjoint_from]; lia] | exact ST' | lia ]. }
    split; [exact APC'|]. split; [exact ARGC'|]. exact HF.
  Qed.

  
  Lemma strnlen_callq : forall ra' t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (P n : Z) (buf : list byte),
    stk psegs m lo (q + -544) ->
    bytes_at psegs m P buf ->
    memchr_ok P 0 n buf ->
    mem_inv psegs m ->
    (P + Z.of_nat (length buf) <= lo \/ q <= P)%Z -> (0 < P < 2^64)%Z -> (0 <= n < 2^64)%Z ->
    evt psegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft (ret_pc ra') fc None m' (seg_rom psegs)
                 /\ munch [(q + -544 - 32, q + -544)]%Z m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ stk psegs m' lo (q + -544)
                 /\ bytes_at psegs m' P buf)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x27a28) fc None m (seg_rom psegs)).
  Proof.
    clear SFR SFL TOK HOUT HF.
    intros until buf. intros ST BUF OK MI SEP P0 Hn. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (bytes_at_bound _ _ _ _ BUF) as BB.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Ea : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
    assert (En : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
    eapply evt_mono.
    { eapply (strnlen_spec ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m buf lo);
        rewrite ?Eq, ?Ea, ?En.
      all: first [exact ST | exact BUF | exact OK | exact MI | lia]. }
    cbv beta. intros ms' PS. unfold strnlen_post in PS. rewrite !Eq, !Ea, !En in PS.
    destruct PS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & ST' & BUF').
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|]. exact BUF'.
  Qed.

  Lemma zb_nonul : forall s, Forall (fun c => 0 < c < 256)%Z s -> ~ In (Z_to_bv 8 0) (zb s).
  Proof.
    clear. intros s HF IN. unfold zb in IN. apply in_map_iff in IN. destruct IN as (c & E & Hc).
    apply (proj1 (Forall_forall _ s) HF) in Hc.
    assert (E' : bv_unsigned (Z_to_bv 8 c) = bv_unsigned (Z_to_bv 8 0)) by (rewrite E; reflexivity).
    rewrite u8_lit in E' by lia. change (bv_unsigned (Z_to_bv 8 0)) with 0%Z in E'. lia.
  Qed.

  
  Definition out_postq (ra' : word) (Ft : bvmap 5 word) (fc : bv 32) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (S : Z) (bs : list Z) (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra') fc None m' (seg_rom psegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at psegs m' S (zb bs).
  Lemma out_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (S L : Z) (bs : list Z),
    SINK m st -> bytes_at psegs m S (zb bs) -> Forall (fun c => 0 <= c < 256)%Z bs -> L = zlength bs ->
    stk psegs m lo (q + -544) -> ssp_cells m canary -> mem_inv psegs m ->
    (0 <= S)%Z -> (S < 2^64)%Z ->
    (S + zlength bs <= lo \/ q + -544 <= S)%Z -> (S + zlength bs <= Fp \/ Fp + 232 <= S)%Z -> (S + zlength bs <= B \/ B + BS <= S)%Z ->
    (zlength bs < 2^31)%Z ->
    implM psegs (OUT bs) st (out_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 S bs m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x224ac) fc None m (seg_rom psegs)).
  Proof using BS0 GLO HAP HOUT LO QHI SEP_B SEP_F TOK TQ fmt slots.
    clear SFR SFL HF.
    intros until bs. intros HS SRC RNG -> ST SSP MI HS0 HS1 D1 D2 D3 LB. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite zb_length in SB. unfold zlength in *.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Es : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
    pose proof HOUT as HO. unfold out_stmt in HO.
    specialize (HO ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 (Z.of_nat (length bs))) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m st bs lo canary).
    rewrite !Eq, !Es in HO.
    eapply implM_mono.
    { apply HO; try assumption; try reflexivity; unfold OUT_DEPTH, zlength; try lia.
      eapply TOK; [|exact TQ]. lia. }
    cbv beta. intros [] st' ms' P. unfold out_post, SR in P. rewrite !Eq in P. exact P.
  Qed.

  
  Definition fp_postq (ra' : word) (Ft : bvmap 5 word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (m : word -> option byte) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft' (ret_pc ra') fc' None m' (seg_rom psegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc' /\ Fokd Ft Ft'
      /\ stk psegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary.
  Lemma fp_callq : forall ra' t0 t1 t2 s0 s1 (a1 a2 a7 : word) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (y w p fl t : Z),
    fpcall_stmt Fp B BS SINK TOPOK OUTFP (y, w, p, fl, t) ->
    SINK m st -> y = (bv_unsigned a1 + 2^64 * bv_unsigned a2)%Z -> bv_unsigned a7 <> 5%Z ->
    (-2^31 <= w <= 1)%Z -> (-2^31 <= p < 2^20)%Z -> (0 <= fl < 2^32)%Z -> (0 <= t < 256)%Z -> Z.lor t 32 <> 97%Z ->
    stk psegs m lo (q + -544) -> ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
    implM psegs (OUTFP y w p fl t) st (fp_postq ra' Ft s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x23d20) fc None m (seg_rom psegs)).
  Proof.
    clear SFR SFL HOUT HF.
    intros until t. intros FPC HS Hy H7 Hw Hp Hfl Ht Hta ST SSP MI FRM. unfold PC_DEPTH, GLOBALS_TOP in *.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    cbn [fpcall_stmt] in FPC.
    specialize (FPC ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m st lo canary).
    rewrite !Eq in FPC.
    eapply implM_mono.
    { apply FPC; try assumption; try reflexivity; unfold FMT_FP_DEPTH; try lia.
      eapply TOK; [|exact TQ]. lia. }
    cbv beta. intros r st' ms' P. unfold fpcall_post, SR in P. rewrite !Eq in P. exact P.
  Qed.

  
  Ltac out_call :=
    ileave; eapply implM_bind;
    [ eapply out_callq;
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ 168192 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 370424 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | ]
    | cbv beta ].
  
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call psegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := idtac. 

  

  
  Definition S_EXIT : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evt psegs (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23ac4) fc None m (seg_rom psegs)).

  
  Definition S_SCAN : Prop :=
    forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (i n cnt' : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      finv m ->
      (0 <= i)%Z -> (0 <= n)%Z -> (i + n < zlength fmt)%Z ->
      (forall j, 0 <= j < n -> znth fmt (i + j) <> 0 /\ znth fmt (i + j) <> 37)%Z ->
      (znth fmt (i + n) = 0 \/ (znth fmt (i + n) = 37 /\ i + n + 1 < zlength fmt /\ znth fmt (i + n + 1) <> 37))%Z ->
      (0 < n \/ znth fmt i = 37)%Z ->
      (0 <= cnt' <= INT_MAX)%Z -> (n <= INT_MAX - cnt')%Z ->
      (forall a1 a2 : word,
         evt psegs Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (A + i + n)) a1 a2 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (2147483647 - cnt')) (Z_to_bv 64 cnt') x20 (Z_to_bv 64 (A + i + n)) (Z_to_bv 64 n) (Z_to_bv 64 (A + i)) x24 x25 (Z_to_bv 64 n) x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x22e10) fc None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (znth fmt i)) x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt') x20 x21 x22 (Z_to_bv 64 (A + i)) x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x22db4) fc None m (seg_rom psegs)).

  
  Definition S_FLAGS : Prop :=
    forall (x1 x6 x7 x10 x11 x12 x15 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (p k fl b : Z) (w3 : word) (FL : Z) (s1 : list Z),
      let _ := ctx_all in
      finv m -> (0 <= p)%Z -> (1 <= k)%Z -> (p + k <= zlength fmt)%Z ->
      bv_unsigned w3 = b -> (0 <= fl < 131072)%Z -> (0 <= b < 131072)%Z ->
      parse_flags (sfx (p + k)) (Z.lor fl b) = (FL, s1) -> s1 <> [] ->
      (forall (k' c' : Z) (a3 a4 a5 : word),
         (p + k <= k' < zlength fmt)%Z -> s1 = sfx k' -> c' = znth fmt k' -> flag_bit c' = None -> (0 <= FL < 131072)%Z ->
         evt psegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 c') (Z_to_bv 64 (A + k')) a3 a4 a5 (Z_to_bv 64 1) (Z_to_bv 64 32)
                    x18 x19 x20 x21 x22 x23 (Z_to_bv 64 FL) x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x22ec8) fc None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 w3 (Z_to_bv 64 (A + p + k)) x15 (Z_to_bv 64 1) (Z_to_bv 64 32)
                 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 fl) x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x22ea4) fc None m (seg_rom psegs)).

  
  Definition S_WLOOP : Prop :=
    forall (x1 x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (pos < k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evt psegs Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x22ff8) fc None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) x12 (Z_to_bv 64 (A + pos)) x14 x15 x16 x17
                 x18 x19 x20 x21 (Z_to_bv 64 acc) x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x22f5c) fc None m (seg_rom psegs)).

  
  Definition S_WIDTH : Prop :=
    forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k1 w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k1 < zlength fmt)%Z ->
      getint (sfx k1) 0 = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (k1 <= k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evt psegs Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x22ff8) fc None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt k1)) (Z_to_bv 64 (A + k1)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x22f10) fc None m (seg_rom psegs)).

  
  Definition S_PLOOP : Prop :=
    forall (x1 x6 x7 x10 x13 x14 x15 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc p : Z) (s3 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (p, s3) -> s3 <> [] ->
      (forall (k3 : Z) (a1 a3 a4 : word),
         (pos < k3 < zlength fmt)%Z -> s3 = sfx k3 -> is_digit (znth fmt k3) = false -> (0 <= p <= INT_MAX)%Z ->
         evt psegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x23130) fc None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) (Z_to_bv 64 (A + pos)) x13 x14 x15 (Z_to_bv 64 10) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 acc) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x230bc) fc None m (seg_rom psegs)).

  
  Definition S_PREC : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k2 k3 p : Z) (xp : bool) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k2 < zlength fmt)%Z ->
      ( (znth fmt k2 <> 46 /\ p = -1 /\ xp = false /\ k3 = k2)
        \/ (znth fmt k2 = 46 /\ xp = true /\ k2 + 1 < zlength fmt /\ znth fmt (k2 + 1) <> 42
            /\ getint (sfx (k2 + 1)) 0 = Some (p, sfx k3) /\ k2 + 1 <= k3 < zlength fmt) )%Z ->
      (forall (a1 a3 a4 : word),
         (-1 <= p <= INT_MAX)%Z ->
         evt psegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x23130) fc None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 (Z_to_bv 64 (A + k2)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x22ff8) fc None m (seg_rom psegs)).

  
  Definition S_STATE : Prop :=
    forall (x1 x5 x6 x7 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k3 ty ps : Z) (n : nat),
      let _ := ctx_all in
      finv m -> (0 <= k3 < zlength fmt)%Z -> conv_state (sfx k3) = Some (ty, ps, n) ->
      (forall (a2 a3 : word),
         evt psegs Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) (Z_to_bv 64 ty) a2 a3 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k3 + Z.of_nat n)) x22 x23 x24 x25 x26 (Z_to_bv 64 ps) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x231b0) fc None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) x11 (Z_to_bv 64 (A + k3)) x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23130) fc None m (seg_rom psegs)).

  
  Definition S_DIR : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (i : Z) (d : dir) (rest : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= i)%Z -> (i + 1 <= zlength fmt)%Z ->
      parse_dir (sfx (i + 1)) = Some (d, rest) ->
      (forall (k4 : Z) (a2 a3 a4 t1 : word),
         (i + 1 < k4 <= zlength fmt)%Z -> rest = sfx k4 -> znth fmt (k4 - 1) = d_t d ->
         (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
         evt psegs Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                    (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) a2 a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x231b0) fc None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x22e34) fc None m (seg_rom psegs)).

  

  
  Definition S_END : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evt psegs (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) FPv x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x2396c) fc None m (seg_rom psegs)).

  
  Definition S_HEAD (fuel : nat) : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i cnt l k : Z) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i)%Z -> (0 <= cnt)%Z -> (0 <= l)%Z -> (cnt + l <= INT_MAX)%Z ->
      implM psegs (printf_loop OUT OUTFP fuel (sfx i) args (cnt + l)) st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt) FPv (Z_to_bv 64 (A + i)) x22 x23 x24 x25 (Z_to_bv 64 l) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x22d98) fc None m (seg_rom psegs)).

  
  Definition S_CONV : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (d : dir) (a : parg) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) (a :: args) ->
      match a with PA_g dd =>
        fpcall_stmt Fp B BS SINK TOPOK OUTFP
          (dd, d_w d, d_p d, (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z, d_t d)
      | _ => True end ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (1 <= i4 <= zlength fmt)%Z -> znth fmt (i4 - 1) = d_t d -> dir_tyok d ->
      (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
      ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z ->
      (0 <= c <= INT_MAX)%Z ->
      implM psegs (cnt' <- conv OUT OUTFP c d a ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) x12 x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x231b0) fc None m (seg_rom psegs)).

  
  Definition body_loc (BA n : Z) : Prop :=
    ((q + -392 <= BA /\ BA + n <= q + -368)
     \/ ((BA + n <= lo \/ q <= BA) /\ (BA + n <= Fp \/ Fp + 232 <= BA) /\ (BA + n <= B \/ B + BS <= BA)))%Z.

  
  Definition S_TAIL : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at psegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> body_loc BA (zlength body) -> (BA + zlength body < 2^64)%Z -> (zlength body <= INT_MAX)%Z ->
      (forall m', mem_inv psegs m' -> bytes_at psegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 163840)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      implM psegs (cnt' <- conv_tail OUT c fl w p prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 (Z_to_bv 64 (BA + zlength body)) x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23634) fc None m (seg_rom psegs)).

  
  Definition tregs (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 t3 t4 t5 t6 : word) (i4 c w BA wq pq : Z) : bvmap 5 word :=
    mkR xra SPv gp tp t0 t1 t2 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 a4 a5 a6 a7
        s2 (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) s8 s9 (Z_to_bv 64 wq) (Z_to_bv 64 pq) t3 t4 t5 t6.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | lazymatch goal with |- @eq Z _ _ => zl | |- @eq nat _ _ => zl end | progress f_equal ].
  Definition tinv (m : word -> option byte) (st : St) (k i4 : Z) (args : list parg) (fuel : nat)
      (PFXA fl n pl pq BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte) : Prop :=
    finv m
    /\ rw_cells psegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) (Z_to_bv 64 (Z.land fl 73728)) (Z_to_bv 64 n) (Z_to_bv 64 pl) (Z_to_bv 64 (pl + pq)) (Z_to_bv 64 0) alo ahi j128)
    /\ rw_cells psegs m (q + -392) [CB 24 digs]
    /\ rw_cells psegs m (q + -368) [CB 256 pad]
    /\ SINK m st /\ rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] /\ (0 <= k)%Z
    /\ args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args
    /\ Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args)
    /\ bytes_at psegs m BA (zb body) /\ Forall (fun c => 0 <= c < 256)%Z body /\ body_loc BA n /\ (BA + n < 2^64)%Z /\ n = zlength body
    /\ (forall m', mem_inv psegs m' -> bytes_at psegs m' PFXA (zb prefix)) /\ Forall (fun c => 0 <= c < 256)%Z prefix
    /\ (0 <= PFXA)%Z /\ (PFXA + pl <= 163840)%Z /\ pl = zlength prefix /\ (pl <= 2)%Z
    /\ (0 <= i4 <= zlength fmt)%Z /\ (0 <= fl < 131072)%Z /\ (0 <= n <= INT_MAX)%Z /\ (n <= pq)%Z /\ (pl + pq <= INT_MAX)%Z.

  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & Hi4 & Hfl & HnI & Hnp & Hplp);
    pose proof FI as FI'; dest_finv FI; unfold lo_cells, ssp_guard in LOW; unfold body_loc in BLOC; unfold INT_MAX in *;
    pose proof (zb_length body) as LB; pose proof (zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  
  Ltac mk_tinv :=
    lazymatch goal with |- tinv ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold tinv, body_loc;
      split; [mk_finv|];
      split; [unfold lo_cells, ssp_guard; first [hyp | hyp_cells] |];
      split; [match goal with H : rw_cells _ m (q + -392)%Z _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m (q + -368)%Z _ |- _ => exact H end |];
      split; [match goal with H : SINK m _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m AP _ |- _ => exact H end |];
      split; [lia|];
      split; [assumption|];
      split; [assumption|];
      split; [match goal with H : bytes_at _ m _ (zb _) |- _ => exact H end |];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.

  
  Definition S_T6 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegs (mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x23850) fc None m (seg_rom psegs)).

  
  Definition S_T5 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegs (OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x23834) fc None m (seg_rom psegs)).

  
  Definition S_T4 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegs (mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x237b0) fc None m (seg_rom psegs)).

  
  Definition S_T3 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegs (mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x23728) fc None m (seg_rom psegs)).

  
  Definition S_T2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegs (OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x2370c) fc None m (seg_rom psegs)).

  
  Definition S_T1 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      Z.land fl 73728 = 0%Z ->
      implM psegs (mpad OUT 32 wq (pl + pq) fl ;;; OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x2368c) fc None m (seg_rom psegs)).

  
  Definition S_INTC2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at psegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv psegs m' -> bytes_at psegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 163840)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      (0 <= argi < 2^64)%Z ->
      implM psegs (cnt' <- (if ((argi =? 0) && (p =? 0))%Z then conv_tail OUT c fl w p prefix []
                            else conv_tail OUT c fl w (Z.max p (zlength body + (if (argi =? 0)%Z then 1 else 0))) prefix body) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x235fc) fc None m (seg_rom psegs)).

  
  Definition S_INTC : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at psegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv psegs m' -> bytes_at psegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 163840)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= argi < 2^64)%Z ->
      implM psegs (cnt' <- conv_int OUT c fl w p xp argi prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x235e4) fc None m (seg_rom psegs)).

  
  Definition dloop_post (x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : bv 32) (x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (xq : Z) (W : list Z) (m' : word -> option byte),
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 xq) (Z_to_bv 64 (q + -392 + (j - zlength W))) a2 a3
                    (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength W))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x235cc) fc None m' (seg_rom psegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rw_cells psegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength W)) ds ++ zb W ++ skipn (Z.to_nat j) ds)]
      /\ (1 <= xq <= 9)%Z /\ dec_digits x = (48 + xq)%Z :: W /\ (zlength W + 1 <= j)%Z.
  Definition S_DLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv psegs m -> rw_cells psegs m (q + -392) [CB 24 ds] ->
      (10 <= x < 2^64)%Z -> (zlength (dec_digits x) <= j <= 24)%Z -> x11 = Z_to_bv 64 (q + -392 + j) ->
      evt psegs (dloop_post x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) x11 x12 x13
                 (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23594) fc None m (seg_rom psegs)).

  
  Definition S_FMTU2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x14 x15 x16 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x d jj : Z) (W prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 pre pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 (pre ++ zb W)] -> zlength pre = jj -> (1 <= jj)%Z ->
      ((d = 0 /\ W = [] /\ dec_digits x = []) \/ (1 <= d <= 9 /\ dec_digits x = (48 + d) :: W))%Z ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv psegs m' -> bytes_at psegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 163840)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implM psegs (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 d) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 (q + -392 + jj)) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x235cc) fc None m (seg_rom psegs)).

  
  Definition S_FMTU : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x15 x16 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x : Z) (prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv psegs m' -> bytes_at psegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 163840)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implM psegs (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 x) x11 x12 x13 (Z_to_bv 64 10) x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23584) fc None m (seg_rom psegs)).

  
  
  Definition S_CV_D : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (i : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (i mod 2^64)) ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (-2^31 <= i < 2^31)%Z ->
      implM psegs (cnt' <- (let '(argi, prefix) :=
                               (if INTMAX_MAX <? i mod 2^64 then ((- (i mod 2^64)) mod 2^64, [45])
                                else if negb (Z.land fl MARK_POS =? 0) then (i mod 2^64, [43])
                                else if negb (Z.land fl PAD_POS =? 0) then (i mod 2^64, [32])
                                else (i mod 2^64, []))%Z in
                            conv_int OUT c fl w p xp argi prefix (dec_digits argi)) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23280) fc None m (seg_rom psegs)).

  
  Definition S_CV_U : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^64)%Z ->   
      implM psegs (cnt' <- conv_int OUT c fl w p xp u [] (dec_digits u) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x233b8) fc None m (seg_rom psegs)).

  
  Definition xloop_post (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : bv 32) (l x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (m' : word -> option byte),
      let H := hex_digits l x in
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 l) a2 a3 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength H))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x23470) fc None m' (seg_rom psegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ rw_cells psegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength H)) ds ++ zb H ++ skipn (Z.to_nat j) ds)]
      /\ (zlength H <= j)%Z.
  Definition S_XLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (l x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv psegs m -> rw_cells psegs m (q + -392) [CB 24 ds] ->
      (0 < x < 2^64)%Z -> (l = 0 \/ l = 32)%Z -> (zlength (hex_digits l x) <= j <= 24)%Z -> x23 = Z_to_bv 64 (q + -392 + j) ->
      evt psegs (xloop_post x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc l x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) (Z_to_bv 64 l) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23448) fc None m (seg_rom psegs)).

  
  Definition S_CV_X : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u t : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^32)%Z -> (t = 120 \/ t = 88)%Z ->
      implM psegs (cnt' <- conv_int OUT c fl w p xp u
                              (if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0) then (if t =? 120 then [48; 120] else [48; 88]) else [])%Z
                              (hex_digits (Z.land t 32) u) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23430) fc None m (seg_rom psegs)).

  
  Definition S_CV_S2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at psegs m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> (0 < P)%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      implM psegs (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 P) (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x232ec) fc None m (seg_rom psegs)).

  
  Definition S_CV_S : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (PV P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 PV) ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at psegs m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> ((PV = P /\ 0 < P) \/ (PV = 0 /\ P = A_NULLSTR))%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      implM psegs (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x232c8) fc None m (seg_rom psegs)).

  
  Definition S_CV_FP : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (y t : Z)
           (pfx s2s za pl plp ylo yhi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) ylo yhi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      fpcall_stmt Fp B BS SINK TOPOK OUTFP (y, w, p, fl, t) ->
      Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      conv_type t = Some T_DBL ->
      implM psegs (cnt' <- (if xp && (p <? 0) then munr
                            else if (1 <? w) || (2^20 <=? p) then munr
                            else r <- OUTFP y w p fl t ;; if (r <? 0) || (INT_MAX - c <? r) then munr else mret (c + r))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x23230) fc None m (seg_rom psegs)).

  
  Definition POST1 : Z -> machine_state -> Prop :=
    fun r ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               F (ret_pc ra) fc0 None m' (seg_rom psegs)
      /\ munch [(lo, q)] m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
      /\ stk psegs m' lo q
      /\ ssp_cells m' canary.

  
  Definition S_EXIT1 : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      (0 <= r < 2^64)%Z ->
      evt psegs (POST1 r)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0x23ac4) fc0 None m (seg_rom psegs)).

  
  Definition S_P1 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegs m (q + -392) [CB 24 digs] ->
      rw_cells psegs m (q + -368) [CB 256 pad] ->
      pass1_ok fmt = true ->
      evt psegs (POST1 0)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 A) x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0x22d98) fc0 None m (seg_rom psegs)).

  
  Definition S_PRO : Prop :=
    forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (f : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      stk psegs m0 lo q -> mem_inv psegs m0 -> bytes_at psegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      (0 <= f < 2^64)%Z ->
      (forall (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte) (a0 a1 a2 a3 : word),
         finv m -> munch [(q + -544, q)]%Z m0 m ->
         rw_cells psegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
         rw_cells psegs m (q + -392) [CB 24 digs] ->
         rw_cells psegs m (q + -368) [CB 256 pad] ->
         evt psegs Q
           (MS (mkR ra SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 nlt x15 x16 x17
                    s2e (Z_to_bv 64 0) (Z_to_bv 64 f) (Z_to_bv 64 A) s6e s7e s8e s9e (Z_to_bv 64 0) s11e x28 x29 x30 x31)
               F (Z_to_bv 64 0x22d98) fc0 None m (seg_rom psegs))) ->
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 f) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 0x22ce8) fc0 None m0 (seg_rom psegs)).

End PrintfCore.
