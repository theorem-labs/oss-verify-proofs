(* SPDX-License-Identifier: MIT *)
(** * Bridge.Infl.IFastKit — the kit: the per-trip relation of S5's and RT's
    [inflate_fast] loops, and the facts every trip step uses.

    S5 runs the loop on an [ffs] (its locals, including the output array), RT on an [IfSt].
    [frel N f s] relates them: the four scalars agree, and the two output buffers agree on
    the whole buffer [[0, N)] (S5's array has exactly [N] slots).  [rng s] is the C's ranges
    on RT's side (bits at most 39, hold below 2^bits).  [xrel x c sS N] relates the read-only
    contexts and carries the table views.

    [xent]/[xview] are the extra table-entry facts the fast path needs beyond [IInv.tent]:
    extra bits at most 5 (lengths) / 13 (distances), and every
    entry the fast path chains on is a [tsub] link. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require InflateState InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base ZBitsIn InflateFast Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelInfl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.Infl Require Import IInv.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_IFastKit () := "I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF3ffx00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF5IfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelInfl2IS=inflate_state00I47Corelib7Numbers7BinNums1Z00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF3ffs00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF4IfSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit4xrel00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit4frel00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3rng00C56Stdlib6ZArith6BinInt1Z2ltC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF6f_bitsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic3and00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5fpullC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF8if_load1I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive02C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF4f_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit1QC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF4f_inC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5f_outC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF5f_outC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF6f_holdC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF6f_holdC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF6f_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_lenC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF4f_obC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge7IRelArr7arr_relC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF5f_bufK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit5xr_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_getC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7x_inputC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF7f_inbufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit=fk_pull_boundC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=pow_le_mono_rK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic8eq_ind_rC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7fset_inC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF9fset_bitsC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF9fset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface6wrap64C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface5shl64C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface6wrap32K;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF4IfSt01C56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface9wrap64_idC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit:fk_pow_posK47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z=pow_lt_mono_rK46Stdlib9micromega=RingMicromega5Psatz04K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega5Tauto8GFormula01K46Stdlib9micromega=RingMicromega3Op201C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit4frel01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3rng01K46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface9wrap32_idI47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF5IfSrc00C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF9if_copy3wK47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4prod01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit3RIF8if_copynC47Corelib4Init3Nat3mulC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7div_posC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base3u32I46Stdlib;setoid_ring<Ring_polynom5PExpr00C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr05K46Stdlib;setoid_ring<Ring_polynom5PExpr06K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr03K46Stdlib;setoid_ring<Ring_polynom5PExpr07K47Corelib4Init5Logic4True01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes9Morphisms?eq_proper_proxyC56Stdlib6ZArith6BinInt1Z7div_addC56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z7mod_addC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3maxC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega5Tauto8GFormula06C47Corelib4Init5Logic6eq_indC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit<fk_copyn_addC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl4IInv3RBa3u32C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl4IInv3RBa6u32_idC56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z9div_smallI99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<InflateState=inflate_state00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5fstep00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z4landC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelInfl2IS7code_opC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5fdropC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF9fset_distC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelInfl2IS9code_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelInfl2IS8code_valC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF6f_distC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5zmaskC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5x_begC47Corelib4Init9Datatypes4andbC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7x_whaveC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF6x_saneK;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5fstep02C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7fset_opC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelInfl2IS3BADC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IFTMSG_ff_invalid_distance_too_far_backK;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5fstep01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF9copy_tailC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF;copy_while3C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7x_wnextC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF4f_opC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF9fset_fromK;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7fromptr01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7x_wsizeC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF5f_lenC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7copy_opC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF8fset_lenK;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF7fromptr02C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF8copy_do3C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IF6dodistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelInfl2IS7code_atC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelInfl2IS;is_distcodeC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit2IFLMSG_ff_invalid_distance_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<InflateState7code_opC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<InflateState9code_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<InflateState8code_valC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<InflateState3BADC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<InflateState7code_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<InflateState;is_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8IFastKit6sd_lvl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module IF := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.InflateFast.
Module RIF := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.InflateFast.

(* ------------------------------------------------------------------------- *)
(* 1.  Arithmetic                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma fk_wrap32_u32 : forall z, wrap32 z = RBa.u32 z.
Proof. intros z. unfold wrap32, RBa.u32. change 4294967295 with (Z.ones 32). now rewrite Z.land_ones by lia. Qed.

Lemma fk_wrap8_u8 : forall z, wrap8 z = RBa.u8 z.
Proof. intros z. unfold wrap8, RBa.u8. change 255 with (Z.ones 8). now rewrite Z.land_ones by lia. Qed.

Lemma fk_pow_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros n Hn. apply Z.pow_pos_nonneg; lia. Qed.

Lemma fk_land_low : forall h n, 0 <= n -> Z.land h (Z.shiftl 1 n - 1) = h mod 2 ^ n.
Proof.
  intros h n Hn. rewrite Z.shiftl_1_l. replace (2 ^ n - 1) with (Z.ones n).
  - now apply Z.land_ones.
  - rewrite Z.ones_equiv. lia.
Qed.

Lemma fk_zmask : forall n, 0 <= n <= 32 -> IF.zmask n = Z.shiftl 1 n - 1.
Proof.
  intros n Hn. unfold IF.zmask. apply wrap32_id. rewrite Z.shiftl_1_l.
  pose proof (fk_pow_pos n ltac:(lia)).
  assert (2 ^ n <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma fk_low_wrap32 : forall h n, 0 <= n <= 32 ->
  Z.land (wrap32 h) (Z.shiftl 1 n - 1) = Z.land h (Z.shiftl 1 n - 1).
Proof.
  intros h n Hn. rewrite !fk_land_low by lia. rewrite wrap32_mod.
  apply Z.mod_mod_divide. exists (2 ^ (32 - n)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma fk_low_range : forall h n, 0 <= n -> 0 <= Z.land h (Z.shiftl 1 n - 1) < 2 ^ n.
Proof. intros h n Hn. rewrite fk_land_low by lia. apply Z.mod_pos_bound. now apply fk_pow_pos. Qed.

Lemma fk_pull_bound : forall h b n, 0 <= h < 2 ^ n -> 0 <= b < 256 -> 0 <= n ->
  0 <= h + b * 2 ^ n < 2 ^ (n + 8).
Proof.
  intros h b n Hh Hb Hn. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  pose proof (fk_pow_pos n Hn). nia.
Qed.

Lemma fk_drop_bound : forall h b n, 0 <= h < 2 ^ b -> 0 <= n <= b ->
  0 <= Z.shiftr h n < 2 ^ (b - n).
Proof.
  intros h b n Hh Hn. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (fk_pow_pos n ltac:(lia)). split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia.
    replace (n + (b - n)) with b by lia. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Packed table entries                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma fk_code_op : forall h, code_rng h -> IS.code_op (RBa.code_enc h) = RBa.c_op h.
Proof.
  intros [op bits val] (Ho & Hb & Hv). unfold IS.code_op, RBa.code_enc.
  cbn [RBa.c_op RBa.c_bits RBa.c_val] in *.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  replace (op + 256 * bits + 65536 * val) with (op + (bits + 256 * val) * 256) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Lemma fk_code_bits : forall h, code_rng h -> IS.code_bits (RBa.code_enc h) = RBa.c_bits h.
Proof.
  intros [op bits val] (Ho & Hb & Hv). unfold IS.code_bits, RBa.code_enc.
  cbn [RBa.c_op RBa.c_bits RBa.c_val] in *.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  replace (op + 256 * bits + 65536 * val) with (op + (bits + 256 * val) * 256) by ring.
  rewrite Z.div_add by lia. rewrite (Z.div_small op 256) by lia. rewrite Z.add_0_l.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  replace (bits + 256 * val) with (bits + val * 256) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Lemma fk_code_val : forall h, code_rng h -> IS.code_val (RBa.code_enc h) = RBa.c_val h.
Proof.
  intros [op bits val] (Ho & Hb & Hv). unfold IS.code_val, RBa.code_enc.
  cbn [RBa.c_op RBa.c_bits RBa.c_val] in *.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
  replace (op + 256 * bits + 65536 * val) with ((op + 256 * bits) + val * 65536) by ring.
  rewrite Z.div_add by lia. rewrite (Z.div_small (op + 256 * bits) 65536) by lia. rewrite Z.add_0_l.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

(** The extra entry facts (NEEDS N2, N3), on S5's packed entry like [tent]. *)
Definition xent (k : tkind) (e : Z) : Prop :=
  let op := IS.code_op e in
  match k with
  | KCodes => True
  | KLens => (Z.land op 16 <> 0 -> Z.land op 15 <= 5)
             /\ (op <> 0 -> Z.land op 16 = 0 -> Z.land op 64 = 0 -> Z.land op 240 = 0)
  | KDists => (Z.land op 16 <> 0 -> Z.land op 15 <= 13)
              /\ (Z.land op 16 = 0 -> Z.land op 64 = 0 -> Z.land op 240 = 0)
  end.

(** [xent] on every entry [tview] describes. *)
Definition xview (f : Z -> Z) (root : Z) (k : tkind) : Prop :=
  forall x, 0 <= x < 2 ^ root ->
    xent k (f x) /\
    (tsub k (IS.code_op (f x)) = true ->
       forall y, 0 <= y < 2 ^ IS.code_op (f x) -> xent k (f (IS.code_val (f x) + y))).

(** [IInv.tent] now carries [xent]. *)
Lemma tent_xent : forall k e, tent k e -> xent k e.
Proof. intros [| |] e H; unfold tent, xent in *; cbv zeta in *; tauto. Qed.

(** So [xview] is a corollary of [tview]. *)
Lemma xview_of_tview : forall f g root k, (forall e, tent k e -> xent k e) ->
  tview f g root k -> xview f root k.
Proof.
  intros f g root k Himp [_ Hall] x Hx.
  destruct (Hall x Hx) as (_ & _ & _ & Ht & Hsub).
  split; [exact (Himp _ Ht)|].
  intros Hts y Hy. destruct (Hsub Hts) as (_ & _ & _ & Hy').
  destruct (Hy' y Hy) as (_ & _ & _ & _ & Ht2). exact (Himp _ Ht2).
Qed.

Definition xviews_blk (w : IS.iw) : Prop :=
  let s := IS.w_s w in
  xview (IS.code_at s (IS.is_lencode s)) (IS.is_lenbits s) KLens
  /\ xview (IS.code_at s (IS.is_distcode s)) (IS.is_distbits s) KDists.

(** The entry facts on RT's record. *)
Definition lent (h : RBa.Code) : Prop :=
  code_rng h
  /\ (Z.land (RBa.c_op h) 16 <> 0 ->
        Z.land (RBa.c_op h) 15 <= 5 /\ RBa.c_val h + 2 ^ Z.land (RBa.c_op h) 15 <= 259)
  /\ (RBa.c_op h <> 0 -> Z.land (RBa.c_op h) 16 = 0 -> Z.land (RBa.c_op h) 64 = 0 ->
        Z.land (RBa.c_op h) 240 = 0).

Definition dent (h : RBa.Code) : Prop :=
  code_rng h /\ RBa.c_op h <> 0
  /\ (Z.land (RBa.c_op h) 16 <> 0 ->
        Z.land (RBa.c_op h) 15 <= 13 /\ 1 <= RBa.c_val h
        /\ RBa.c_val h + 2 ^ Z.land (RBa.c_op h) 15 <= 32769)
  /\ (Z.land (RBa.c_op h) 16 = 0 -> Z.land (RBa.c_op h) 64 = 0 -> Z.land (RBa.c_op h) 240 = 0).

Definition kent (k : tkind) (h : RBa.Code) : Prop :=
  match k with KLens => lent h | KDists => dent h | KCodes => code_rng h end.

Lemma fk_kent : forall k h, code_rng h -> tent k (RBa.code_enc h) -> xent k (RBa.code_enc h) -> kent k h.
Proof.
  intros k h Hr Ht Hx. unfold tent, xent in *. cbv zeta in Ht, Hx.
  rewrite fk_code_op, fk_code_val in Ht by exact Hr. rewrite fk_code_op in Hx by exact Hr.
  destruct k; cbn [kent]; unfold lent, dent; tauto.
Qed.

(** What a decode reads, from [tview] + [xview], on RT's records. *)
Lemma fk_view_at : forall F g root k x,
  tview F g root k -> xview F root k -> 0 <= x < 2 ^ root ->
  F x = RBa.code_enc (g x) /\ kent k (g x) /\ RBa.c_bits (g x) <= root
  /\ (tsub k (RBa.c_op (g x)) = true ->
       RBa.c_bits (g x) = root /\ 1 <= RBa.c_op (g x) /\ root + RBa.c_op (g x) <= 15
       /\ forall y, 0 <= y < 2 ^ RBa.c_op (g x) ->
            F (RBa.c_val (g x) + y) = RBa.code_enc (g (RBa.c_val (g x) + y))
            /\ kent k (g (RBa.c_val (g x) + y))
            /\ RBa.c_bits (g (RBa.c_val (g x) + y)) <= 15 - root
            /\ tsub k (RBa.c_op (g (RBa.c_val (g x) + y))) = false).
Proof.
  intros F g root k x [Hroot Hall] Hxv Hx.
  destruct (Hall x Hx) as (Heq & Hr & Hb & Ht & Hsub).
  destruct (Hxv x Hx) as (Hxe & Hxsub).
  rewrite Heq in Hb, Ht, Hsub, Hxe, Hxsub.
  rewrite fk_code_bits in Hb by exact Hr.
  rewrite fk_code_op in Hsub, Hxsub by exact Hr.
  rewrite fk_code_val in Hsub, Hxsub by exact Hr.
  split; [exact Heq|]. split; [now apply fk_kent|]. split; [exact Hb|].
  intros Hts. destruct (Hsub Hts) as (Hb2 & Ho1 & Ho2 & Hy).
  rewrite fk_code_bits in Hb2 by exact Hr.
  split; [exact Hb2|]. split; [exact Ho1|]. split; [exact Ho2|].
  intros y Hyr. destruct (Hy y Hyr) as (Heq2 & Hr2 & Hb3 & Hts2 & Ht2).
  pose proof (Hxsub Hts y Hyr) as Hxe2. cbv zeta in Heq2, Hb3, Hts2, Ht2.
  rewrite Heq2 in Hb3, Hts2, Ht2, Hxe2.
  rewrite fk_code_bits in Hb3 by exact Hr2. rewrite fk_code_op in Hts2 by exact Hr2.
  split; [exact Heq2|]. split; [now apply fk_kent|]. split; [exact Hb3|exact Hts2].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The relations                                                         *)
(* ------------------------------------------------------------------------- *)

(** RT's absolute bit position: the next unconsumed input bit. *)
Definition Q (s : RIF.IfSt) : Z := 8 * RIF.f_in s - RIF.f_bits s.

Record frel (N : Z) (f : IF.ffs) (s : RIF.IfSt) : Prop := mkFrel {
  fr_in   : IF.f_in f = RIF.f_in s;
  fr_out  : IF.f_out f = RIF.f_out s;
  fr_hold : IF.f_hold f = RIF.f_hold s;
  fr_bits : IF.f_bits f = RIF.f_bits s;
  fr_len  : arr_len (IF.f_ob f) = N;
  fr_buf  : arr_rel (IF.f_ob f) (RIF.f_buf s) 0 N }.

Record rng (s : RIF.IfSt) : Prop := mkRng {
  rg_bits : 0 <= RIF.f_bits s <= 39;
  rg_hold : 0 <= RIF.f_hold s < 2 ^ RIF.f_bits s;
  rg_in   : 0 <= RIF.f_in s;
  rg_out  : 0 <= RIF.f_out s }.

Record xrel (x : IF.ffx) (c : RIF.IfCtx) (sS : IS.inflate_state) (N : Z) : Prop := mkXrel {
  xr_in     : forall i, 0 <= i -> arr_get (IF.x_input x) i = RIF.f_inbuf c i /\ 0 <= RIF.f_inbuf c i < 256;
  xr_last   : IF.x_last x = RIF.f_last c;
  xr_end    : IF.x_end x = RIF.f_end c;
  xr_N      : RIF.f_end c + 257 = N;
  xr_Nlt    : N < 2 ^ 31;
  xr_beg    : IF.x_beg x = 0;
  xr_fbeg   : RIF.f_beg c = 0;
  xr_whave  : RIF.f_whave c = 0;
  xr_sane   : RIF.f_sane c = 1;
  xr_lmask  : IF.x_lmask x = RIF.f_lmask c;
  xr_flmask : RIF.f_lmask c = Z.shiftl 1 (IS.is_lenbits sS) - 1;
  xr_dmask  : IF.x_dmask x = RIF.f_dmask c;
  xr_fdmask : RIF.f_dmask c = Z.shiftl 1 (IS.is_distbits sS) - 1;
  xr_lview  : tview (IS.code_at sS (IS.is_lencode sS)) (RIF.f_lcode c) (IS.is_lenbits sS) KLens;
  xr_dview  : tview (IS.code_at sS (IS.is_distcode sS)) (RIF.f_dcode c) (IS.is_distbits sS) KDists;
  xr_lx     : xview (IS.code_at sS (IS.is_lencode sS)) (IS.is_lenbits sS) KLens;
  xr_dx     : xview (IS.code_at sS (IS.is_distcode sS)) (IS.is_distbits sS) KDists }.

(* ------------------------------------------------------------------------- *)
(* 4.  The primitive moves                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma fk_drop : forall N f s n, frel N f s -> frel N (IF.fdrop f n) (RIF.if_drop n s).
Proof.
  intros N f s n [Hi Ho Hh Hb Hl Hbuf]. unfold IF.fdrop, RIF.if_drop.
  constructor; cbn [IF.fset_bits IF.fset_hold IF.f_in IF.f_out IF.f_hold IF.f_bits IF.f_ob
                    RIF.f_in RIF.f_out RIF.f_hold RIF.f_bits RIF.f_buf]; try assumption.
  - now rewrite Hh.
  - now rewrite Hb, fk_wrap32_u32.
Qed.

Lemma fk_drop_rng : forall n s, rng s -> 0 <= n <= RIF.f_bits s ->
  rng (RIF.if_drop n s) /\ RIF.f_bits (RIF.if_drop n s) = RIF.f_bits s - n
  /\ Q (RIF.if_drop n s) = Q s + n.
Proof.
  intros n s [Rb Rh Ri Ro] Hn. unfold Q, RIF.if_drop.
  cbn [RIF.f_in RIF.f_out RIF.f_hold RIF.f_bits].
  rewrite RBa.u32_id by lia.
  split; [|split; lia]. constructor; cbn [RIF.f_in RIF.f_out RIF.f_hold RIF.f_bits]; try lia.
  now apply fk_drop_bound.
Qed.

Lemma fk_pull : forall x c sS N f s, xrel x c sS N -> frel N f s -> rng s -> RIF.f_bits s < 31 ->
  frel N (IF.fpull x f) (RIF.if_load1 c s) /\ rng (RIF.if_load1 c s)
  /\ RIF.f_bits (RIF.if_load1 c s) = RIF.f_bits s + 8 /\ RIF.f_in (RIF.if_load1 c s) = RIF.f_in s + 1
  /\ Q (RIF.if_load1 c s) = Q s.
Proof.
  ltac2:(KReplay.run1 (kr_t_IFastKit ()) [] "p%1p%2p%3p%4p%5p'2g0000g001Og0031g004US10g0053g006Rg0083f5f4f3f2O4g009PS11f3f2f1O3Q11f4f3f2g00:mS12f3O1g00<IS13g00<eS14f4O1g00>FS15g00>dS16Q16Q16Q16g00?IS17O1O1S18O1O1O1S19O2g00?nS1:Q11f7g00@IS1;f:f6O2g00AhS1<f9f5O2S1=O3Q1:Q12Q1=O1Q1:g00CKS1>Q10Q14Q1=O1g00CeS1?Q14f5O1Q15g00DBS1@Q1@Q1@Q17O1O1S1AO1S1BO1S1CO2O3Q1:Q1>Q10g00DgS1DQ1=O1Q1?Q1Df5O1Q15Q17O1O2O3Q1>Q10g00FFS1EQ1=O1Q1Ef5O1O3O2O2O2O2pB1000pB1000f0Q1>Q10g00G^S1Ff9O1Q1Df8O1O3Q1>Q10g00I<S1Gf:O1g00J[S1Hf9O1O3Q1>Q10g00L;S1If;O1g00M[S1Jf:O1O3Q1>Q10g00O<S1Kf<O1Q14f;O1O3Q1>Q10g00P\S1LQ10g00QnS1Mf=O1O2f>O3g00SLS1NQ1Mf>O1g00TdS1Of=O1g00VDS1Pf?O4Q12f>O1Q12f?Q13Q14f@O1Q19O2Q1:Q11fCQ1;fFfBO2Q1<fEfAO2S1QO3Q1:Q12Q1QO1Q1:Q1>Q10Q14Q1QO1Q1?Q14fAO1Q1CO2O3Q1:Q1>Q10Q1DQ1QO1Q1?Q1DfAO1Q15Q17O1O2O3Q1>Q10Q1EQ1QO1Q1EfAO1O3O2O2O2O2pB1000f0Q1:g00VbS1RQ1PQ14fCO1O2Q1RQ14fCO1Q15Q16Q16Q16Q1AO1O1O1S1SO1S1TO2O2Q1:Q1RQ1PQ1JfDO1O2Q13Q1JfDO1g00W>S1UQ15Q1@Q17O1O1S1VQ14fDO1O2O2O2Q1RQ1PQ1DfEO1O2Q1RQ1PQ1HfFO1O2Q13Q14fGO1Q19O2g00W[fMfLfKfJfGQ1DfHO1f2O7Q1:Q1>Q10g00Y7S1WQ10g00ZIS1XfMO1Q1DfHO1O3g00[jS1YfLQ1DfHO1O2S1ZO3Q1:Q1RQ1PQ1ZO2Q13Q1ZQ15Q1@Q1@Q1@Q1@Q1@Q1BO1O1S1[O1S1\O1O1S1]O1S1^O2O2O2Q1:Q1>Q10Q1WQ10Q1XfNO1Q1DfIO1O3Q1YfMQ1DfIO1O2S1_O3Q1:Q1RQ1PQ1_O2Q13Q1_Q1^O2O2Q1:Q11fLQ1;fOfKO2Q1<fNfJO2S1`O3Q1:Q12Q1`O1Q1:Q1>Q10Q14Q1`O1Q1?Q14fJO1Q1CO2O3Q1:Q1>Q10Q1DQ1`O1Q1?Q1DfJO1Q15Q17O1O2O3Q1>Q10Q1EQ1`O1Q1EfJO1O3O2O2O2O2f0Q1>Q10Q1WQ10Q1XfPO1Q1DfKO1O3Q1YfOQ1DfKO1O2O3Q1:Q1RQ1PQ1YfPQ1DfLO1O2S1aO2Q13Q1aQ1^O2O2g00]LQ1JfMO1Q1YfQQ1DfMO1O2S1bQ14fMO1f8f0g00_0S1cQ1VQ14fMO1O2Q13Q1PQ1VO2S1dQ1RQ1PQ14fNO1O2Q13Q1PQ1UQ1VQ14fOO1O2S1eO2S1fpB1000pB1000Q1RQ1PQ1VO2S1gg00_XS1hg00`4S1iQ1VQ14fPO1f1O3pB0000i202HapB0120Q1gQ1hQ1RQ1PQ1UQ1VQ14fPO1O2S1jO2pB1000pB1120Q1:Q1RQ1PQ1YfSQ1DfOO1O2S1kO2Q13Q1kQ1^O2Q1RQ1PQ14fPO1O2f2Q1RQ1PQ1YfUQ1DfQO1O2S1lO2Q13Q1YfVQ1DfRO1O2S1mQ1^O2Q1:Q1RQ1PQ1JfSO1O2Q13Q1JfSO1Q1UQ1VQ14fSO1O2S1nO2Q1RQ1PQ14fTO1O2S1of>Q1RQ1PQ1JfUO1O2Q13Q1JfVO1Q1UQ1VQ14fVO1O2S1pO2p-0Q10g00`XS1qg00a8S1rO1g00adS1sQ1rO1g00bDS1tQ10f1O2S1ug00bbS1vQ10O1g00c@S1wg00cdS1xQ10O1g00dOS1yg00dnS1zQ1zg00eNS1{g00enS1|Q1xQ10O1Q1yQ1zQ1zQ1{g00fRS1}Q1xQ10O1Q1yQ1zQ1zQ1{g00g6S1~Q10g00gaS20Q10Q1PO2S21g00hDS22g00hkS23Q10Q17O2S24O4g00iNS25O7S26g00inS27Q1xQ10O1Q1yQ1zQ1zQ1{f3O6O7S28g00jRS29Q1zO1Q26O8g00k4Q1xQ10O1Q1{O2S2:g00kVf0f2g00lHS2;g00lbS2<g00mBS2=O2Q1>Q2<g00mbf0f2O2Q2=O3dg00nNQ10Q1Pf1O3O4S2>i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__p1pB0125S2?p-0Q10Q1:Q1RQ1Pf0O2S2@f1O2Q1RQ1Pf1O2S2ApB1000pB1124pB1125S2Bf0Q1RQ14fXO1Q1TO2Q14fXO1fDO3i267__arithpB2126i272H2pB0127i282H1pB0128f1f0O2n2001000000121000000i292H0pB0129i2:1HpB012:f1f0O2n2001000000121000000i2;7__sat32pB212;i2<7__sat33pB212<O6Q1:Q1RQ1PQ1?Q1JfMO1g00nmS2CQ1bQ1UQ1VQ14fMO1O2O2O2S2DO2Q13Q2DQ1UQ1VQ1?Q14fMO1Q1CO2O2O2O2g00oJQ1VQ1?Q14fNO1Q1CO2S2EQ1TQ1cQ1VQ2EO2S2FQ1dQ1RQ1PQ1?Q14fOO1Q1CO2S2GO2Q13Q1PQ1UQ1VQ1?Q14fPO1Q1CO2S2HO2O2pB1000pB1000S2IQ1gQ1hQ1iQ1VQ1?Q14fQO1Q1CO2S2Jf1O3pB0000pB0120S2KQ1gQ1hQ1RQ1PQ1UQ1VQ2JO2S2LO2pB1000pB1120S2MQ1cQ1VQ14fPO1O2S2NQ1dQ1RQ1PQ14fQO1O2Q13Q1PQ1UQ1VQ14fRO1O2S2OO2pB1000pB1000S2PQ1gQ1hQ1iQ1VQ14fSO1f1O3pB0000pB0120S2QQ1gQ1hQ1RQ1PQ1nO2pB1000pB1120S2RQ1:Q1RQ1PQ1?Q1JfRO1Q2CQ1mQ2OO2O2S2SO2S2TQ13Q2SQ1UQ1VQ1?Q14fRO1Q1CO2S2UO2S2VO2S2WQ1df4Q1RQ1PQ1?Q1JfTO1Q2CQ1YfXQ1DfTO1O2Q1UQ1VQ14fTO1O2O2O2O2S2XQ13Q1?Q1JfUO1Q2CQ1YfYQ1DfUO1O2Q1UQ1VQ14fUO1O2S2YO2O2S2ZQ1UQ1VQ1?Q14fUO1Q1CO2O2S2[O2S2\Q1:Q1RQ1PQ1YfZQ1DfVO1O2S2]O2S2^Q13Q2]Q1^O2S2_Q1df9Q1RQ1PQ1Yf\Q1DfXO1O2S2`O2S2aQ13Q1Yf]Q1DfYO1O2S2bQ1^O2S2cQ1:Q1RQ1PQ1JfZO1O2S2dQ13Q1JfZO1Q1UQ1VQ14fZO1O2S2eO2S2fQ1dfEQ1RQ1PQ1Jf\O1O2S2gQ13Q1Jf]O1Q1UQ1VQ14f]O1O2O2S2hQ1qQ1rO1Q1sQ1rO1g0101S2iQ10O1Q1vQ10O1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21g010OS2jQ20Q10Q1VO2S2kO4Q25O7Q2:Q2>pB2121pB2122pB2123Q1df0pB2126i2=2H4pB012=i2>2H3pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212;pB212<i2?7__sat34pB212?i2@7__sat35pB212@Q2FQ2IQ2KQ2MQ2NQ2PQ2QQ2RQ1:Q2TQ2WQ1RQ1?Q14fSO1Q1CO2S2lQ1TO2f4Q2XQ2\Q1:Q2^Q2_Q1RQ1?Q14fWO1Q1CO2S2mQ1TO2S2nf9Q2aQ2cQ1:Q2dQ2fQ1RQ1?Q14f[O1Q1CO2S2oQ1TO2S2pfEQ2gQ2hQ10Q1qQ1rO1Q1sQ1rO1Q1uQ1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q24Q2jQ20Q10Q19O2O4Q25O7S2qQ29Q1zO1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10g0116S2rQ10Q24Q20Q10Q1CO2S2sO3S2tQ22Q20Q10Q1TO2S2uO4Q25O7S2vO8Q2:Q2>pB2121pB2122pB2123pB0124Q10Q13f0Q19O2S2wQ1RQ1?f1Q1CO2S2xQ1TO2pB1000pB1124f0Q14f_O1fGO2pB2126pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212;pB212<pB212?pB212@O5Q1RQ1UQ1VQ2EO2Q1UQ1VQ1TO2S2yO2g011YS2zQ10Q1DfOO1Q10Q1:Q11fRg0127S2{g013XS2|g015;S2}fQg016^S2~Q1?Q1IfQO1g017oS30Q1WQ10Q1XfUO1f0O3Q1KfQO1O2O2O1O2g019?S31Q1?Q1KfQO1Q1CO2O1O2Q1?f0Q15Q17O1O2S32O2g01:PS33Q1?Q1DfPO1Q15Q17O1O2S34Q1HfPO1Q1?Q1JfPO1g01<1S35Q1YfTQ1DfPO1O2S36Q14fPO1O2S37O2Q2HQ1OfPO1O5S38O3Q1:Q12Q38O1Q1:Q1>Q10Q2HQ2HO3S39Q1:Q1>Q10Q34Q34O3S3:Q1>Q10g01<QS3;Q2CQ1CQ34O2Q2HO2Q3;Q2CQ1CQ1DfPO1O2Q14fPO1O2O3S3<O2S3=O2S3>O2S3?O2i2A1zpB012AQ2zQ10Q14fOO1Q10Q1:Q11fRQ2{Q2|Q2}fQQ2~Q1?Q1IfQO1Q30Q1WQ10Q1XfUO1Q1DfPO1O3S3@f0O2O2O1O2Q31Q1?f0Q1CO2O1O2Q34O2Q38O3Q3?O2pB012AQ2zQ10Q1JfOO1Q10Q1:Q11fRQ2{Q2|Q2}fQQ2~Q1?f0Q30Q3@Q14fPO1O2O2O1O2Q31Q2HO1S3AO2Q34O2Q38O3Q3?O2pB012AQ2zQ10Q1kQ10Q1:Q11fRQ2{Q2|Q2}fQQ2~Q1?Q1JfPO1Q30f0Q14fPO1O2O2O1O2Q3AO2Q34O2Q38O3Q3?O2pB012Ag01<nS3BQ35Q1kQ14fOO1O2S3CQ2zQ10Q2CQ1kQ1eO2Q10Q1:Q2@Q13f0Q1UQ1VQ15Q1\O1S3DO2S3EO2O2pB012Ag01>BQ14fOO1Q1cQ1VQ2GO2Q1dQ1RQ1PQ2HO2Q13Q1PQ2LO2pB1000pB1000Q1gQ1hQ1iQ1VQ2Uf1O3pB0000pB0120Q1gQ1hQ1RQ1PQ2VO2pB1000pB1120Q1cQ1VQ1TO2S3FQ1dQ1RQ1PQ1TO2Q13Q1PQ2yO2pB1000S3GpB1000S3HQ1gQ1hQ1iQ1VQ1Tf1O3pB0000pB0120S3IQ1gQ1hQ1RQ1PQ2yO2pB1000pB1120S3JQ1cQ1VQ14fSO1O2Q1dQ1oQ13Q1PQ2YO2pB1000pB1000Q1gQ1hQ1iQ1VQ14fVO1f1O3pB0000pB0120Q1gQ1hQ1RQ1PQ1pO2pB1000pB1120Q1:Q1RQ1PQ2ZO2Q2\Q1RQ1PQ14fVO1O2f7Q1RQ1PQ1?Q1JfWO1Q2CQ1Yf[Q1DfWO1O2Q1UQ1VQ14fWO1O2S3KO2S3LO2S3MO2S3NQ13Q1?Q1JfXO1Q2CQ2`Q1UQ1VQ14fXO1O2S3OO2O2S3PQ1UQ1VQ1?Q14fXO1Q1CO2O2O2S3QQ1:Q1RQ1PQ2bO2Q2cQ1RQ1PQ14fZO1O2f<Q1RQ1PQ1Yf_Q1Df[O1O2S3RO2Q13Q1Yf`Q1Df\O1O2S3SQ1^O2S3TQ1:Q1RQ1PQ1Jf]O1O2Q2hQ1RQ1PQ14f^O1O2fHQ1RQ1PQ1Jf_O1O2Q13Q1Jf`O1Q1UQ1VQ14f`O1O2O2S3UQ2?Q2Bf0Q1RQ14fbO1Q1TO2Q14fbO1fNO3pB2126pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000i2B7__sat40pB212Bi2C7__sat41pB212Ci2D7__sat42pB212Di2E7__sat43pB212Ei2F7__sat44pB212Fi2G7__sat45pB212GS3VO2Q1fg01?cS3WQ1RQ1PQ2CQ36Q1jO2S3XO2Q13Q3XQ3EO2Q1cQ1VQ2HO2S3YQ1dQ1RQ1PQ2JO2Q13Q1PQ2VO2pB1000pB1000S3ZQ1gQ1hQ1iQ1VQ2lf1O3pB0000pB0120S3[Q1gQ1hQ1RQ1PQ1UQ1VQ2lO2O2pB1000pB1120S3\Q3FQ3HQ3IQ3JQ1cQ1VQ14fTO1O2S3]Q1dQ1RQ1PQ14fUO1O2Q13Q1PQ1pO2pB1000pB1000S3^Q1gQ1hQ1iQ1VQ14fWO1f1O3pB0000pB0120S3_Q1gQ1hQ1RQ1PQ3KO2pB1000pB1120S3`Q1:Q1RQ1PQ1?Q1JfVO1Q2CQ2]Q1pO2O2S3aO2S3bQ13Q3aQ1UQ1VQ1?Q14fVO1Q1CO2S3cO2S3dO2S3eQ1RQ1PQ3LO2f8Q1RQ1PQ3PO2S3fQ13Q1?Q1JfYO1Q2CQ2bQ1UQ1VQ14fYO1O2S3gO2O2S3hQ1UQ1VQ1?Q14fYO1Q1CO2S3iO2O2S3jQ1:Q1RQ1PQ1Yf^Q1DfZO1O2S3kO2S3lQ13Q3kQ1^O2S3mQ1RQ1PQ2CQ3RQ1UQ1VQ14f[O1O2O2S3nO2f=Q1RQ1PQ3SO2S3oQ13Q1YfaQ1Df]O1O2S3pQ1^O2S3qQ1:Q1RQ1PQ1Jf^O1O2S3rQ13Q1Jf^O1Q1UQ1VQ14f^O1O2S3sO2S3tQ1RQ1PQ2CQ1YfcQ1Df_O1O2S3uQ1UQ1VQ14f_O1O2O2S3vO2fIQ1RQ1PQ1Jf`O1O2S3wQ13Q1JfaO1Q1UQ1VQ14faO1O2O2S3xp-0Q10Q10Q10Q10g01@>S3yQ1rg01@^S3zg01AJS3{Q10g01B3S3|Q10g01B\Q10g01CEQ10Q16Q1@Q16Q17O1O1O1g01CfQ10g01DGS3}Q10Q15Q17O1O2Q17Q3}Q10Q1PO2O4O3O2S3~Q3{Q10Q3|Q10g01DhS40Q10g01EQS41Q41Q41Q41g01F0S42O1O1S43O1S44O1S45O2S46Q40Q10Q43O2S47O3Q47O3S48O3Q3{Q10Q3|Q10Q3~Q40Q10Q42O2S49O3Q3{Q10Q3|Q10g01FOQ10Q15Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1]O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2S4:Q3|Q10Q40Q10Q44O2S4;Q48O3O3Q3{Q10Q3|Q10Q4;Q4;O3Q3|Q10Q4:Q3|Q10Q4;Q49O3O3O3O3O3O3g01G8S4<O2Q1qQ1rO1O3Q1sQ1rO1g01GdS4=Q10Q4=Q10Q2iQ10O1f2Q4=Q10Q1tQ10f3O2S4>f4Q1tQ10f4O2S4?O4O4f1Q2iQ10O1O4Q1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q2jQ23Q10Q1@Q17O1O2S4@O4Q25O7Q29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q23Q10Q1@Q18O1O2S4AQ22g01HBS4BQ10Q2kg01HeS4CQ1SO1O3O4Q25O7S4DQ29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q26Q29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1|Q1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22Q23Q10Q1@Q16Q1@Q17O1O1O1O2O4Q25O7S4EQ27Q1xQ10O1Q1yQ1zQ1zQ1{f6O6O7Q29Q1zO1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22g01ICS4FQ10Q24Q4@O3S4GO4Q25O7O8O8O8O8Q2:Q2>pB2121pB2122pB2123pB0124i2H4__x2pB012Hi2I4__x3pB012Ii2J4__x4pB012JpB0125p-0Q10Q10Q10Q10Q13Q1Pf1O2Q1Rf4Q2yO2S4HQ1RQ1Pf2O2Q1:Q1RQ1Pf5O2f7O2Q1RQ1PQ2Cf4f5O2O2pB1000pB1000pB1000pB1000pB1124pB112HpB112IpB112JpB1125f0Q1RQ14fcO1Q1TO2S4IQ1UQ1VQ1?Q14fcO1Q1CO2O2S4JQ14fcO1Q1UQ1VQ14fcO1O2S4KQ1YfgQ1DfcO1O2S4LfCfDf6fOO9pB2126i2K2H5pB012KpB012=f1f0O2n2001000000121000000pB012>pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212Gg01IfS4MQ1VQ1TQ3DQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ13Q15Q17O1Q1VO2S4Nf8Q3fQ3jQ1:Q3lQ3mQ4Nf=Q3oQ3qQ1:Q3rQ3tQ4NfIQ3wQ3xQ1qQ1rO1Q1sQ1rO1Q2iQ10O1Q1vQ10O1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q20Q10Q15Q17O1O2S4OQ2jQ2kO4Q25O7Q2:Q2>pB2121pB2122pB2123Q4Nf0pB2126S4PpB012KpB012=f1f0O2n2001000000121000000pB012>pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ1RQ1PQ3DO2S4Qf8Q3fQ3jQ1:Q3lQ3mQ4Qf=Q3oQ3qQ1:Q3rQ3tQ4QfIQ3wQ3xQ1qQ1rO1Q1sQ1rO1Q2iQ10O1Q1vQ10O1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22Q20Q10Q3DO2S4RO4Q25O7Q2:Q2>pB2121pB2122pB2123Q4Qf0pB2126S4SpB012KpB012=f1f0O2n2001000000121000000pB012>pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ13Q1TQ3DO2S4Tf8Q3fQ3jQ1:Q3lQ3mQ4Tf=Q3oQ3qQ1:Q3rQ3tQ4TfIQ3wQ3xQ1qQ1rO1Q1sQ1rO1Q2iQ10O1Q1vQ10O1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q2uQ2jQ4RO4Q25O7Q2:Q2>pB2121pB2122pB2123Q4Tf0pB2126S4UpB012KpB012=f1f0O2n2001000000121000000pB012>pB0127f1f0O2n2001000000121000000pB0128pB0129f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GO6Q13Q2yQ3EO2S4VQ3FQ3HQ3IQ3JQ1cQ1VQ2lO2S4WQ1dQ1RQ1PQ1?Q14fTO1Q1CO2O2Q13Q1PQ2[O2pB1000pB1000S4XQ1gQ1hQ1iQ1VQ3cf1O3pB0000pB0120S4YQ1gQ1hQ1RQ1PQ3dO2pB1000pB1120S4ZQ1cQ1VQ3DO2S4[Q1dQ4QQ13Q1PQ3EO2pB1000S4\pB1000S4]Q1gQ1hQ1iQ1VQ3Df1O3pB0000pB0120S4^Q1gQ1hQ1RQ1PQ3EO2pB1000S4_pB1120S4`Q1cQ1VQ14fWO1O2S4aQ1dQ1RQ1PQ14fXO1O2Q13Q1PQ3gO2pB1000pB1000S4bQ1gQ1hQ1iQ1VQ14fZO1f1O3pB0000pB0120S4cQ1gQ1hQ1RQ1PQ2eO2pB1000pB1120S4dQ1:Q1RQ1PQ3hO2S4eQ3jQ13Q2CQ3kQ2eO2S4fQ3EO2f;Q1RQ1PQ1?Q1Jf[O1Q3nO2S4gO2S4hQ13Q1?Q1Jf\O1Q2CQ3SQ1UQ1VQ14f\O1O2O2O2Q1UQ1VQ1?Q14f\O1Q1CO2O2O2S4iQ1:Q1RQ1PQ3pO2S4jQ3qQ13Q2CQ1YfbQ1Df^O1O2S4kQ3sO2S4lQ3EO2f@Q1RQ1PQ3uO2S4mQ13Q1YfdQ1Df`O1O2Q1^O2S4nQ1:Q1RQ1PQ1JfaO1O2S4oQ3xQ13Q2CQ1YffQ1DfbO1O2Q1UQ1VQ14fbO1O2O2S4pQ3EO2fLQ1RQ1PQ1JfcO1O2S4qQ13Q1JfdO1Q1UQ1VQ14fdO1O2O2S4rf=fDO1Q1RQ1PQ14feO1O2Q13Q1PQ1UQ1VQ14ffO1O2O2pB1000S4sf@fEO1Q4\fCfFO1Q1RQ1PQ1?Q14fgO1Q1CO2O2Q13Q1PQ1UQ1VQ1?Q14fhO1Q1CO2O2O2pB1000S4tfFfGO1Q3Gp-0Q10Q10Q10Q10Q10Q10Q3yQ1rQ3zQ3{Q10Q3|Q10Q3{Q10Q4;g01JMQ10Q3}Q10g01K6Q17O1O2Q40Q10Q41Q42O1O2S4uO3O3Q40Q10Q41Q41Q45O1S4vO1O2S4wO3Q3{Q10Q3|Q10Q4wQ3{Q10Q46Q4uO3O3Q3{Q10Q3|Q10Q4wQ40Q10Q4vO2O3Q3|Q10Q4wQ49O3O3O3O3Q4<O2Q1qQ1rO1O3Q1sQ1rO1Q4=Q10Q4=Q10Q4=Q10Q4?f6Q2iQ10O1O4f2Q4=Q10Q1tQ10f5O2S4xf6Q1tQ10f6O2O4O4f1Q4=Q10Q2iQ10O1f6Q4>O4O4Q1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22Q2kO4Q25O7Q29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{g01KTQ1xQ10O1Q1yQ1zQ1zQ1{O5Q29Q1zO1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22Q4BQ10Q2kQ4CQ1\O1O3S4yO4Q25O7O8O8Q29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q4DQ29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q2rQ10Q23Q10Q1BO2S4zQ4GO3Q2jQ4AO4Q25O7Q29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22Q4zO4Q25O7Q29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1|Q1xQ10O1Q1yQ1zQ1zQ1{Q4EQ27Q1xQ10O1Q1yQ1zQ1zQ1{f8O6O7Q29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q23Q10Q18O2g01L8S4{Q4zO4Q25O7Q29Q1zO1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q4GQ2jQ4yO4Q25O7O8O8O8O8O8O8Q2:Q2>pB2121pB2122pB2123pB0124pB012HpB012IpB012Ji2L4__x5pB012Li2M4__x6pB012MpB0125p-0Q10Q10Q10Q10Q10Q10Q1gQ4_pB1000Q1Rf6Q2yO2Q13Q1?f5Q2Cf2f3O2S4|O2f7O2Q1RQ1Pf6O2S4}Q1:Q1RQ1Pf8O2f:O2Q1>Q10f7f8O3Q13Q2Cf6f7O2Q3EO2pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB112HpB112IpB112JpB112LpB112MpB1125f0Q1RQ14fjO1Q1TO2S4~Q1UQ1VQ1?Q14fjO1Q1CO2O2S50Q14fjO1Q1JfjO1Q1IfkO1Q1UQ1VQ14fjO1O2S51Q1YfnQ1DfjO1O2S52fCfKf=f6fVf_O=pB2126i2N7__sat47pB212NpB212GpB212EpB212Ci2O2H6pB012OpB012Kf1f0O2n2001000000121000000pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212Gi2P7__sat46pB212PpB212NpB2129O4pB212:Q3Cg01L_S53Q1kQ14fOO1Q3VO3O6O2Q1>Q10Q30Q1kQ14fOO1O2Q3CO3S54eQ54Q2zQ10Q37Q10Q1:Q11fSQ2{Q2|Q2}fRQ2~Q1?Q1JfQO1f0O2S55O1O2Q31Q2JO1S56O2Q1?Q1DfQO1Q15Q17O1O2S57O2S58Q33Q57Q1HfQO1Q1?Q1JfQO1Q35Q1lQ14fQO1O2O2Q2JQ1OfQO1O5S59O3Q1:Q12Q59O1Q1:Q1>Q10Q2JQ2JO3Q1:Q1>Q10Q57Q57O3Q1>Q10Q3;Q2CQ1CQ57O2Q2JO2Q3;Q2CQ1CQ1DfQO1O2Q14fQO1O2O3O2O2S5:O2O2pB012AQ2zQ10Q3XQ10Q1:Q11fSQ58Q33Q57Q1HfQO1Q55Q2JQ1OfQO1O5S5;O3Q1:Q12Q5;O1Q5:O2O2pB012AQ2zQ10Q1?Q1JfPO1Q3XO2S5<Q10Q1:Q11fSQ2{Q2|Q2}fRf0O2Q56O2Q57O2Q33Q57Q1HfQO1Q1?Q1JfQO1Q2CQ1lQ1UQ1VQ14fQO1O2O2O2S5=Q2JQ1OfQO1O5S5>O3Q1:Q12Q5>O1Q5:O2S5?O2pB012AQ2zQ10Q2HQ10Q1:Q11fSQ2{Q2|Q2}fRQ5=O2f0O2Q57O2Q5>O3Q5?O2pB012AQ3WQ11fRQ2{Q2|Q2}fQQ5<O2Q2HO2Q34O2S5@Q33Q34Q1HfPO1Q5<Q2HQ1OfPO1O5S5AO3Q1:Q12Q5AO1S5BQ3>O2g01MHfRQ5@Q5AQ2;Q10Q34O2S5CQ1>Q10Q1FQ5@O1Q1DQ5AO1S5DO3efFQ1>Q10Q1GQ5@O1Q1HQ5AO1S5EO3eQ2;Q10Q5<O2Q1>Q10Q1IQ5@O1Q1JQ5AO1S5FO3eQ2;Q10Q2HO2S5GQ1>Q10Q1KQ5@O1Q14Q5AO1S5HO3efCQ1>Q10Q1LQ10Q1MQ5@O1S5IO2fRO3efBQ1NQ5IQ1OQ5AO1Q1PfRO4eO9Q3WQ5BQ3>g01NeQ5AQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ1:Q1RQ1PQ2mO2Q2nO2f8Q3fQ3jQ1:Q3lQ3mQ1:Q1RQ1PQ2oO2Q2pO2f=Q3oQ3qQ1:Q3rQ3tQ1:Q1RQ1PQ1?Q14f_O1Q1CO2S5JO2Q1RQ5JQ1TO2O2fIQ3wQ3xp-0Q10Q1qQ1rO1Q1sQ1rO1Q1uQ1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q2qQ29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q28Q29Q1zO1Q1|Q1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22Q2tO4Q25O7S5KQ2vO7O8O8Q2:Q2>pB2121pB2122pB2123pB0124pB0125p-0Q10Q2wQ1:Q2Af2O2Q1:Q1RQ1PQ1?f2Q1CO2S5LO2Q1RQ5LQ1TO2O2pB1000pB1000pB1124pB1125f0Q4IQ14fcO1fKfOO4pB2126pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GQ1:Q1RQ1PQ5HO2Q1RQ5HQ1TO2O2eQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ1:Q3NQ13Q3MQ1UQ1VQ2mO2O2O2f8Q3fQ3jQ1:Q3lQ3mQ1:Q4hQ13Q4gQ1UQ1VQ2oO2O2S5MO2f=Q3oQ3qQ1:Q3rQ3tQ1:Q1RQ1PQ1?Q1Jf_O1Q3vO2S5NO2Q13Q5NQ1UQ1VQ5JO2O2O2fIQ3wQ3xQ10Q10Q10Q10Q1qQ1rO1Q1sQ1rO1Q4=Q10Q4=Q10Q4?f2Q2iQ10O1O4f1Q4>O4Q1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q2rQ10Q24Q4FQ10Q4@Q23Q10Q16Q17O1O2O3O3S5OQ2jQ23Q10Q1AO2O4Q25O7S5PQ29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22Q5OO4Q25O7S5QQ29Q1zO1Q1|Q1xQ10O1Q1yQ1zQ1zQ1{Q5QQ5PO7O8O8Q2:Q2>pB2121pB2122pB2123pB0124pB012HpB012IpB012JQ10Q10Q10Q10Q13Q1?f0Q2Cf1f2O2O2f3O2Q1RQ1PQ1?f1Q4|O2S5RO2Q1:Q1RQ1PQ1?f2Q2Cf3f4O2O2S5SO2S5TQ13Q5Sf5O2O2pB1000pB1000pB1124pB112HpB112IpB112Jf0Q4JQ4KQ4LQ1JfcO1f9f:O6pB2126pB012=pB012>f1f0O2n2001000010121000000pB0127pB0128f1f0O2n2001000010121000000pB0129pB012:f1f0O2n2001000010121000000pB212BpB212CpB212DpB212EpB212FpB212GQ1:Q1RQ1PQ5FO2Q13Q5FQ1UQ1VQ5HO2O2O2eQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ1RQ1PQ1?Q1DfWO1Q15Q17O1O2S5UO2f8Q3fQ3jQ1:Q3lQ3mQ1RQ1PQ1?Q1Df[O1Q15Q17O1O2S5VO2f=Q3oQ3qQ1:Q3rQ3tQ1RQ1PQ1?Q1Df_O1Q15Q17O1O2S5WO2fIQ3wQ3xQ10Q1qQ1rO1Q1sQ1rO1Q1uQ1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q26Q29Q1zO1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q21Q22Q2rQ10Q24Q4OO3S5XO4Q25O7O8Q2:Q2>pB2121pB2122pB2123pB0124Q10Q2@Q1RQ1PQ1?f1Q15Q17O1O2O2pB1000pB1124f0Q1DfcO1fMO2pB2126pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GQ1RQ1PQ5DO2eQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ1RQ1PQ1HfWO1O2f8Q3fQ3jQ1:Q3lQ3mQ1RQ1PQ1Hf[O1O2f=Q3oQ3qQ1:Q3rQ3tQ1RQ1PQ1Hf_O1O2fIQ3wQ3xQ10Q1qQ1rO1Q1sQ1rO1Q1uQ1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q26Q29Q1zO1Q26O8Q2:Q2>pB2121pB2122pB2123pB0124Q10Q2@Q2ApB1000pB1124f0Q1HfcO1fLO2pB2126pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GQ1RQ1PQ5EO2eO5Q3WQ39Q3=Q5GQ3WQ3:Q3<Q5CQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ1>Q10Q3;Q2CQ1CQ5UO2Q2mO2Q3;Q2CQ1CQ1DfWO1O2Q14fWO1O2O3f8Q3fQ3jQ1:Q3lQ3mQ1>Q10Q3;Q2CQ1CQ5VO2Q2oO2Q3;Q2CQ1CQ1Df[O1O2Q14f[O1O2O3f=Q3oQ3qQ1:Q3rQ3tQ1>Q10Q3;Q2CQ1CQ5WO2Q5JO2Q3;Q2CQ1CQ1Df_O1O2Q14f_O1O2O3fIQ3wQ3xQ10Q10Q1qQ1rO1Q1sQ1rO1Q4=Q10Q1tQ10f2O2f1Q2iQ10O1O4Q1vQ10O1Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10g01PAS5YQ10Q4FQ10Q2sQ5XO3Q2rQ10Q4@Q2sO3O3Q4{Q5YQ10Q4FQ10Q2sQ24O3Q4@O3O4Q25O7Q2:Q2>pB2121pB2122pB2123pB0124pB012HQ10Q10Q1>Q10Q3;Q2CQ1CQ32O2Q2xO2Q3;Q2CQ1Cf0O2f1O2O3pB1124pB112Hf0Q14fcO1Q1DfcO1O2pB2126pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GO4O4O4O4Q3Ag01PdQ2HQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ1cQ1VQ15Q1[O1S5ZO2Q1dQ1RQ1PQ5ZO2Q13Q1PQ1UQ1VQ5ZO2S5[O2pB1000pB1000Q1gQ1hQ1iQ1VQ5Zf1O3pB0000pB0120Q1gQ1hQ1RQ1PQ5[O2pB1000pB1120Q1cQ1VQ14fVO1O2Q1dQ1RQ1PQ14fWO1O2S5\Q13Q1PQ3OO2pB1000pB1000Q1gQ1hQ1iQ1VQ14fYO1f1O3pB0000pB0120Q1gQ1hQ1RQ1PQ3gO2pB1000pB1120Q1:Q3fQ3QQ1:Q1RQ1PQ3iO2Q13Q3iQ5[O2O2f:Q1RQ1PQ1?Q1JfZO1Q4fO2S5]O2S5^Q5MQ1:Q3oQ3TQ1:Q1RQ1PQ1?Q14f]O1Q1CO2S5_O2Q13Q5_Q5[O2O2f?Q1RQ1PQ4kO2Q13Q3uQ1^O2Q1:Q3wQ3UQ1:Q1RQ1PQ1?Q14faO1Q1CO2S5`O2Q13Q5`Q5[O2O2fKQ1RQ1PQ1JfbO1O2Q13Q1JfcO1Q4KO2Q10Q1qQ1rO1Q1sQ1rO1Q1uQ1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1|Q1xQ10O1Q1yQ1zQ1zQ1{Q26Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q24Q22Q2uO4Q25O7O7Q29Q1zO1Q1|Q1xQ10O1Q1yQ1zQ1zQ1{Q5KQ1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q2tQ2jQ4BQ10Q2kQ4CQ1[O1O3O4Q25O7O7O8Q2:Q2>pB2121pB2122pB2123pB0124Q10Q1:Q2@Q1Rf0Q1TO2O2Q1:Q1RQ1PQ2xO2Q13Q2xQ5[O2O2pB1000pB1124f0Q14feO1fQO2pB2126pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GpB212PpB212NO2O6Q2~Q5<O1Q3BQ5<Q4MQ1VQ1TQ3DQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ4Nf8Q3fQ3jQ1:Q3lQ3mQ4Nf=Q3oQ3qQ1:Q3rQ3tQ4NfIQ3wQ3xQ4PpB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ4Qf8Q3fQ3jQ1:Q3lQ3mQ4Qf=Q3oQ3qQ1:Q3rQ3tQ4QfIQ3wQ3xQ4SpB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GQ3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ4Tf8Q3fQ3jQ1:Q3lQ3mQ4Tf=Q3oQ3qQ1:Q3rQ3tQ4TfIQ3wQ3xQ4UpB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GO6Q4VQ3FQ3HQ3IQ3JQ4WQ4XQ4YQ4ZQ4[Q4]Q4^Q4`Q4aQ4bQ4cQ4dQ1:Q4eQ3jQ1:Q5^Q13Q5]Q3EO2O2f;Q4hQ4iQ1:Q4jQ3qQ1:Q1RQ1PQ1?Q1Jf^O1Q4lO2S5aO2Q13Q5aQ3EO2O2f@Q4mQ4nQ1:Q4oQ3xQ1:Q1RQ1PQ1?Q1JfbO1Q4pO2S5bO2Q13Q5bQ3EO2O2fLQ4qQ4rf=fDO1Q4sf@fEO1Q4\fCfFO1Q4tfFfGO1Q3Gp-0Q10Q10Q10Q10Q10Q3yQ1rQ3zQ3{Q10Q46Q3{Q10Q4;Q49O3O3Q4<O2Q1qQ1rO1O3Q1sQ1rO1Q4=Q10Q4=Q10Q2iQ10O1f2Q4=Q10Q4?f5Q4xO4O4f1Q4>O4Q1vQ10O1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q4DQ29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q5OQ2jQ4AO4Q25O7Q29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q5QQ29Q1zO1Q1wQ1xQ10O1Q1yQ1zQ1zQ1{Q1|Q1xQ10O1Q1yQ1zQ1zQ1{Q4EQ27Q1xQ10O1Q1yQ1zQ1zQ1{f7O6O7Q29Q1zO1Q1|Q1xQ10O1Q1yQ1zQ1zQ1{Q5QQ1}Q1xQ10O1Q1yQ1zQ1zQ1{Q1~Q10Q5OQ2jQ4yO4Q25O7O7O8O8O8O8Q2:Q2>pB2121pB2122pB2123pB0124pB012HpB012IpB012JpB012LpB0125p-0Q10Q10Q10Q10Q10Q4HQ13Q5Rf5O2Q5TQ1:Q4}f8O2Q1:Q1RQ1PQ1?f4Q2Cf5f6O2O2S5cO2Q13Q5cQ3EO2O2pB1000pB1000pB1000pB1000pB1124pB112HpB112IpB112JpB112LpB1125f0Q4~Q50Q14fjO1Q51Q52Q1JfjO1fKf=f>fVO:pB2126pB212NpB212GpB212EpB212CpB012KpB012=f1f0O2n2001000010121000000pB012>pB0127f1f0O2n2001000010121000000pB0128pB0129f1f0O2n2001000010121000000pB212BpB212CpB212DpB212EpB212FpB212GpB212PpB212NpB212:O2O6Q37Q53Q36Q14fPO1Q3YQ3ZQ3[Q3\Q3FQ3HQ3IQ3JQ3]Q3^Q3_Q3`Q1:Q3bQ3eQ5\f8Q3fQ3jQ1:Q3lQ3mQ1RQ1PQ14f[O1O2f=Q3oQ3qQ1:Q3rQ3tQ1RQ1PQ14f_O1O2fIQ3wQ3xQ2?Q2Bf0Q4IQ14fcO1fOO3pB2126pB012=pB012>f1f0O2n2001000000121000000pB0127pB0128f1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB212BpB212CpB212DpB212EpB212FpB212GO3O6Q30Q36Q14fPO1O2f0O6i2Q3HshpB212QQ1WQ10Q1XfTO1Q1DfOO1O3f3O6Q1IfPO1fDO6Q1KfPO1fCO6Q1FfPO1fFO6Q1:Q11fQQ2{Q2|Q2}fPQ2~Q1?Q1IfPO1Q30Q1WQ10Q1XfTO1Q1FfPO1O3Q1KfPO1O2O2O1O2S5dQ31Q1?Q1KQ5dO1Q1CO2O1O2S5eQ1?Q1FQ5eO1Q15Q17O1O2O2Q33Q1?Q1DfOO1Q15Q17O1O2S5fQ1HfOO1Q1?Q1JfOO1Q3CO2Q2GQ1OfOO1O5S5gO3Q1:Q12Q5gO1Q1:Q1>Q10Q14Q5gO1S5hQ2GO3Q1:Q1>Q10Q1DQ5gO1S5iQ5fO3Q1>Q10Q3;Q2CQ1CQ5iO2Q5hO2Q3;Q2CQ1CQ1DfOO1O2Q14fOO1O2O3O2O2O2O2eQ1:Q11fQQ1;fTfPO2Q1<fSfOO2S5jO3Q1:Q12Q5jO1Q1:Q1>Q10Q14Q5jO1Q2GO3Q1:Q1>Q10Q1DQ5jO1Q5fO3Q1>Q10Q1EQ5jO1Q1EfOO1O3O2O2O2O2ei2R3H39pB212Ri2S3HpbpB212Si2T5HbytepB012Ti2U3HinpB012Uf1f0O2n2001000010121000000i2V1apB212Vi2W3H31pB012Wi2X2RopB012Xi2Y2RipB012Yi2Z2RhpB012Zi2[2RbpB012[f3f2f1f0O4i2\7rg_bitsi2]7rg_holdi2^5rg_ini2_6rg_outn10100001014112\12]12^12_pB012:i2`4HbufpB012`i2a2HlpB012ai2b2HbpB012bi2c2HhpB012ci2d2HopB012di2e2HipB012ef5f4f3f2f1f0O6i2f5fr_ini2g6fr_outi2h7fr_holdi2i7fr_bitsi2j6fr_leni2k6fr_bufn3000100001016112f12g12h12i12j12kpB012:i2l1XpB012li2m1spB012mi2n1fpB012ni2o1NpB012oi2p2sSpB012pi2q1cpB012qi2r1xpB012ro").
Qed.

Lemma fk_set_len : forall N f s v, frel N f s -> frel N (IF.fset_len f v) s.
Proof. intros N f s v [Hi Ho Hh Hb Hl Hbuf]. now constructor. Qed.
Lemma fk_set_dist : forall N f s v, frel N f s -> frel N (IF.fset_dist f v) s.
Proof. intros N f s v [Hi Ho Hh Hb Hl Hbuf]. now constructor. Qed.
Lemma fk_set_op : forall N f s v, frel N f s -> frel N (IF.fset_op f v) s.
Proof. intros N f s v [Hi Ho Hh Hb Hl Hbuf]. now constructor. Qed.
Lemma fk_set_from : forall N f s v, frel N f s -> frel N (IF.fset_from f v) s.
Proof. intros N f s v [Hi Ho Hh Hb Hl Hbuf]. now constructor. Qed.

(** [*out++ = v], the literal write. *)
Lemma fk_put : forall N f s v, frel N f s -> 0 <= RIF.f_out s < N ->
  frel N (IF.fset_out (IF.fset_ob f (arr_set (IF.f_ob f) (IF.f_out f) v)) (IF.f_out f + 1))
         (RIF.if_put v s).
Proof.
  intros N f s v [Hi Ho Hh Hb Hl Hbuf] Hout. unfold RIF.if_put.
  constructor; cbn [IF.fset_out IF.fset_ob IF.f_in IF.f_out IF.f_hold IF.f_bits IF.f_ob
                    RIF.f_in RIF.f_out RIF.f_hold RIF.f_bits RIF.f_buf]; try congruence.
  - now rewrite arr_len_set.
  - rewrite Ho. apply arr_rel_set; [exact Hbuf|]. intros _. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  Copies                                                                *)
(* ------------------------------------------------------------------------- *)

(** [n] single-byte copies on S5's side, innermost first (as RT's [if_copyn]). *)
Fixpoint cpn (n : nat) (x : IF.ffx) (f : IF.ffs) : IF.ffs :=
  match n with O => f | S k => cpn k x (IF.cp1 x f) end.

Lemma fk_cp1 : forall x c N f s i, frel N f s -> IF.f_from f = IF.FOut i ->
  0 <= i < N -> 0 <= RIF.f_out s < N ->
  frel N (IF.cp1 x f) (RIF.if_put (RIF.if_read c s (RIF.SrcOut i)) s)
  /\ IF.f_from (IF.cp1 x f) = IF.FOut (i + 1).
Proof.
  intros x c N f s i F Hfr Hi Ho. unfold IF.cp1. rewrite Hfr.
  cbn [IF.from_succ RIF.if_read].
  replace (arr_get (IF.f_ob f) i) with (RIF.f_buf s i) by (symmetry; apply (fr_buf _ _ _ F); lia).
  split; [|cbn [IF.f_from IF.fset_from IF.fset_out IF.fset_ob]; rewrite Hfr; reflexivity].
  pose proof (fk_put N f s (RIF.f_buf s i) F Ho) as H.
  destruct H as [Hi' Ho' Hh' Hb' Hl' Hbuf']. constructor; assumption.
Qed.

Lemma fk_cpn : forall x c n N f s i, frel N f s -> IF.f_from f = IF.FOut i ->
  0 <= i < RIF.f_out s -> RIF.f_out s + Z.of_nat n <= N ->
  frel N (cpn n x f) (fst (RIF.if_copyn n c s (RIF.SrcOut i)))
  /\ IF.f_from (cpn n x f) = IF.FOut (i + Z.of_nat n).
Proof.
  intros x c n. induction n as [|n IH]; intros N f s i F Hfr Hi Hn.
  - cbn [cpn RIF.if_copyn fst]. rewrite Z.add_0_r. now split.
  - cbn [cpn RIF.if_copyn].
    destruct (fk_cp1 x c N f s i F Hfr ltac:(lia) ltac:(lia)) as [F1 Hfr1].
    cbn [RIF.if_bump].
    destruct (IH N _ _ (i + 1) F1 Hfr1) as [F2 Hfr2].
    + cbn [RIF.if_put RIF.f_out]. lia.
    + cbn [RIF.if_put RIF.f_out]. lia.
    + split; [exact F2|]. rewrite Hfr2. f_equal. lia.
Qed.

Lemma fk_flen_cp1 : forall x f, IF.f_len (IF.cp1 x f) = IF.f_len f.
Proof. intros x [fi fo fh fb fl fd fop ffr fob]. reflexivity. Qed.

Lemma fk_cp1_len : forall x f v, IF.cp1 x (IF.fset_len f v) = IF.fset_len (IF.cp1 x f) v.
Proof. intros x [fi fo fh fb fl fd fop ffr fob] v. reflexivity. Qed.

Lemma fk_cpn_len : forall n x f v, cpn n x (IF.fset_len f v) = IF.fset_len (cpn n x f) v.
Proof.
  induction n as [|n IH]; intros x f v; [reflexivity|].
  cbn [cpn]. rewrite fk_cp1_len. apply IH.
Qed.

Lemma fk_len_len : forall f a b, IF.fset_len (IF.fset_len f a) b = IF.fset_len f b.
Proof. intros [fi fo fh fb fl fd fop ffr fob] a b. reflexivity. Qed.

Lemma fk_cpn_add : forall a b x f, cpn (a + b) x f = cpn b x (cpn a x f).
Proof. induction a as [|a IH]; intros b x f; [reflexivity|]. cbn [cpn Nat.add]. apply IH. Qed.

Definition do3_body (x : IF.ffx) : IF.ffs -> bool * IF.ffs :=
  fun f => let f := IF.cp1 x (IF.cp1 x (IF.cp1 x f)) in
           let f := IF.fset_len f (wrap32 (IF.f_len f - 3)) in
           (2 <? IF.f_len f, f).

Lemma fk_do3_eq : forall x f, IF.copy_do3 x f = loopZ (IF.f_len f + 1) (do3_body x) f.
Proof. reflexivity. Qed.

Lemma fk_do3_body : forall x f, do3_body x f
  = (2 <? wrap32 (IF.f_len f - 3), IF.fset_len (cpn 3 x f) (wrap32 (IF.f_len f - 3))).
Proof.
  intros x f. unfold do3_body. cbv zeta. cbn [cpn IF.f_len IF.fset_len].
  rewrite !fk_flen_cp1. reflexivity.
Qed.

Lemma fk_do3_loop : forall x q f n r, (1 <= q)%nat -> IF.f_len f = 3 * Z.of_nat q + r ->
  0 <= r <= 2 -> Z.of_nat q <= n -> 3 * Z.of_nat q + r < 2 ^ 32 ->
  loopZ n (do3_body x) f = IF.fset_len (cpn (3 * q) x f) r.
Proof.
  intros x q. induction q as [|q IH]; intros f n r Hq Hl Hr Hn Hlt; [lia|].
  rewrite loopZ_step by lia. rewrite fk_do3_body, Hl.
  rewrite (wrap32_id (3 * Z.of_nat (S q) + r - 3)) by lia.
  cbv beta iota.
  destruct q as [|q].
  - replace (2 <? 3 * Z.of_nat 1 + r - 3) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (3 * Z.of_nat 1 + r - 3) with r by lia. reflexivity.
  - replace (2 <? 3 * Z.of_nat (S (S q)) + r - 3) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (IH _ (n - 1) r) by (cbn [IF.f_len IF.fset_len]; lia).
    rewrite fk_cpn_len, fk_len_len.
    replace (3 * S (S q))%nat with (3 + 3 * S q)%nat by lia.
    rewrite fk_cpn_add. reflexivity.
Qed.

Lemma fk_tail : forall x g r, 0 <= r <= 2 ->
  IF.copy_tail x (IF.fset_len g r) = IF.fset_len (cpn (Z.to_nat r) x g) r.
Proof.
  intros x g r Hr. unfold IF.copy_tail. cbn [IF.f_len IF.fset_len].
  assert (r = 0 \/ r = 1 \/ r = 2) as [ -> | [ -> | -> ] ] by lia.
  - reflexivity.
  - cbn [Z.eqb negb Z.ltb Z.compare]. rewrite fk_cp1_len. reflexivity.
  - cbn [Z.eqb negb Z.ltb Z.compare]. rewrite fk_cp1_len.
    cbn [IF.f_len IF.fset_len Z.ltb Z.compare]. rewrite fk_cp1_len. reflexivity.
Qed.

(** S5's direct copy is [len] single-byte copies. *)
Lemma fk_copy_s5 : forall x f, 3 <= IF.f_len f <= 258 ->
  IF.copy_tail x (IF.copy_do3 x f)
  = IF.fset_len (cpn (Z.to_nat (IF.f_len f)) x f) (IF.f_len f mod 3).
Proof.
  intros x f Hl. rewrite fk_do3_eq.
  pose proof (Z.div_mod (IF.f_len f) 3 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (IF.f_len f) 3 ltac:(lia)) as Hm.
  assert (Hq : 1 <= IF.f_len f / 3) by (apply Z.div_le_lower_bound; lia).
  rewrite (fk_do3_loop x (Z.to_nat (IF.f_len f / 3)) f _ (IF.f_len f mod 3)) by lia.
  rewrite fk_tail by lia. rewrite <- fk_cpn_add.
  f_equal. f_equal. lia.
Qed.

Lemma fk_copyn_add : forall a b c s r,
  RIF.if_copyn (a + b) c s r
  = RIF.if_copyn b c (fst (RIF.if_copyn a c s r)) (snd (RIF.if_copyn a c s r)).
Proof. induction a as [|a IH]; intros b c s r; [reflexivity|]. cbn [RIF.if_copyn Nat.add]. apply IH. Qed.

Lemma fk_copy3w_ok : forall k c s r len, 0 <= len < 2 ^ 32 -> len / 3 < Z.of_nat k ->
  RIF.if_copy3w k c s r len = Some (RIF.if_copyn (3 * Z.to_nat (len / 3)) c s r, len mod 3).
Proof.
  ltac2:(KReplay.run1 (kr_t_IFastKit ()) [] "p%1p%2p%3p%4p%5p%6p'2g01R8S10g01RWQ10g001OS11g006RS12g01S8S13g004US14g00?nS15g00VbS16g00VDS17f0O2S18g00<IS19f0g00W>g00>FS1:g00DBS1;g00?IS1<O1O1S1=Q1:Q1;Q1;Q1;Q1;Q1;Q1<O1O1S1>O1O1O1S1?O1S1@O2S1AO2O2S1BQ19g01TZS1Cf1Q1:g00>dS1DQ1<O1O1S1EO2S1Fg01U7S1Gf5O1O2g00CKS1Hg01UWg01V9S1IQ1IQ12Q13O2S1JQ14O2S1KO1S1Lg01VYS1Mf6f5f4f3f2O5g01X=S1NQ1Kg01X_S1OQ1JQ14g01Y?S1Pg01ZbS1Qg01EQS1RQ1RQ1Rg01F0S1SO1O1S1TO1S1Ug01[9S1VQ1Cf2Q1EO2S1WO1O2f5f4f3O4g01[YS1Xf2Q1EO2O4O2S1YO3pB1000pB1000i203lenpB1120i211rpB1121i221spB1122i231cpB1123S1Zi241kpB0124Q11Q12Q13Q14Q1BQ19Q1FQ1GQ1SO1O2g01\9S1[f2Q1Eg01\ZS1\Q19Q1WQ1GQ1SO1O2Q19Q1WQ17O2S1]g01]AS1^Q14Q14Q19Q14f0i251xpB0125Q19Q14Q14g01]fQ19f1f0O2O1i261ypB0126pB0125S1_Q1WQ1Wg00lHS1`Q14Q1WO2Q1GQ1SO1Q14f0pB0125Q17O1S1ag01^DS1bQ10Q14Q14Q14Q1GQ1GQ14f0pB0125Q14f0pB0125Q10Q1`Q14Q1Gf0O1O2pB0125S1cQ1SQ17Q1`Q14Q17O2O<S1dO<f0O4S1eQ1]g01^iS1ff3Q1EO2S1gQ16Q17f3O2Q16Q17Q1EO2S1hQ16Q17Q1Cf5Q1EO2O2pB1000pB1000S1ig00_0Q1=Q1@O2S1jQ19Q17Q1=O2Q16Q17Q1@O2Q19Q17Q1AO2pB1000pB1000S1kQ16Q17Q1=O2S1lg00_XS1mg00`4Q1=Q1@f1O3pB0000i272HapB0127S1nQ1lQ1mQ16Q17Q1AO2pB1000pB1127S1og01_ZS1pf6Q1EO2S1qg01`;Q1HQ14Q1EQ17O3S1rO1S1sQ1HQ14f7g00CeS1tg00nmS1uQ1EQ1Cf7Q1EO2O2Q1Xf7Q1EO2S1vO2O3pB1000S1wg01`TS1xf7Q1EO2S1yQ19Q17Q1EO2S1zQ15Q16Q17Q1Xf8Q1EO2S1{O2Q19Q1{Q1EO2O2pB1000S1|g01a;S1}f8Q1EO2S1~Q19Q1EQ17O2S20Q15Q19Q1EQ1Xf9Q1EO2S21O2Q16Q21Q17O2O2pB1000S22g01abS23f9Q1EO2S24Q1rQ1HQ14Q1Cf:Q1EO2S25Q17O3pB1000S26g01bHS27f:Q1EO2S28Q1rQ1HQ14Q1Xf;Q1EO2S29f;O3pB1000S2:Q1Cf;Q1EO2S2;Q14Q1Xf<Q1EO2S2<Q14Q15Q16Q17f=O2S2=Q19f=Q1AO2S2>Q16Q17f>O2f<Q16Q17f?O2S2?Q19f@Q1AO2S2@f=f1O1Q1hQ16Q17f6O2S2ApB1000S2BQ14g00`XS2Cg00a8S2DO1g00adS2EQ2DO1g00bDS2FQ14f1O2S2Gg00bbS2HQ14O1g00c@S2Ig00cdS2JQ14O1g00dOS2Kg00dnS2LQ2Lg00eNS2Mg00fRS2NQ2JQ14O1Q2KQ2LQ2LQ2Mg00g6S2OQ14g00gaS2PQ14Q17O2S2Qg00hDS2Rg00hkS2SQ14Q1<O2S2TO4g00iNS2UO7S2Vg00jRS2WQ2LO1Q2VO8g00k4Q2JQ14O1Q2MO2S2Xg00kVf0f2Q1`g00lbS2Yg00mBS2ZO2S2[Q1HQ2Yg00mbf0f2O2Q2ZO3dg00nNQ14Q17f1O3O4S2\i284__ffpB2128i298__varmappB2129i2:5__witpB212:i2;4__x1pB012;Q14Q18Q16Q17f1O2S2]pB1000pB112;f0fCf3O2i2<7__arithpB212<i2=6__sat2pB212=i2>2H5pB012>i2?2H4pB012?f1f0O2n2001000000121000000i2@2r0pB212@i2A1qpB212Ai2B2H3pB212Bi2C2H2pB212Ci2D2H1pB212Di2E2H0pB212Ei2F1HpB212Fi2G6__sat0pB212Gi2H6__sat1pB212HpB212=i2I3Hk0pB212IQ1eQ1]Q1gQ1iQ1jQ1kQ1nQ1oQ1qQ1wQ1yQ1|Q1~Q22Q24Q26Q28Q2:Q2;Q14Q2<Q14Q15Q2=Q2>Q1zf<Q2?Q2@f=f1O1Q2BQ2CQ2DO1Q2EQ2DO1g0101S2^Q14O1Q2HQ14O1Q2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2Qg010OS2_Q2PQ14Q1EO2S2`O4Q2UO7Q2XQ2\pB2128pB2129pB212:Q1zf0pB212<S2apB212=pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212=pB212IO4Q16Q17Q1WO2Q1\Q19Q1Cf3Q1EO2S2bQ1GQ1SO1O2Q19Q2bQ17O2S2cQ1^Q14Q14Q19Q14f0pB0125Q19Q1_Q2bQ2bQ1`Q14Q2bO2Q1GQ1SO1Q1aQ1dO<f1O4Q2cQ1ff4Q1EO2Q16Q17f4O2Q1hQ16Q17Q1Cf6Q1EO2S2dO2pB1000pB1000Q1jQ1kQ1nQ1og01bnS2ef7Q1EO2Q16Q17f7O2S2fQ1hQ16Q17Q21O2pB1000pB1000Q1pf8Q1EO2Q1sQ1HQ14f9Q1tQ1uQ1EQ1Cf9Q1EO2O2Q21O2O3pB1000Q1xf9Q1EO2Q1zQ15Q16Q17Q1Xf:Q1EO2S2gO2Q19Q2gQ1EO2O2pB1000Q1}f:Q1EO2Q20Q15Q19Q1EQ29O2Q16Q29Q17O2O2pB1000Q23f;Q1EO2Q1rQ1HQ14Q1Cf<Q1EO2S2hQ17O3pB1000Q27f<Q1EO2Q1rQ1HQ14Q1Xf=Q1EO2S2if=O3pB1000Q1Cf=Q1EO2S2jQ14Q1Xf>Q1EO2S2kQ14Q15Q2?Q19f?Q1AO2Q1HQ1LQ1MQ1SfCfBfAf@O5Q1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1Vf2O1O2fCfBfAO4f1O4O2O3f>Q16Q17fAO2S2lQ19fBQ1AO2S2mf;f1O1Q1hQ16Q17f5O2pB1000S2nf?f2O1Q1hQ2fpB1000S2op-0Q14Q2CQ2DO1Q2EQ2DO1g01GdS2pQ14Q2Gf1Q2^Q14O1O4Q2HQ14O1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2SQ14Q1;Q1<O1O2S2qQ2_Q2QO4Q2UO7Q2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2QQ2RQ2qO4Q2UO7Q2WQ2LO1g00inS2rQ2JQ14O1Q2KQ2LQ2LQ2Mf3O6O8O8Q2XQ2\pB2128pB2129pB212:pB012;i2J4__p1pB012Jp-0Q14Q19f0Q17O2Q2]f3pB1000pB1000pB112;pB112Jf0Q1HQ1LQ1MQ1SfIfHfGfFO5Q1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1Vf8O1O2fIfHfGO4f7O4O2O3f8fBfCO4pB212<i2K6__sat3pB212KpB212Gi2L2H6pB012LpB012>f1f0O2n2001000000121000000pB212@pB212ApB212?pB212BpB212CpB212DpB212EpB212GpB212HpB212=pB212KpB212IpB212Fi2M2HkpB012Mi2N2HlpB012NpB0120pB0121pB0122pB0123Q10Q1ZQ11Q12Q13Q14Q1BQ19Q1FQ1GQ1Rf6O1O1O2g01c_Q1=f2O2g01dAS2sQ19Q1=f2O2Q16f2Q1=O2g01deS2tQ1=f2O2O3Q2tQ1=f3O2Q2YQ2sQ19Q1=f4O2S2uQ16f4Q1=O2Q1HQ1LQ2YQ1Lf1Q1IQ12Q13Q1LQ1PQ1Uf9f8f7O4S2vQ1Mf=f;f1f0g01eBS2wg01<QS2xf8Q1EO2O1O5i2O2s1i2P2r1n200112500012012O12PQ1NQ1KQ1OQ1JQ14Q1OQ12Q13f8f7O4f6O4O2n0100000020000Q1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ2dO1O2f9f8f7O4Q1Xf6Q1EO2S2yO4O2O3f1Q19Q1=f5O2Q2vQ1JQ1`Q1Jf0O2Q1HQ1JQ1PQ1Uf:f9f8O4f0O3Q1IQ12Q13Q1HQ1JQ1PQ1Uf<f;f:O4f0O3Q1HQ1LQ1IQ12Q13Q1Lf1Q1MfAf?f1f0Q2wQ2xf<Q1EO2O1O5n200112500012012O12PQ1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ25O1O2f=f<f;O4Q2gO4O2O3i2Q1EpB112Qf1Q12Q13Q1HQ1JQ1PQ1Uf?f>f=O4Q1OQ12Q13f1f0O4O3g011YS2zQ14Q2xf=Q1EO2S2{Q14Q1HQ1LQ1MfCfAf3f2f0O5Q1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ1Cf>Q1EO2S2|O1O2fAf@f?O4Q2kO4O2O3i2R1zpB012RQ2CQ1Ig01fZS2}Q14O1Q2}Q14O1O2S2~O1S30Q2EQ2~O1S31g01@>S32Q14f>Q2CQ14O1O3Q2EQ14O1g01gDg01h3S33f0f1g01hbQ14g01iLQ14g01j6Q14Q1<O2S34g01j`S35Q14Q1EO2S36O3g01kJQ14Q35Q14Q1:Q1<O1O2Q36O3O3S37Q34g01l4Q2[Q1HQ2Yg01lPQ14Q17Q1:Q1<O1Q1tQ1uQ2xg01mAS38g01m^S39g01n;S3:f1O:Q2EQ1IQ1IQ14g01n\O2g01oDQ14O1O2O1g01olQ14Q39g020RS3;Q14Q17Q1:Q1<O1Q1tQ1uQ2xQ38Q39Q3:Q33f0Q37O<Q3;Q14Q17Q1:Q1<O1Q1tQ1uQ2xQ38Q39Q3:Q33f0Q34O<O4i2S3lmppB212SQ2ZO3dO7S3<i2T7fv_listpB212Ti2U8hyp_listpB212UQ1HQ14Q1tQ2{Q1uQ1:Q1<O1Q1EO2S3=O2f=O3S3>eQ3>Q1HQ14Q1tQ2xf>Q1EO2S3?Q3=O2S3@f>O3S3Ag021?S3BQ14Q1HQ14O1g0229S3CQ14O1Q1Cf?Q1EO2S3DQ1CQ1tQ2xf?Q1EO2S3EQ3=O2S3FQ1EO2g022iS3GQ14Q14Q14i2V1bpB112Vi2W1apB112WS3Hg023VS3IQ14Q14Q14pB112VQ1HQ14O1Q3IQ14Q14Q1HQ14O1Q1HQ14O1O4S3JO4S3Kg024=Q3HQ3Kg0253S3LQ14Q14Q14pB112VQ3JQ3LQ14Q14Q1HQ14O1g025jQ14O1O4O4O3S3MQ1Cf?Q3Fg026YS3NQ14Q1HQ14O1g027DS3OQ14O1Q3Ff?f0O6Q1EQ1Eg0283S3PQ14Q1EO2S3QO:Q1tQ1CQ3EQ1EO2S3RQ1:Q1<O1O2S3SQ3SQ3PQ14Q3SO2O9i2X5lemmapB012Xf0Q2zQ14Q1tQ1CQ3?Q1EO2Q1:Q1<O1O2S3TQ14Q1HQ14f0Q3SO3pB012RQ1`Q14Q3TO2Q1CQ3@Q1EO2g028_Q3?Q1:Q1<O1Q1EQ1\Q19Q2|Q1GQ1RfCO1O1S3UO2Q19Q2|Q1tQ1GfCO1Q1:Q1<O1O2O2S3VQ1^Q14Q14Q19Q14f0pB0125Q19Q1_Q2|Q2|Q1`Q14Q2|O2Q3UQ14f0pB0125Q14Q1tf0Q1:Q1<O1O2pB0125S3WQ1GfCO1O1S3XO1Q1bQ10Q14Q14Q14Q1GQ1GQ14f0pB0125Q14f0pB0125Q1cQ1RfCO1Q3XQ1bQ10Q10Q14Q14Q1RQ1GQ1GQ3Wg029@S3YfCQ1GfCO1Q1`Q14Q1GfCO1O2O<O<O<f<O4Q3Vg029dS3ZfDO1Q16Q17Q1GfDO1O2Q1ff@Q1EO2Q16Q17f@O2Q1hQ16Q17Q1CfBQ1EO2O2pB1000pB1000Q1jQ1kQ1nQ1oQ1pfCQ1EO2Q1sQ1HQ14fDQ1tQ1uQ1EQ1CfDQ1EO2S3[O2Q1XfDQ1EO2S3\O2O3pB1000Q1xfDQ1EO2Q1zQ15Q16Q17Q1XfEQ1EO2S3]O2Q19Q3]Q1EO2O2pB1000Q1}fEQ1EO2Q20Q15Q19Q1EQ1XfFQ1EO2S3^O2Q16Q3^Q17O2O2pB1000Q23fFQ1EO2Q1rQ1HQ14Q1CfGQ1EO2S3_Q17O3pB1000Q27fGQ1EO2Q1rQ1HQ14Q1XfHQ1EO2S3`fHO3pB1000Q1CfHQ1EO2S3aQ14Q1XfIQ1EO2S3bQ14Q15Q16Q17fJO2Q19fJQ1AO2Q1sfIQ16Q17fLO2Q19fMQ1AO2f=f1O1Q2BQ2CQ2DO1Q2EQ2DO1Q2^Q14O1Q2HQ14O1g02:IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2`g01L8S3cQ2QO4Q2UO7O6Q2XQ2\pB2128pB2129pB212:Q1rg02:mpB1000f0pB212<S3di2Y6__sat5pB212YpB012LpB012>f1f0O2n2001000000121000000pB212@pB212ApB212?pB212BpB212DpB212EpB212FpB212Ki2Z6__sat4pB212ZpB212Yi2[4cstrpB212[pB212IO4O6O2pB212FQ1HQ14Q2jQ1tQ1CQ2{Q1EO2Q1:Q1<O1O2O3Q30Q31Q32Q14f?Q2CQ14O1O3Q2EQ14O1Q3<pB212TpB212UQ3AeQ3AQ1HQ14Q3Ff?O3Q3BQ14Q1HQ14O1Q3CQ14O1Q1Xf@Q1EO2S3eQ1XQ1tQ2xf@Q1EO2S3fQ3=O2S3gQ1EO2Q3GQ3HQ3KQ3MQ1Xf@Q3gQ3NQ14Q1HQ14O1Q3OQ14O1Q3gf@f0O6Q1EQ1EQ3QO:Q1XQ3fQ1EO2S3hQ3hQ3PQ14Q3hO2O9pB012Xf0Q2zQ14Q1XQ3EQ1EO2S3iQ14Q1HQ14f0Q3hO3pB012RQ1`Q14Q3iO2Q1XQ3FQ1EO2g02;JQ3EQ1:Q1<O1Q1EQ1\Q19Q3DQ1GQ1RfDO1O1S3jO2Q19Q3DQ1tQ1GfDO1Q1:Q1<O1O2O2S3kQ1^Q14Q14Q19Q14f0pB0125Q19Q1_Q3DQ3DQ1`Q14Q3DO2Q3jQ14f0pB0125Q3WQ1GfDO1O1S3lO1Q1bQ10Q14Q14Q14Q1GQ1GQ14f0pB0125Q14f0pB0125Q1cQ1RfDO1Q3lQ1bQ10Q10Q14Q14Q1RQ1GQ1GQ3WQ3YfDQ1GfDO1Q1`Q14Q1GfDO1O2O<O<O<f=O4S3mQ3kQ3ZfEO1Q16Q17Q1GfEO1O2S3nQ1ffAQ1EO2S3oQ2lQ1hQ16Q17Q1CfCQ1EO2S3pO2pB1000pB1000S3qQ1jQ1kQ1nQ1oQ1fQ2xfDQ1EO2S3rQ1EO2Q16Q17Q3rO2S3sQ1hQ16Q17Q1CQ2xfFQ1EO2S3tQ1EO2S3uO2pB1000pB1000Q1pQ2xfEQ1EO2S3vQ1EO2Q1sQ1HQ14Q3tQ1tQ1uQ1EQ3uO2Q1XQ3tQ1EO2S3wO2O3pB1000Q1xQ3tQ1EO2Q1zQ15Q16Q17Q1XQ2xfGQ1EO2S3xQ1EO2S3yO2S3zQ19Q3yQ1EO2O2pB1000Q1}Q3xQ1EO2Q20Q15Q19Q1EQ1XQ2xfHQ1EO2S3{Q1EO2S3|O2Q16Q3|Q17O2O2pB1000Q23Q3{Q1EO2Q1rQ1HQ14Q1CQ2xfIQ1EO2S3}Q1EO2S3~Q17O3pB1000Q27Q3}Q1EO2Q1rQ1HQ14Q1XQ2xfJQ1EO2S40Q1EO2S41Q40O3pB1000Q1CQ40Q1EO2Q14Q1XQ2xfKQ1EO2S42Q1EO2S43Q14Q1pfLQ1EO2Q1sQ1HQ14fMQ1tQ1uQ1EQ1CfMQ1EO2O2Q1XfMQ1EO2S44O2O3pB1000Q1xfMQ1EO2Q1zQ15Q16Q17Q1XfNQ1EO2S45O2Q19Q45Q1EO2O2pB1000Q1}fNQ1EO2Q20Q15Q19Q1EQ1XfOQ1EO2S46O2Q16Q46Q17O2O2pB1000Q23fOQ1EO2Q1rQ1HQ14Q1CfPQ1EO2S47Q17O3pB1000Q27fPQ1EO2Q1rQ1HQ14Q1XfQQ1EO2S48fQO3pB1000Q1CfQQ1EO2Q14Q1XfRQ1EO2S49Q14Q15Q16Q17fSO2Q19fSQ1AO2Q1sfRQ16Q17fUO2S4:Q19fVQ1AO2S4;fEf1O1Q2BQ3di2\6__sat6pB212\i2]3H11pB012]i2^3H10pB012^f1f0O2n2001000000121000000i2_2r2pB212_i2`2q0pB212`i2a2H9pB212ai2b2H8pB212bi2c2H7pB212cpB212LpB212>pB212@pB212ApB212?pB212BpB212DpB212EpB212FpB212KpB212ZpB212YpB212\pB212[pB212IO4O6O2pB212FQ1HQ14Q2kQ1XQ3?Q1EO2O3Q1[Q3EQ1EQ3mQ3kQ3ZfEO1Q3nQ3oQ3qQ1jQ1kQ1nQ1oQ2eQ3rQ1EO2S4<Q3sQ1hQ16Q17Q3wO2pB1000pB1000S4=Q1fQ3vQ1EO2S4>Q16Q17Q3vO2S4?Q1hQ16Q17Q1CQ3xQ1EO2O2pB1000pB1000S4@Q2efFQ1EO2S4AQ16Q17fFO2S4BQ1hQ16Q17Q3`O2pB1000pB1000S4CQ1pQ3xQ1EO2S4DQ1sQ1HQ14Q3{Q1tQ1uQ1EQ1CQ3{Q1EO2S4EO2Q3|O2O3pB1000S4FQ1xQ3{Q1EO2S4GQ1zQ15Q16Q17Q1XQ3}Q1EO2S4HO2Q19Q4HQ1EO2O2pB1000S4IQ1}Q3}Q1EO2S4JQ20Q15Q19Q1EQ41O2Q16Q41Q17O2O2pB1000S4KQ23Q40Q1EO2S4LQ1rQ1HQ14Q1CQ42Q1EO2Q17O3pB1000S4MQ27Q42Q1EO2S4NQ1rQ1HQ14Q1XQ2xfLQ1EO2S4OQ1EO2Q4OO3pB1000S4PQ1CQ4OQ1EO2S4QQ14Q1XQ2xfMQ1EO2S4RQ1EO2S4SQ14Q1pfNQ1EO2S4TQ1sQ1HQ14fOQ1tQ1uQ1EQ1CfOQ1EO2O2Q46O2O3pB1000S4UQ1xfOQ1EO2S4VQ1zQ15Q16Q17Q1XfPQ1EO2S4WO2Q19Q4WQ1EO2O2pB1000S4XQ1}fPQ1EO2S4YQ20Q15Q19Q1EQ48O2Q16Q48Q17O2O2pB1000S4ZQ23fQQ1EO2S4[Q1rQ1HQ14Q1CfRQ1EO2Q17O3pB1000S4\Q27fRQ1EO2S4]Q1rQ1HQ14Q1XfSQ1EO2fSO3pB1000S4^Q1CfSQ1EO2S4_Q14Q1XfTQ1EO2S4`Q14Q15Q4:Q19fUQ1AO2S4aQ16Q17Q2xfVQ1EO2O2fTQ16Q17fWO2S4bQ19fXQ1AO2S4cfBf1O1Q2nfHf2O1Q2oQ14Q2CQ2DO1Q2EQ2DO1Q2GQ2HQ14O1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2PQ14Q1=O2S4dQ2_Q2TO4Q2UO7S4eQ2WQ2LO1Q2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2QQ2Rg01PAS4fQ14Q2TQ2`O3S4gO4Q2UO7S4hO8Q2XQ2\pB2128pB2129pB212:pB012;Q14Q19Q1=f0O2S4iQ16Q17Q2xf1Q1EO2O2pB1000pB112;f0f\fVO2pB212<i2d6__sat8pB212dpB212KpB012]pB012^f1f0O2n2001000000121000000pB212_pB212`pB212apB212bpB212cpB212LpB212>pB212@pB212ApB212?pB212BpB212DpB212EpB212FpB212KpB212ZpB212YpB212\i2e6__sat7pB212epB212dpB212[pB212IQ3mQ3kQ3ZfEO1Q3nQ3oQ3qQ1jQ1kQ1nQ1oQ4<Q4=Q4>Q4@Q4AQ4CQ4DQ4FQ4GQ4IQ4JQ4KQ4LQ4MQ4NQ4PQ4QQ14Q4SQ14Q4TQ4UQ4VQ4XQ4YQ4ZQ4[Q4\Q4]Q4^Q4_Q14Q4`Q14Q15Q4:Q4aQ1zfTQ4bQ4cfBf1O1Q2nfHf2O1Q2oQ2apB212dpB212KpB012]pB012^f1f0O2n2001000000121000000pB212_pB212`pB212apB212bpB212cpB212LpB212>pB212@pB212ApB212?pB212BpB212DpB212EpB212FpB212KpB212ZpB212YpB212\pB212epB212dpB212[pB212IO4Q16Q17Q3RO2Q2zQ1LQ1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ1CQ3fQ1EO2S4jO1S4kO2S4lfCf5f4O4Q3hO4O2Q1LQ1HQ1Lf0Q1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ1CfAQ1EO2S4mO1O2fDfCfBO4Q1XfAQ1EO2S4nO4O2O3i2f1opB012fQ2zQ14Q1tQ4jQ1:Q1<O1O2S4oQ14Q1HQ1LQ1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ1CQ2xfAQ1EO2S4pQ1EO2S4qO1O2S4rfDf6f5O4Q1XQ4pQ1EO2S4sO4O2S4tQ1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1Vf0O1O2S4ufDfCfBO4Q4nO4O2O3pB012RQ2zQ14Q3hQ14Q1HQ1LQ4tQ1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ1tQ4qQ1:Q1<O1O2O1O2S4vfDfCfBO4f0O4O2O3pB012Rg02;kQ1HQ10g02<VS4wQ1UQ4lO2S4xQ1QQ1UQ1VQ4oO1S4yO2S4zO3S4{Q1HQ14Q1tQ1EQ1uQ1Eg02<mS4|Q17Q4jO2S4}O2S4~O2S50Q1uQ1EQ4|Q17Q4oO2S51O2S52O3Q1^Q10Q14Q1HQ10O1Q1GQ1HQ14O1Q10Q10g02=JQ1HQ14Q1Gf1O1Q1Gf0O1O3Q1HQ10f1f0O3g02=gf1f0O2O3pB0126pB0125Q4xQ50g02>JS53Q10Q10Q10Q14Q14Q14g02?0Q1GQ1GQ1GQ1tg02?PQ1UQ1EQ1`Q14Q1EO2S54Q4lQ4~Q53Q10Q10Q10Q14Q14Q14g02@3S55Q1GQ1GQ1GQ1ug02@SS56Q1UQ1EQ54Q4kQ4}Q1bQ14Q10Q14Q14Q1VQ14f0pB0125Q1GQ14Q4|Q17f0O2pB0125S57g02A6S58Q4jQ4jQ1`Q14Q4jO2O<OBOBQ4zQ52Q53Q10Q10Q10Q14Q14Q14Q55Q1GQ1GQ1GQ1uQ56Q1UQ1EQ54Q4yQ51Q1bQ14Q10Q14Q14Q1VQ14f0pB0125Q1GQ57Q58Q4oQ4oQ1`Q14Q4oO2O<OBO<Q1\Q19Q1Cf@Q1EO2S59Q1GQ1RfEO1O1S5:O2Q19Q59Q1tQ1GfEO1Q1:Q1<O1O2O2S5;Q1^Q14Q14Q19Q14f0pB0125Q19Q1_Q59Q59Q1`Q14Q59O2Q5:Q14f0pB0125Q3WQ1GfEO1O1S5<O1Q1bQ10Q14Q14Q14Q1GQ1GQ14f0pB0125Q14f0pB0125Q1cQ1RfEO1Q5<Q1bQ10Q10Q14Q14Q1RQ1GQ1GQ3WQ3YfEQ1GfEO1Q1`Q14Q1GfEO1O2O<O<O<f>O4S5=Q5;Q3ZfFO1Q16Q17Q1GfFO1O2S5>g02AcS5?Q17Q1tQ1CQ2xfBQ1EO2S5@Q1EO2S5AQ1:Q1<O1O2S5BO2g02BES5CQ15Q19Q17Q5BO2Q1HQ14Q4|Q17Q5BO2S5DQ5BO3O2Q15Q16Q5BQ17O2Q1HQ14Q5DQ17O3O2O2Q4|Q17Q1tQ1CQ2xfCQ1EO2Q1EO2Q1:Q1<O1O2O2Q14Q5?Q17Q1CQ3rQ1EO2S5EO2Q5CQ15Q19Q17Q5EO2Q1HQ14Q4|Q17Q5EO2S5FQ5EO3O2Q15Q16Q5EQ17O2Q1HQ14Q5FQ17O3O2O2Q4|Q17Q1CQ3vQ1EO2O2Q14Q1ffFQ1EO2Q4BQ1hQ16Q17Q3aO2pB1000pB1000Q1jQ1kQ1nQ1oQ2eQ3}Q1EO2Q16Q17Q3}O2Q1hQ16Q17Q43O2pB1000pB1000Q1fQ40Q1EO2Q16Q17Q40O2S5GQ1hQ16Q17Q4QO2pB1000pB1000Q2efKQ1EO2Q16Q17fKO2S5HQ1hQ16Q17Q44O2pB1000pB1000Q1pQ4OQ1EO2Q1sQ1HQ14Q4RQ1tQ1uQ1EQ1CQ4RQ1EO2S5IO2Q4SO2O3pB1000Q1xQ4RQ1EO2Q1zQ15Q16Q17Q1XQ2xfNQ1EO2S5JQ1EO2S5KO2Q19Q5KQ1EO2O2pB1000Q1}Q5JQ1EO2Q20Q15Q19Q1EQ1XQ2xfOQ1EO2S5LQ1EO2S5MO2Q16Q5MQ17O2O2pB1000Q23Q5LQ1EO2Q1rQ1HQ14Q1CQ2xfPQ1EO2S5NQ1EO2Q17O3pB1000Q27Q5NQ1EO2Q1rQ1HQ14Q1XQ2xfQQ1EO2S5OQ1EO2Q5OO3pB1000Q1CQ5OQ1EO2Q14Q1XQ2xfRQ1EO2Q1EO2Q14Q1pfSQ1EO2Q1sQ1HQ14fTQ1tQ1uQ1EQ1CfTQ1EO2S5PO2Q4`O2O3pB1000Q1xfTQ1EO2Q1zQ15Q16Q17Q1XfUQ1EO2S5QO2Q19Q5QQ1EO2O2pB1000Q1}fUQ1EO2Q20Q15Q19Q1EQ1XfVQ1EO2S5RO2Q16Q5RQ17O2O2pB1000Q23fVQ1EO2Q1rQ1HQ14Q1CfWQ1EO2Q17O3pB1000Q27fWQ1EO2Q1rQ1HQ14Q1XfXQ1EO2fXO3pB1000Q1CfXQ1EO2Q14Q1XfYQ1EO2Q14Q15Q16Q17fZO2Q19fZQ1AO2Q1HQ14Q1tQ1EQ1uQ1EfEO2O2Q1uQ1EfGO2O3fYQ16Q17f\O2Q19f]Q1AO2fBf1O1Q2nfHf2O1Q2op-0p-0p-0Q14Q14Q14Q14Q32Q2Dg02B_S5Sg01DhS5TQ14Q1SO2S5Ug01@^S5Vg01AJS5WQ14Q5UQ5WQ14Q5TQ14Q1UO2S5XQ5WQ14Q5TQ14Q1RQ1RQ1UO1S5YO1S5ZO2S5[g01JMS5\Q14g01DGQ14g01K6Q1<O1O2S5]Q5TQ14Q5YO2S5^O3O3S5_O3O3g01G8S5`O2O2Q32Q2DQ5SQ5UQ5VQ5WQ14Q5UQ5WQ14Q5TQ14Q1RQ5ZO1O2Q5WQ14Q5\Q14Q5]Q5[O3Q5^O3S5aO3O3Q5`O2O2Q32Q2DQ5SQ5UQ5VQ5WQ14Q5UQ5aO3Q5`O2O2Q32Q2DQ5SQ5UQ5VQ5WQ14Q5UQ5_O3Q5`O2O2Q2CQ2DO1O3O3O3O3Q2EQ2DO1Q2pQ14Q2FQ14f2O2f1Q2pQ14Q2FQ14f4O2S5bf3Q2^Q14O1O4O4Q2HQ14O1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2QQ2RQ4fQ14Q2SQ14Q1DQ1<O1O2S5cQ2`O3O4Q2UO7Q2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2QQ2RQ2`O4Q2UO7Q2WQ2LO1Q2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2QQ2RQ2SQ14Q1DQ1;Q1<O1O1O2S5dO4Q2UO7S5eO8O8Q2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2Mg02CKS5fQ2JQ14O1Q2KQ2LQ2LQ2Mg00enS5gQ2JQ14O1Q2KQ2LQ2LQ2MQ2rQ2JQ14O1Q2KQ2LQ2LQ2Mf6O6Q2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2TQ3cQ5dO4Q2UO7O7Q5gQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q5dQ2RQ2QO4Q2UO7Q2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2TQ3cQ2QO4Q2UO7O7O7Q2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ5fQ2JQ14O1Q2KQ2LQ2LQ2MQ5gQ2JQ14O1Q2KQ2LQ2LQ2MQ2rQ2JQ14O1Q2KQ2LQ2LQ2Mf7O6Q2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2qQ3cg0116S5hQ14Q5dQ2PQ14Q1:Q1<O1O2S5iO3S5jO4Q2UO7O7Q5gQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q5jQ2RQ2QO4Q2UO7Q2rQ2JQ14O1Q2KQ2LQ2LQ2Mf8O6O7O7Q2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ5eQ2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q4dQ2_Q5cO4Q2UO7S5kQ2WQ2LO1Q2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q5hQ14Q2`g01ICS5lQ14Q2`Q2TO3O3Q3cQ5lQ14Q2`Q2qO3O4Q2UO7O8O8O8O8O8Q2XQ2\pB2128pB2129pB212:pB012;i2g4__x2pB012gi2h4__x3pB012hi2i4__x4pB012ipB012Ji2j4__p2pB012ji2k4__p3pB012kp-0p-0p-0Q14Q14Q14Q14Q16Q17Q2xf2Q1EO2S5mO2S5nQ2npB1000Q5CQ15f5Q1HQ14f1f4O3O2Q15Q16f4Q17O2Q1HQ14f1Q17O3O2O2Q5CQ15f7Q1HQ14f3Q1tf5Q1:Q1<O1O2S5oO3O2Q15Q16Q5oQ17O2f8O2O2Q2AQ19Q1=f6O2Q1HQ14Q1tQ1EQ1uQ1Ef5O2O2Q1uQ1Ef6O2O3pB1000pB1000pB1000pB1000pB1000pB112;pB112gpB112hpB112ipB112JpB112jpB112kf0Q1HQ14fMQ17O3Q19Q17Q1tf?Q1:Q1<O1O2O2Q19Q17f?O2f?fafMfKfFfLfNfQf[O<pB212<i2l7__sat10pB212lpB212Yi2m3H14pB012mi2n3H13pB012nf1f0O2n2001000000121000000pB212_pB212`i2o3H12pB212opB212]pB212^pB212apB212bpB212@pB212ApB212cpB212LpB212>pB212DpB212EpB212YpB212\pB212epB212di2p6__sat9pB212ppB212li2q2z4pB212qpB212?i2r2z3pB212rpB212BpB212[pB212IO4Q4{g02CoQ10Q4wQ1UQ4rO2S5pQ10Q1HQ1LQ1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ5AO1O2S5qfEf7f6O4Q1XQ5@Q1EO2S5rO4O2S5sQ1NQ1KQ1OQ1JQ14Q1Pf0fEfDfCO4Q5rO4O2O3i2s1npB012sQ2zQ1JQ1PQ4rfDg02DKS5tQ12Q13Q1PQ1UfDfCfBO4S5uO3g02DhS5vQ12Q13Q5uO3O4Q1JQ1HQ1LQ5sQ1NQ1KQ1OQ1JQ14f0Q5rO4O2O3i2t1ppB012tQ2zQ1JQ1OQ12Q13f6f5O4S5wQ1JQ1HQ1LQ5sQ1NQ1KQ1OQ1JQ14Q1PQ5qfEQ5tQ12Q13f0O3Q5vQ12Q13f0O3O4Q5rO4O2O3pB012tQ1`Q1LQ1NQ1KQ1OQ1JQ14Q1PQ4rfDQ5tQ12Q13Q5wO3Q5vQ12Q13Q5wO3O4Q4sO4O2O2Q5uf4O6Q1PQ5pfDfCfBO4g02EEQ1UQ4rfDfCfBO5O6Q4vf0O6pB212EQ3ef1O6Q59f2O6Q1MfEfCf5f4Q3fO5fDfCf5f4Q3fQ5=Q5;Q3ZfFO1Q5>Q1ffBQ1EO2S5xQ16Q17fBO2S5yQ1hQ16Q17Q3[O2pB1000pB1000S5zQ1jQ1kQ1nQ1oQ2eQ3vQ1EO2S5{Q4?Q1hQ3zpB1000pB1000S5|Q1fQ3tQ1EO2S5}Q16Q17Q3tO2Q1hQ16Q17Q4EO2pB1000pB1000S5~Q2efGQ1EO2S60Q16Q17fGO2Q1hQ16Q17Q3bO2pB1000pB1000S61Q1pQ3{Q1EO2S62Q1sQ1HQ14Q3}Q1tQ1uQ1EQ3~O2Q4HO2O3pB1000S63Q1xQ3}Q1EO2S64Q1zQ15Q16Q17Q41O2Q19Q41Q1EO2O2pB1000S65Q1}Q40Q1EO2S66Q20Q15Q19Q1EQ43O2Q16Q43Q17O2O2pB1000S67Q23Q42Q1EO2S68Q1rQ1HQ14Q4QQ17O3pB1000S69Q27Q4OQ1EO2S6:Q1rQ1HQ14Q4SQ4RO3pB1000S6;Q5IQ14Q5KQ14Q1pfOQ1EO2S6<Q1sQ1HQ14fPQ1tQ1uQ1EQ47O2Q4WO2O3pB1000S6=Q1xfPQ1EO2S6>Q1zQ15Q16Q17Q48O2Q19Q48Q1EO2O2pB1000S6?Q1}fQQ1EO2S6@Q20Q15Q19Q1EQ49O2Q16Q49Q17O2O2pB1000S6AQ23fRQ1EO2S6BQ1rQ1HQ14Q4_Q17O3pB1000S6CQ27fSQ1EO2S6DQ1rQ1HQ14Q4`fTO3pB1000S6EQ5PQ14Q5QQ14Q15Q16Q17fVO2S6FQ4;Q15Q16Q17Q2xfWQ1EO2S6GO2Q19Q6GQ1AO2O2fUQ16Q17fXO2S6HQ19fYQ1AO2S6IfBf1O1Q2nfHf2O1Q2oQ14Q2CQ2DO1Q2EQ2DO1Q2GQ2HQ14O1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ4eQ2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2TQ2_g01HBQ14Q4dg01HeQ1?O1O3S6JO4Q2UO7S6KQ2WQ2LO1Q5gQ2JQ14O1Q2KQ2LQ2LQ2MQ4hQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q4gQ2_Q6JO4Q2UO7O7O8O8Q2XQ2\pB2128pB2129pB212:pB012;Q14Q4iQ19f1Q1AO2S6LQ15Q5nQ19Q5mQ1AO2O2pB1000pB1000pB112;f0f]fWf3O3pB212<pB212dpB212KpB012opB012]f1f0O2n2001000000121000000pB212_pB212`pB212^pB212apB212bpB212cpB212LpB212@pB212ApB212>pB212?pB212BpB212DpB212EpB212KpB212ZpB212YpB212\pB212epB212dpB212[pB212IQ5=Q5;Q3ZfFO1Q5>Q5xQ5zQ1jQ1kQ1nQ1oQ5{Q5|Q5}Q5~Q60Q61Q62Q63Q64Q65Q66Q67Q68Q69Q6:Q6;Q5IQ14Q5KQ14Q6<Q6=Q6>Q6?Q6@Q6AQ6BQ6CQ6DQ6EQ5PQ14Q5QQ14Q15Q6FQ4;Q19f9Q1Gf\O1O2fUQ6HQ6IfBf1O1Q2nfHf2O1Q2oQ14Q14Q14Q14Q32Q2DQ5VQ5WQ14Q5XQ5WQ14Q5\Q14Q5]Q5TQ14Q1TO2O3Q5UO3O3Q5`O2Q2CQ2DO1O3Q2EQ2DO1Q2pQ14Q2pQ14Q5bf2Q2^Q14O1O4f1Q2FQ14f3O2O4Q2HQ14O1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2SQ14Q1>O2S6MQ2_Q5hQ14Q2qQ5iO3O4Q2UO7Q2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q6MQ3cQ5hQ14Q2TQ5iO3O4Q2UO7Q2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ5kQ2WQ2LO1Q2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2TQ2_Q2qO4Q2UO7O8O8O8Q2XQ2\pB2128pB2129pB212:pB012;pB012gpB012hpB012iQ14Q14Q14Q14Q19f3Q1tf1Q1:Q1<O1O2S6NO2Q1HQ14f4Q6NO3Q2uQ19f3f4O2pB1000pB1000pB1000pB112;pB112gpB112hpB112if0f8f]Q1GfbO1f?fLfOfWO7pB212<pB212dpB212KpB012opB012]f1f0O2n2001000000121000000pB212_pB212`pB212^pB212apB212bpB212cpB212LpB212@pB212ApB212>pB212?pB212BpB212DpB212EpB212KpB212ZpB212YpB212\pB212epB212dpB212[pB212IO6O6pB212Fi2u2HmpB212ui2v2HdpB212vg02FhQ2{O1g02HBQ2{Q1\Q19Q2jQ1GQ1RfBO1O1S6OO2Q19Q2jQ1tQ1GfBO1Q1:Q1<O1O2O2S6PQ1^Q14Q14Q19Q14f0pB0125Q19Q1_Q2jQ2jQ1`Q14Q2jO2Q6OQ14f0pB0125Q3WQ1GfBO1O1S6QO1Q1bQ10Q14Q14Q14Q1GQ1GQ14f0pB0125Q14f0pB0125Q1cQ1RfBO1Q6QQ1bQ10Q10Q14Q14Q1RQ1GQ1GQ3WQ3YfBQ1GfBO1Q1`Q14Q1GfBO1O2O<O<O<f;O4Q6PQ3ZfCO1Q16Q17Q1GfCO1O2Q1ff?Q1EO2Q2?Q1hQ16Q17Q4mO2pB1000pB1000Q1jQ1kQ1nQ1oQ1pfBQ1EO2Q1sQ1HQ14fCQ1tQ1uQ1EQ3pO2Q1XfCQ1EO2O2O3pB1000Q1xfCQ1EO2Q1zQ15Q16Q17Q3\O2Q19Q3\Q1EO2O2pB1000Q1}fDQ1EO2Q20Q15Q19Q1EQ3]O2Q16Q3]Q17O2O2pB1000Q23fEQ1EO2Q1rQ1HQ14Q1CfFQ1EO2Q17O3pB1000Q27fFQ1EO2Q1rQ1HQ14Q1XfGQ1EO2fGO3pB1000Q3_Q14Q3`Q14Q15Q16Q17fIO2Q19fIQ1AO2Q15Q5GQ19Q40Q1:Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1?O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S6RO2O2fHQ5HQ19fLQ1AO2f=f1O1Q2BQ14Q2CQ2DO1Q2EQ2DO1Q2GQ2HQ14O1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ4eQ2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ6KQ2WQ2LO1Q5gQ2JQ14O1Q2KQ2LQ2LQ2MQ4hQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q4gQ2_Q2PQ14Q6RO2O4Q2UO7O7O8O8Q2XQ2\pB2128pB2129pB212:pB012;Q14Q4iQ6LQ15Q5nQ19Q5mQ6RO2O2pB1000pB1000pB112;f0fOfIf2O3pB212<pB212YpB012LpB012>f1f0O2n2001000010121000000pB212@pB212ApB212?pB212BpB212DpB212EpB212FpB212KpB212ZpB212YpB212[pB212IO2O6pB012QpB012PpB012Of1f0O2i2w1in200112t01012112w12wf0O1pB212QpB212tpB012Cf0O1Q16f5Q1=O2Q2zQ14Q17Q14Q1HQ1LQ1NQ1KQ1OQ1JQ14Q1OQ12Q13f9f8O4f7O4O2S6SQ1NQ1KQ1OQ1JQ14Q1PQ4uf:f9f8O4Q1vO4O2O3pB012RQ2zQ14f6Q14Q1HQ1LQ6SQ1NQ1KQ1OQ1JQ14Q1PQ1QQ1UQ1VQ17O1O2S6Tf:f9f8O4f0O4O2O3pB012RQ1`Q1LQ1NQ1KQ1OQ1JQ14Q1PQ6Tf9f8f7O4f6O4O2O2Q2yg02I_f6Q1EQ1\Q19Q2dQ1GQ1Rf;O1O1S6UO2Q19Q2dQ1tQ1Gf;O1Q1:Q1<O1O2O2S6VQ1^Q14Q14Q19Q14f0pB0125Q19Q1_Q2dQ2dQ1`Q14Q2dO2Q6UQ14f0pB0125Q3WQ1Gf;O1O1S6WO1Q1bQ10Q14Q14Q14Q1GQ1GQ14f0pB0125Q14f0pB0125Q1cQ1Rf;O1Q6WQ1bQ10Q10Q14Q14Q1RQ1GQ1GQ3WQ3Yf;Q1Gf;O1Q1`Q14Q1Gf;O1O2O<O<O<f4O4Q6VQ3Zf<O1Q16Q17Q1Gf<O1O2Q1ff8Q1EO2Q16Q17f8O2Q1hQ16Q17Q25O2pB1000pB1000Q1jQ1kQ1nQ1oQ1pf;Q1EO2Q1sQ1HQ14f<Q1tQ1uQ1EQ2hO2Q2<O2O3pB1000Q1xf<Q1EO2Q1zQ15Q16Q17Q2iO2Q19Q2iQ1EO2O2pB1000Q1}f=Q1EO2Q20Q15Q19Q1EQ2kO2Q16Q2kQ17O2O2pB1000Q23f>Q1EO2Q1rQ1HQ14Q3DQ17O3pB1000Q27f?Q1EO2Q1rQ1HQ14Q3ef@O3pB1000Q59Q14Q4nQ14Q15Q5yQ2mQ15Q16Q17fCO2Q19fCQ1EO2O2fAQ16Q17fDO2Q19fEQ1AO2f=f1O1Q2BQ14Q2CQ2DO1Q2EQ2DO1Q2GQ2HQ14O1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2TQ2RQ4dO4Q2UO7Q2WQ2LO1Q2IQ2JQ14O1Q2KQ2LQ2LQ2MQ2VQ2WQ2LO1Q5gQ2JQ14O1Q2KQ2LQ2LQ2MQ2VQ2NQ2JQ14O1Q2KQ2LQ2LQ2MQ2OQ14Q2TQ2_Q2`O4Q2UO7O7O8O8Q2XQ2\pB2128pB2129pB212:pB012;Q14Q16f0Q1=O2Q2]Q15Q16Q17f2O2Q19f2Q1EO2O2pB1000pB1000pB112;f0fHfBf3O3pB212<pB212YpB012LpB012>f1f0O2n2001000000121000000pB212@pB212ApB212?pB212BpB212DpB212EpB212FpB212KpB212ZpB212YpB212[pB212IS6XO3O6Q2dg02JBf6Q1EQ6XO3O6pB012Cf0O1n200212V00001021100011000i2x2b0pB212xpB212VQ1HQ1LQ1MQ1Rf7O1f5f4f3f2O5Q1YO3epB012MpB012NpB0120pB0121pB0122pB0123i2y2IHpB012ypB0124f0O4pB0124o").
Qed.

Lemma fk_copy3w_none : forall k c s r len, 3 * Z.of_nat k <= len < 2 ^ 32 ->
  RIF.if_copy3w k c s r len = None.
Proof.
  induction k as [|k IH]; intros c s r len Hl; [reflexivity|].
  cbn [RIF.if_copy3w]. replace (2 <? len) with true by (symmetry; apply Z.ltb_lt; lia).
  destruct (RIF.if_copyn 3 c s r) as [s1 r1]. rewrite RBa.u32_id by lia. apply IH. lia.
Qed.

Lemma fk_copytail : forall c s r l, 0 <= l <= 2 ->
  RIF.if_copytail c s r l = fst (RIF.if_copyn (Z.to_nat l) c s r).
Proof.
  intros c s r l Hl. unfold RIF.if_copytail.
  assert (l = 0 \/ l = 1 \/ l = 2) as [ -> | [ -> | -> ] ] by lia; reflexivity.
Qed.

Lemma fk_copydirect_ok : forall c s r len, 3 <= len <= 258 ->
  RIF.if_copydirect c s r len = Some (fst (RIF.if_copyn (Z.to_nat len) c s r)).
Proof.
  intros c s r len Hl. unfold RIF.if_copydirect.
  destruct (RIF.if_copyn 3 c s r) as [s1 r1] eqn:E.
  rewrite RBa.u32_id by lia. unfold RIF.copy_fuel.
  pose proof (Z.div_mod (len - 3) 3 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (len - 3) 3 ltac:(lia)) as Hm.
  pose proof (Z.div_pos (len - 3) 3 ltac:(lia) ltac:(lia)) as Hq.
  rewrite fk_copy3w_ok by lia.
  destruct (RIF.if_copyn (3 * Z.to_nat ((len - 3) / 3)) c s1 r1) as [s2 r2] eqn:E2.
  rewrite fk_copytail by lia. f_equal.
  replace (Z.to_nat len) with (3 + (3 * Z.to_nat ((len - 3) / 3) + Z.to_nat ((len - 3) mod 3)))%nat by lia.
  rewrite fk_copyn_add, E. cbn [fst snd]. rewrite fk_copyn_add, E2. reflexivity.
Qed.

Lemma fk_copydirect_none : forall c s r len, 0 <= len < 3 -> RIF.if_copydirect c s r len = None.
Proof.
  intros c s r len Hl. unfold RIF.if_copydirect.
  destruct (RIF.if_copyn 3 c s r) as [s1 r1].
  assert (Hu : RBa.u32 (len - 3) = len - 3 + 4294967296).
  { unfold RBa.u32. symmetry. apply (Z.mod_unique _ _ (-1)); lia. }
  rewrite Hu. unfold RIF.copy_fuel. rewrite fk_copy3w_none by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  One level of each decode, with the intermediate states as arguments   *)
(* ------------------------------------------------------------------------- *)

(** Unfolding a decode level by [cbn] substitutes every [let]-bound state into
    every use (a 200 KB term for one [dodist] level).  These definitions cut the
    body at its states instead; each [*_S] lemma is [reflexivity]. *)

(** RT, [if_dodist]. *)
Definition rd_win (c : RIF.IfCtx) (len : Z) (s3 : RIF.IfSt) (dist od : Z) : RIF.IfBody :=
  let ow := RBa.u32 (dist - od) in
  if Z.ltb (RIF.f_whave c) ow && negb (Z.eqb (RIF.f_sane c) 0) then RIF.BodyBad s3 RIF.MSG_DIST_FAR
  else let '(s4, r4, len4) := RIF.if_winphase c s3 dist ow len in
       match RIF.if_copy3w RIF.copy_fuel c s4 r4 len4 with
       | None => RIF.BodyFuel
       | Some (s5, r5, l5) => RIF.BodyOk (RIF.if_copytail c s5 r5 l5)
       end.

Definition rd_tail (c : RIF.IfCtx) (len : Z) (s3 : RIF.IfSt) (dist : Z) : RIF.IfBody :=
  let od := RBa.u32 (RIF.f_out s3 - RIF.f_beg c) in
  if Z.ltb od dist then rd_win c len s3 dist od
  else match RIF.if_copydirect c s3 (RIF.SrcOut (RIF.f_out s3 - dist)) len with
       | None => RIF.BodyFuel
       | Some s5 => RIF.BodyOk s5
       end.

Definition rd_load2 (c : RIF.IfCtx) (e : Z) (s1 : RIF.IfSt) : RIF.IfSt :=
  if Z.ltb (RIF.f_bits s1) e
  then let sa := RIF.if_load1 c s1 in if Z.ltb (RIF.f_bits sa) e then RIF.if_load1 c sa else sa
  else s1.

Definition rd_base (c : RIF.IfCtx) (len : Z) (s1 : RIF.IfSt) (h : RBa.Code) : RIF.IfBody :=
  let e := Z.land (RBa.c_op h) 15 in
  rd_tail c len (RIF.if_drop e (rd_load2 c e s1)) (RBa.c_val h + RIF.if_low e (rd_load2 c e s1)).

Definition rd_lvl (k : nat) (c : RIF.IfCtx) (len : Z) (s1 : RIF.IfSt) (h : RBa.Code) : RIF.IfBody :=
  if negb (Z.eqb (Z.land (RBa.c_op h) 16) 0) then rd_base c len s1 h
  else if Z.eqb (Z.land (RBa.c_op h) 64) 0
  then RIF.if_dodist k c len s1 (RIF.f_dcode c (RBa.c_val h + RIF.if_low (RBa.c_op h) s1))
  else RIF.BodyBad s1 RIF.MSG_DIST_CODE.

Lemma fk_rd_S : forall k c len s h,
  RIF.if_dodist (S k) c len s h = rd_lvl k c len (RIF.if_drop (RBa.c_bits h) s) h.
Proof. reflexivity. Qed.

(** RT, [if_dolen]. *)
Definition rl_ext (c : RIF.IfCtx) (h : RBa.Code) (s1 : RIF.IfSt) : Z * RIF.IfSt :=
  let e := Z.land (RBa.c_op h) 15 in
  if Z.eqb e 0 then (RBa.c_val h, s1)
  else let sa := if Z.ltb (RIF.f_bits s1) e then RIF.if_load1 c s1 else s1 in
       (RBa.c_val h + RIF.if_low e sa, RIF.if_drop e sa).

Definition rl_dist (c : RIF.IfCtx) (len : Z) (s2 : RIF.IfSt) : RIF.IfBody :=
  let s3 := RIF.if_refill15 c s2 in
  RIF.if_dodist RIF.tbl_fuel c len s3 (RIF.f_dcode c (Z.land (RIF.f_hold s3) (RIF.f_dmask c))).

Definition rl_lvl (k : nat) (c : RIF.IfCtx) (s1 : RIF.IfSt) (h : RBa.Code) : RIF.IfBody :=
  if Z.eqb (RBa.c_op h) 0 then RIF.BodyOk (RIF.if_put (RBa.u8 (RBa.c_val h)) s1)
  else if negb (Z.eqb (Z.land (RBa.c_op h) 16) 0) then
    let '(len, s2) := rl_ext c h s1 in rl_dist c len s2
  else if Z.eqb (Z.land (RBa.c_op h) 64) 0
  then RIF.if_dolen k c s1 (RIF.f_lcode c (RBa.c_val h + RIF.if_low (RBa.c_op h) s1))
  else if negb (Z.eqb (Z.land (RBa.c_op h) 32) 0) then RIF.BodyEob s1
  else RIF.BodyBad s1 RIF.MSG_LIT_LEN_CODE.

Lemma fk_rl_S : forall k c s h,
  RIF.if_dolen (S k) c s h = rl_lvl k c (RIF.if_drop (RBa.c_bits h) s) h.
Proof. intros. cbn [RIF.if_dolen]. unfold rl_lvl, rl_ext, rl_dist. cbv beta zeta. reflexivity. Qed.

Lemma fk_body_eq : forall c s, RIF.if_body c s
  = RIF.if_dolen RIF.tbl_fuel c (RIF.if_refill15 c s)
      (RIF.f_lcode c (Z.land (RIF.f_hold (RIF.if_refill15 c s)) (RIF.f_lmask c))).
Proof. intros. unfold RIF.if_body. cbv beta zeta. reflexivity. Qed.

(** S5, [dodist].  [sd_win] is the window branch, verbatim. *)
Definition sd_win (x : IF.ffx) (f : IF.ffs) (op : Z) : IF.fstep :=
  let op := wrap32 (IF.f_dist f - op) in
  if (IF.x_whave x <? op) && negb (IF.x_sane x =? 0) then
    IF.FBreak (IF.fset_op f op) IS.BAD (Some IF.MSG_ff_invalid_distance_too_far_back)
  else
  let f := IF.fset_op f op in
  let f :=
    if IF.x_wnext x =? 0 then
      let f := IF.fset_from f (IF.FWin (IF.x_wsize x - IF.f_op f)) in
      if IF.f_op f <? IF.f_len f then
        let f := IF.fset_len f (wrap32 (IF.f_len f - IF.f_op f)) in
        let f := IF.copy_op x f in
        IF.fset_from f (IF.FOut (IF.f_out f - IF.f_dist f))
      else f
    else if IF.x_wnext x <? IF.f_op f then
      let f := IF.fset_from f (IF.FWin (IF.x_wsize x + IF.x_wnext x - IF.f_op f)) in
      let f := IF.fset_op f (wrap32 (IF.f_op f - IF.x_wnext x)) in
      if IF.f_op f <? IF.f_len f then
        let f := IF.fset_len f (wrap32 (IF.f_len f - IF.f_op f)) in
        let f := IF.copy_op x f in
        let f := IF.fset_from f (IF.FWin 0) in
        if IF.x_wnext x <? IF.f_len f then
          let f := IF.fset_op f (IF.x_wnext x) in
          let f := IF.fset_len f (wrap32 (IF.f_len f - IF.f_op f)) in
          let f := IF.copy_op x f in
          IF.fset_from f (IF.FOut (IF.f_out f - IF.f_dist f))
        else f
      else f
    else
      let f := IF.fset_from f (IF.FWin (IF.x_wnext x - IF.f_op f)) in
      if IF.f_op f <? IF.f_len f then
        let f := IF.fset_len f (wrap32 (IF.f_len f - IF.f_op f)) in
        let f := IF.copy_op x f in
        IF.fset_from f (IF.FOut (IF.f_out f - IF.f_dist f))
      else f in
  let f := IF.copy_while3 x f in
  IF.FCont (IF.copy_tail x f).

Definition sd_tail (x : IF.ffx) (f : IF.ffs) : IF.fstep :=
  let op := wrap32 (IF.f_out f - IF.x_beg x) in
  if op <? IF.f_dist f then sd_win x f op
  else let f := IF.fset_from f (IF.FOut (IF.f_out f - IF.f_dist f)) in
       let f := IF.copy_do3 x f in
       IF.FCont (IF.copy_tail x f).

Definition sd_load2 (x : IF.ffx) (op : Z) (f : IF.ffs) : IF.ffs :=
  if IF.f_bits f <? op then let f := IF.fpull x f in if IF.f_bits f <? op then IF.fpull x f else f
  else f.

Definition sd_base (x : IF.ffx) (here : Z) (f : IF.ffs) : IF.fstep :=
  let f := IF.fset_dist f (IS.code_val here) in
  let op := Z.land (IS.code_op here) 15 in
  let f := sd_load2 x op f in
  let f := IF.fset_dist f (wrap32 (IF.f_dist f + Z.land (wrap32 (IF.f_hold f)) (IF.zmask op))) in
  let f := IF.fdrop f op in
  sd_tail x f.

Definition sd_lvl (k : nat) (x : IF.ffx) (s : IS.inflate_state) (here : Z) (f : IF.ffs) : IF.fstep :=
  if negb (Z.land (IS.code_op here) 16 =? 0) then sd_base x here f
  else if Z.land (IS.code_op here) 64 =? 0 then
    IF.dodist k x s (IS.code_at s (IS.is_distcode s)
                       (IS.code_val here + Z.land (IF.f_hold f) (IF.zmask (IS.code_op here)))) f
  else IF.FBreak f IS.BAD (Some IF.MSG_ff_invalid_distance_code).

Lemma fk_sd_S : forall k x s here f,
  IF.dodist (S k) x s here f = sd_lvl k x s here (IF.fdrop f (IS.code_bits here)).
Proof. ltac2:(KReplay.run1 (kr_t_IFastKit ()) [] "p%1p%2p'2g01R8g0000g02Jeg004US10g0053S11g00lHg02LES12g00lbS13Q12g02MfS14g01m^S15g02NDS16g02NbS17f1O1g00>FS18g00DBS19Q19Q19Q19g00?IS1:O1O1O1O1S1;O1S1<O2g00VDS1=O2O1Q13Q12g01deS1>g019?S1?g01<QS1@g00I<S1Ag02P>S1Bg02Q]S1CQ13Q11Q1>g00O<S1DQ1CQ1Bf0g02S@f1O1O2S1Eg02T^S1Ff1O1O2S1GO1Q16Q17f1O1Q18g00>dS1HQ1HQ1HQ1:O1O1O1O1S1IO2S1JO2Q13Q11Q1>Q1Dg00@IS1Kf3Q1GO2S1LO1Q1JO2Q1Kf3Q1LO2Q1Ln0100000020000Q1Gn0100000020100S1MQ1?g00CeS1Ng02V;S1OQ1MO1Q16Q1?g00L;S1PQ1MO1O1g02W[S1QQ1JO1O2O2O1O2Q1JO2S1RO1S1Sg02Y:S1Tf3O1O2O1S1UQ1OQ1RO1S1VO2Q13Q12g02ZYS1WQ1>g02[7S1Xf3O1Q1?Q1@Q1VQ1UO2O1S1YO2Q14Q15g02\Xf3O1Q1=O2O1S1ZO2g02^8S1[g02_YS1\Q1RQ1YO2S1]g02a:S1^g01X=S1_Q10g02bRO2S1`O3g02dPS1ag02f1S1bf3g02gTS1cf3Q13Q11Q15g02i9S1df3O1Q1=O2S1eQ13Q11Q1>g02jZS1fg02l8S1gQ1]g02m[S1hQ1@g02o>S1if3O1Q1fQ1]O1S1jO2O1O2S1kO1S1lg030_S1mQ1kO1S1nO2Q1gg032>S1of3g033_S1pQ1kQ1?Q1@Q1nQ1lO2O1O2O2S1qg035AS1rQ1@Q1AQ1qO1Q1OQ1qO1O2O1O2Q1kn0100000020101Q13Q11Q1>Q1df3O1Q1jO2Q13Q11Q1>Q1fQ1\Q1gQ1]Q1hQ1@Q1NQ1if3O1Q1df3O1O2S1sQ1jO2O1O2S1tQ1?Q1@Q1fQ1tO1Q1df3O1O2O1O2S1uO1S1vQ1mQ1uO1S1wO2Q13Q11Q1>Q1df3O1Q1mQ1gQ1of3Q1pQ1uQ1?Q1@Q1wQ1vO2O1O2O2Q1hQ1=O1O2S1xO1O2Q1gQ1of3Q1pQ1\Q1xQ1df3O1O2S1yQ1?Q1@Q1mQ1yO1Q1fQ1yO1O2O1O2O2S1zQ1rQ1@Q1AQ1zO1Q1OQ1zO1O2O1O2Q1xn0100000020101Q1un0100000020101Q13Q11Q1>Q1fQ1gQ1]Q1hQ1@Q1df3O1Q1jO2O1O2S1{O1S1|Q1mQ1{O1S1}O2Q1gQ1of3Q1pQ1{Q1?Q1@Q1}Q1|O2O1O2O2S1~Q1rQ1@Q1AQ1~O1Q1OQ1~O1O2O1O2Q1{n0100000020101n0100000020101n0100000020101O2O2O1n0100000020101Q1aQ1bf3g036dS20f3Q1gQ1RQ1rQ1@Q1SQ1VO2O1O2O2O2O1n0100000020101Q13Q12Q15Q16Q17f1O1Q18Q19Q19Q1;O1O1O1S21O2Q1=O2g038FS22f4f3f2g039ff2g03;Bf2O1Q1NQ1Ff1O1Q16Q1PQ1EO1Q1QQ17f1O1O1O2O2O3Q1EO5Q1[Q1EQ1^Q1_Q10g03<bO2S23O3n0100000020000n0100000020101S24O2g00CKS25Q12Q13Q12Q14Q15Q16g03>XS26f1O1Q1<O2Q1=O2O1Q13Q12Q1>Q1?Q1@Q1AQ1BQ1CQ13Q11Q1>Q1DQ1CQ1Bf0g03@0f1O1O2S27g03AJS28f1O1O2S29O1Q16Q26f1O1Q1IO2S2:O2Q13Q11Q1>Q1DQ1Kf3Q29O2S2;O1Q2:O2Q1Kf3Q2;O2Q2;n0100000020000Q29n0100000020100S2<Q1?Q1NQ1OQ2<O1Q16Q1?Q1PQ2<O1O1Q1QQ2:O1O2O2O1O2Q2:O2S2=O1S2>Q1Tf3O1O2O1S2?Q1OQ2=O1S2@O2Q13Q12Q1WQ1>Q1Xf3O1Q1?Q1@Q2@Q2?O2O1S2AO2Q1ZO2Q1[Q1\Q2=Q2AO2S2Bg03BcS2CQ1`O3Q1aQ1bf3Q1cf3Q13Q11Q1eQ13Q11Q1>Q1fQ1gQ2BQ1hQ1@Q1if3O1Q1fQ2BO1S2DO2O1O2S2EO1S2FQ1mQ2EO1S2GO2Q1gQ1of3Q1pQ2EQ1?Q1@Q2GQ2FO2O1O2O2S2HQ1rQ1@Q1AQ2HO1Q1OQ2HO1O2O1O2Q2En0100000020101Q13Q11Q1>Q1df3O1Q2DO2Q13Q11Q1>Q1fQ1\Q1gQ2BQ1hQ1@Q1sQ2DO2O1O2S2IQ1?Q1@Q1fQ2IO1Q1df3O1O2O1O2S2JO1S2KQ1mQ2JO1S2LO2Q13Q11Q1>Q1df3O1Q1mQ1gQ1of3Q1pQ2JQ1?Q1@Q2LQ2KO2O1O2O2Q1hQ1=O1O2S2MO1O2Q1gQ1of3Q1pQ1\Q2MQ1df3O1O2S2NQ1?Q1@Q1mQ2NO1Q1fQ2NO1O2O1O2O2S2OQ1rQ1@Q1AQ2OO1Q1OQ2OO1O2O1O2Q2Mn0100000020101Q2Jn0100000020101Q13Q11Q1>Q1fQ1gQ2BQ1hQ1@Q1df3O1Q2DO2O1O2S2PO1S2QQ1mQ2PO1S2RO2Q1gQ1of3Q1pQ2PQ1?Q1@Q2RQ2QO2O1O2O2S2SQ1rQ1@Q1AQ2SO1Q1OQ2SO1O2O1O2Q2Pn0100000020101n0100000020101n0100000020101O2O2O1n0100000020101Q1aQ1bf3Q20f3Q1gQ2=Q1rQ1@Q2>Q2@O2O1O2O2O2O1n0100000020101Q13Q12Q15Q16Q26f1O1Q21O2Q1=O2Q22f4f3f2g03D7f2g03EOf2O1Q1NQ28f1O1Q16Q1PQ27O1Q1QQ26f1O1O1O2O2O3Q27O5Q1[Q27Q2CQ23O3n0100000020000n0100000020101S2TQ24O3eQ25Q12Q2Tg03Fkf4f3f2f1Q1EO5S2UO3eQ25Q12Q22g01EQf4O1f3f2f1f0O5Q2UO3ei201fpB0120i214herepB0121i221spB0122i231xpB0123i241kpB0124o").
Qed.

(** S5, [dolen]. *)
Definition sl_lit (here : Z) (f : IF.ffs) : IF.fstep :=
  let f := IF.fset_ob f (arr_set (IF.f_ob f) (IF.f_out f) (wrap8 (IS.code_val here))) in
  IF.FCont (IF.fset_out f (IF.f_out f + 1)).

Definition sl_ext (x : IF.ffx) (here : Z) (f : IF.ffs) : IF.ffs :=
  let f := IF.fset_len f (IS.code_val here) in
  let op := Z.land (IS.code_op here) 15 in
  if negb (op =? 0) then
    let f := if IF.f_bits f <? op then IF.fpull x f else f in
    let f := IF.fset_len f (wrap32 (IF.f_len f + Z.land (wrap32 (IF.f_hold f)) (IF.zmask op))) in
    IF.fdrop f op
  else f.

Definition sl_dist (x : IF.ffx) (s : IS.inflate_state) (f : IF.ffs) : IF.fstep :=
  let f := IF.fpull2_if x f in
  let here := IS.code_at s (IS.is_distcode s) (Z.land (IF.f_hold f) (IF.x_dmask x)) in
  IF.dodist 4 x s here f.

Definition sl_lvl (k : nat) (x : IF.ffx) (s : IS.inflate_state) (here : Z) (f : IF.ffs) : IF.fstep :=
  if IS.code_op here =? 0 then sl_lit here f
  else if negb (Z.land (IS.code_op here) 16 =? 0) then sl_dist x s (sl_ext x here f)
  else if Z.land (IS.code_op here) 64 =? 0 then
    IF.dolen k x s (IS.code_at s (IS.is_lencode s)
                      (IS.code_val here + Z.land (IF.f_hold f) (IF.zmask (IS.code_op here)))) f
  else if negb (Z.land (IS.code_op here) 32 =? 0) then IF.FBreak f IS.TYPE None
  else IF.FBreak f IS.BAD (Some IF.MSG_ff_invalid_literal_length_code).

Lemma fk_sl_S : forall k x s here f,
  IF.dolen (S k) x s here f = sl_lvl k x s here (IF.fdrop f (IS.code_bits here)).
Proof. intros. cbn [IF.dolen]. unfold sl_lvl, sl_lit, sl_ext, sl_dist. cbv beta zeta. reflexivity. Qed.

Lemma fk_trip_eq : forall x s f, IF.fast_trip x s f
  = IF.dolen 4 x s (IS.code_at s (IS.is_lencode s) (Z.land (IF.f_hold (IF.fpull2_if x f)) (IF.x_lmask x)))
      (IF.fpull2_if x f).
Proof. intros. unfold IF.fast_trip. cbv beta zeta. reflexivity. Qed.

(** [if_dodist] never ends a block. *)
Lemma fk_dodist_not_eob : forall k c len s h s', RIF.if_dodist k c len s h <> RIF.BodyEob s'.
Proof.
  induction k as [|k IH]; intros c len s h s'; [discriminate|].
  rewrite fk_rd_S. unfold rd_lvl.
  destruct (negb (Z.land (RBa.c_op h) 16 =? 0)).
  - unfold rd_base, rd_tail. cbv zeta.
    destruct (_ <? _).
    + unfold rd_win. cbv zeta. destruct (_ && _); [discriminate|].
      destruct (RIF.if_winphase _ _ _ _ _) as [[s4 r4] len4].
      destruct (RIF.if_copy3w _ _ _ _ _) as [[[s5 r5] l5]|]; discriminate.
    + destruct (RIF.if_copydirect _ _ _ _); discriminate.
  - destruct (Z.land (RBa.c_op h) 64 =? 0); [apply IH|discriminate].
Qed.

(** [op & 240 = 0] clears bits 16, 32 and 64. *)
Lemma fk_l240 : forall op, Z.land op 240 = 0 ->
  Z.land op 16 = 0 /\ Z.land op 32 = 0 /\ Z.land op 64 = 0.
Proof.
  intros op H.
  assert (G : forall m, Z.land 240 m = m -> Z.land op m = 0).
  { intros m Hm. rewrite <- Hm, Z.land_assoc, H. apply Z.land_0_l. }
  split; [apply G; reflexivity|]. split; apply G; reflexivity.
Qed.
