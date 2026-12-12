(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 266 lines of code are new or changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_c_Z_tr_kit () := KReplay.lz_vm "##qzC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z6ZIface4parrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`<3add!u6i7arr_len!staU7Z_dview<list_ext_nthI45stdpp9bitvector;definitions2bv00!uv>N02!sD=8positive!sKI3!uUj3av8!w>i8arr_blitC!u5+4Init9Datatypes3app!sC,5Lists7ListDef6firstn!y6<6to_nat!se;3mapC!wc@7Z_to_bv!uci9arr_slice!t`;5skipn!v&25Logic8eq_ind_!|t-!vH3nat00!sc23Nat!|5$!s\;6lengthI!tB72eq!sw9min!s=7subC4!wR&9micromega;ZifyClasses;rew_iff_rev!~5=max!sC>i!x_=!tPF5mkrel!yI=of!yI1!v,-7iff_sym!sc34Znat5Nat2Z7inj_iff!tSE!{=$!sK48ZifyInst@!tV%_!{$%_eqK!wg;1!t:B6!t:$2!u'+5!u&$8PeanoNa!y7,!uKB!sI/!si7!w]6!si3!sI/!si7sub!si>;inj_sub_!y4?8max_spec!{69or00!s@83and!#:A?t!tA>in!tA$K!|q;4list02I!wn5:ZM!wy,!s}$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#=F?3!t6K2K!#4y?!sEB1!vBN1!wbB1I!sFA!wV76VarMap1t!ug8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|36!sJF5!sJF4K!ulL1!{5>5PExpr!#AtH1!tAD3Op205K!vdA!smJ!sMJ3!t<<6option!z>8!uu2!v@F4!sIE3!yt<8B!wR&!sH6!}i-CZ!sT$Checker_sou!zQ?bool!#G`-!sF81!t@A=!t@0!sR6!}A&4fin!#K0aU6Z_dkitA!#D3'_!#BX$'!#Hci:av8!sy&!u?+!#E4$4List:!sA%_map!sE7<!sE&!#EW%!sG5=!sG&!#HA%!t0>!#I#/!#<R$Peano2l!#B586!#FX$!#@UA7!#Dh%!#>`=6inj_!#=@4!sH-9is_nonneg!tX,7!t/&9MorphismsMtrans_co_!th$v_impl_m!sE&I!}#C0!t&5?Relation!s6&=eq_Tran!#3`$!vk79nth_error!tx?NReflexive_partial_app!ty+!sa?:respectful!sM?@r!t0,rope!t]@I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vhE<eq_R!sU=!t4,?eq!u8&!t`;!t%38symmetry!tTIS!sT%ic!#78C1!#WZmge!#SA<4andb!#MB<le!sC?tb!ttnin!#NU+!t9&:!s,%_dec;Z_lt_le_d!#I-36Specif7sum!#8>$!#3H;sym!#8ZA2!sb83iff!yN?5flip!sa-7Program6Basics4imp!|O@Iiff_flip!#3L$subr!yR'!v0'4Bool!s'$>andb_false_!tfBB!sp-!}Q<>!sU+_Prop?or_iff!~~7!uL2flip!tL?F!tL/!#3PI!sY1f!sS@F!#3}2!}kK=iff!~o-!#U=;leb_gt!#E?E3!#Qi?ltb!sF?8ltb!#QE6!zY,8BoolSpec!#QO4!#;{%e!#9G6!#8Q,!#:K$sym_co!#:L4!vPE?Equivalence_PER!sXE>eq_e!s[,!#@Ni7av8_nth!#=wC!#;v7@!#;v'!#@0=>!sK,app1!}76=!}7$tru!}6:!|_2@and!|`1!z/@l!zO?tb_l!#7r<:!#92$_mapC3!#c9$7tactics<f_equal_help!#5:78!#_X$fl!#BBA3inj!sI6!#]''7Inj_Z_Z!#8hh=!#G0+nat!y\jG!s{0_!#A|,!x}5=!x},map!waAg!z48?!sh,!#G_;!z312!vZi<!#>:%_blit".
Ltac2 kr_t_Z_tr_kit () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9Morphisms:forall_defC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C46Stdlib5Lists4List6nth_okC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8map_consC46Stdlib5Lists4List:firstn_nilK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6shiftrK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2eq01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsC5ARocqVerifyHarness?AgentSubmission3Lib5Cells8cells_atC5ARocqVerifyHarness?AgentSubmission3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC5ARocqVerifyHarness?AgentSubmission3Lib3Mem5wr_atC5ARocqVerifyHarness?AgentSubmission3Lib5Cells7cell_atK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell03I47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes3nat02C5ARocqVerifyHarness?AgentSubmission3Lib5Cells8cells_wfC5ARocqVerifyHarness?AgentSubmission3Lib5Cells;cells_bytesC5ARocqVerifyHarness?AgentSubmission3Lib5Cells=cell_at_splitI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C5ARocqVerifyHarness?AgentSubmission3Lib5Cells<cells_wf_appC47Corelib4Init9Datatypes3appC5ARocqVerifyHarness?AgentSubmission3Lib5Cells?cells_bytes_appC47Corelib4Init5Logic6eq_indC5ARocqVerifyHarness?AgentSubmission3Lib3Mem3le2C47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnK47Corelib4Init9Datatypes6option01C47Corelib4Init9Datatypes6lengthC47Corelib4Init3Nat3subc5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit9le2_bytesC46Stdlib5Lists4List7skipn_0C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib5Arith8PeanoNat3Nat8sub_diagC5ARocqVerifyHarness?AgentSubmission3Lib5CellsBcells_bytes_lengthI47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List:skipn_all2C46Stdlib5Lists4List9skipn_appC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03C5ARocqVerifyHarness?AgentSubmission3Lib3Mem:length_le2C46Stdlib5Lists4List:length_appC5ARocqVerifyHarness?AgentSubmission3Lib3Mem@bytes_at_ov_readC5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC5ARocqVerifyHarness?AgentSubmission3Lib3Mem8bytes_atC5ARocqVerifyHarness?AgentSubmission3Lib5Cells8cell_updK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega;ZifyClasses6mkapp2C5ARocqVerifyHarness?AgentSubmission3Lib5Image5usegsI5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega:ZMicromega;ZArithProof01C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05C56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions@Z_to_bv_unsignedI47Corelib7Numbers7BinNums1N00c5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit6Z8_eqmC35stdpp7tactics<f_equal_helpC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC5ARocqVerifyHarness?AgentSubmission3Lib3Mem3le1C5ARocqVerifyHarness?AgentSubmission1U7Z_dview<map_zseq_nthC5ARocqVerifyHarness?AgentSubmission1Z6ZIface7arr_lenC5ARocqVerifyHarness?AgentSubmission1Z6ZIface4parrC5ARocqVerifyHarness?AgentSubmission1Z6ZIface9arr_sliceC5ARocqVerifyHarness?AgentSubmission1U7Z_dviewGarr_slice_nat_nth_errorC5ARocqVerifyHarness?AgentSubmission1Z6ZIface<arr_get_fillC5ARocqVerifyHarness?AgentSubmission1Z6ZIface<arr_get_blitC5ARocqVerifyHarness?AgentSubmission1U7Z_dview3av8C5ARocqVerifyHarness?AgentSubmission3Lib3Arr5u8arrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC5ARocqVerifyHarness?AgentSubmission1Z6ZIface7arr_setC5ARocqVerifyHarness?AgentSubmission1U7Z_dview9av8_writec5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit6le1_Z8C5ARocqVerifyHarness?AgentSubmission1Z6ZIface3arrC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z7div_posK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00c5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit:shr8_smallC56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitions:bv_modulusC45stdpp9bitvector;definitions=Z_to_bv_smallC5ARocqVerifyHarness?AgentSubmission1Z6ZIface6wrap16C5ARocqVerifyHarness?AgentSubmission1Z6ZIface5wrap8K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7mod_modC5ARocqVerifyHarness?AgentSubmission1Z6ZIface9wrap8_modC56Stdlib6ZArith6BinInt1Z9mod_smallC5ARocqVerifyHarness?AgentSubmission1Z6ZIface:wrap16_modC5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litI47Corelib4Init5Logic5False00c5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit3c2sC47Corelib4Init9Datatypes8list_indK47Corelib4Init5Logic4True01C5ARocqVerifyHarness?AgentSubmission1P5Z_kit4u16sC47Corelib4Init3Nat3mulC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib6ZArith4Znat5Nat2Z8inj_succC5ARocqVerifyHarness?AgentSubmission1P5Z_kit6u16arrc5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit6c2s_wfc5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit9c2s_bytesC5ARocqVerifyHarness?AgentSubmission1P5Z_kit;u16s_lengthc5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit8c2s_sizeC5ARocqVerifyHarness?AgentSubmission1U7Z_dview3ctwC5ARocqVerifyHarness?AgentSubmission1U7Z_dview4zseqc5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit5ctw_zC46Stdlib5Lists4List:length_mapC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z6to_natC5ARocqVerifyHarness?AgentSubmission1U7Z_dview;zseq_lengthC46Stdlib5Lists4List9nth_errorC5ARocqVerifyHarness?AgentSubmission1U7Z_dview?even_div2_casesC56Stdlib6ZArith6BinInt1Z4evenC56Stdlib6ZArith6BinInt1Z3ltbC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC5ARocqVerifyHarness?AgentSubmission1Z6ZIface7arr_inbC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C47Corelib4Init5Logic3iffC47Corelib7Program6Basics4implC46Stdlib4Bool4Bool=andb_true_iffC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@subrelation_reflC47Corelib7Classes9Morphisms5flip2C47Corelib7Classes9MorphismsFsubrelation_respectfulC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsBsubrelation_properC47Corelib7Classes>Morphisms_Prop@and_iff_morphismC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C47Corelib4Init5Logic6eq_symC46Stdlib4Bool4Bool>andb_false_iffC47Corelib7Classes>Morphisms_Prop?or_iff_morphismC56Stdlib6ZArith6BinInt1Z6leb_gtC56Stdlib6ZArith6BinInt1Z6ltb_geC5ARocqVerifyHarness?AgentSubmission1U7Z_dview<list_ext_nthC5ARocqVerifyHarness?AgentSubmission1U7Z_dview4avctC5ARocqVerifyHarness?AgentSubmission1Z6ZIface8arr_fillC47Corelib5Lists7ListDef3mapC5ARocqVerifyHarness?AgentSubmission1Z6ZIface7arr_getC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z6inj_ltK47Corelib4Init9Datatypes4bool02C47Corelib7Classes9MorphismsIiff_flip_impl_subrelationC47Corelib7Classes?RelationClasses=iff_ReflexiveC5ARocqVerifyHarness?AgentSubmission1Z6ZIface<arr_fill_natC5ARocqVerifyHarness?AgentSubmission1Z6ZIface8arr_blitC47Corelib4Init3Nat3minC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specC5ARocqVerifyHarness?AgentSubmission1U6Z_dkitAarr_slice_length'C5ARocqVerifyHarness?AgentSubmission1U7Z_dview:av8_lengthC46Stdlib5Lists4List<length_skipnC46Stdlib5Lists4List=length_firstnC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decI47Corelib4Init6Specif7sumbool00C56Stdlib5Arith8PeanoNat3Nat3ltbC56Stdlib5Arith8PeanoNat3Nat8ltb_specC47Corelib7Classes?RelationClasses>eq_equivalenceC47Corelib7Classes?RelationClasses?Equivalence_PERC47Corelib7Classes9MorphismsNtrans_sym_co_inv_impl_morphismC5ARocqVerifyHarness?AgentSubmission1U7Z_dview7av8_nthC46Stdlib5Lists4List@nth_error_firstnC46Stdlib5Lists4List>nth_error_app1C47Corelib4Init9Datatypes:option_mapC5ARocqVerifyHarness?AgentSubmission1Z6ZIface=arr_slice_natC46Stdlib5Lists4List=nth_error_mapC46Stdlib5Lists4List?nth_error_skipnC46Stdlib5Lists4List>nth_error_app2C56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minC56Stdlib6ZArith4Znat5Z2Nat7inj_addc5ARocqVerifyHarness?AgentSubmission1U8Z_tr_kit8av8_blitK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell05C56Stdlib6ZArith4Znat5Z2Nat2idC5ARocqVerifyHarness?AgentSubmission1U7Z_dview<u8arr_join3kC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z8eqb_specC56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z8eqb_reflC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC45stdpp9bitvector;definitions9bv_signedC5ARocqVerifyHarness?AgentSubmission1U6Z_dkit9signed_wzC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqb".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma le2_bytes : forall v : word, le2 v = [Z_to_bv 8 (bv_unsigned v); Z_to_bv 8 (Z.shiftr (bv_unsigned v) 8)].
Proof. intros. reflexivity. Qed.

Lemma rw_cells_read_c2_b0 : forall m A cs k v a,
  rw_cells usegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes usegs m a 1 = Some [Z_to_bv 8 (bv_unsigned v)].
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C2 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read usegs m A _ k 1 Hb).
  2:{ rewrite !length_app, length_le2, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite le2_bytes. reflexivity.
Qed.

Lemma rw_cells_read_c2_b1 : forall m A cs k v a,
  rw_cells usegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k + 1) ->
  ov_read_bytes usegs m a 1 = Some [Z_to_bv 8 (Z.shiftr (bv_unsigned v) 8)].
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C2 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  replace (A + Z.of_nat k + 1) with (A + Z.of_nat (k + 1)) by lia.
  rewrite (bytes_at_ov_read usegs m A _ (k + 1) 1 Hb).
  2:{ rewrite !length_app, length_le2, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz. replace (k + 1 - k)%nat with 1%nat by lia. cbn [app].
  rewrite le2_bytes. reflexivity.
Qed.

Ltac rd_c2 H kn b :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C2 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          lazymatch b with
          | 0 => pose proof (rw_cells_read_c2_b0 m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
          | 1 => pose proof (rw_cells_read_c2_b1 m A cs kn v (wa (A + k + 1)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
          end
      end
  end.

Lemma Z8_eqm : forall x y, x mod 2^8 = y mod 2^8 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof.
  intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H.
Qed.

Lemma le1_Z8 : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = [Z_to_bv 8 v].
Proof. intros w v H. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z8_eqm. exact H. Qed.

Lemma av8_write_le1 : forall m A a n i (w : word) v,
  u8arr usegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> bv_unsigned w mod 2^8 = v mod 2^8 ->
  u8arr usegs (write_to_mem m (wa (A + i)) (le1 w)) A (av8 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite (le1_Z8 w v E). apply (av8_write m A a n i _ v ARR Hi Hn eq_refl).
Qed.

Lemma shr8_small : forall X, 0 <= X < 2^16 -> 0 <= Z.shiftr X 8 < 256.
Proof. intros X HX. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with (256 * 2^8) in HX. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. Qed.

Lemma b1_val : forall X, 0 <= X < 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr X 8)))) mod 2^8 = wrap8 (Z.shiftr (wrap16 X) 8) mod 2^8.
Proof.
  intros X HX. pose proof (shr8_small X HX) as R.
  assert (E : bv_unsigned (Z_to_bv 8 (Z.shiftr X 8)) = Z.shiftr X 8) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  rewrite E, unsigned_lit by lia. rewrite wrap16_mod, (Z.mod_small X) by lia. rewrite wrap8_mod, Z.mod_mod by lia. reflexivity.
Qed.

Ltac pb_store ARR a n A idx v RNG :=
  let SOK := fresh "SOK" in
  pose proof (u8arr_store_ok usegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av8_write_le1 m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(RNG)) as ARR';
      replace (A + idx) with E in ARR' by lia;
      let LN := fresh "LPB" in pose proof (av8_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNP" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac ct_store_fc ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok usegs _ A (avct fc dl n) (2 * idx) (wa (A + 2 * (2 * idx))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_fc m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength (arr_set fc idx v) dl n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set fc idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.
Ltac ct_store_dl ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok usegs _ A (avct fc dl n) (2 * idx + 1) (wa (A + 2 * (2 * idx + 1))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_dl m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx + 1)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength fc (arr_set dl idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set dl idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac close_lens_with LENS U :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; U; dsred; rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; assumption.

Fixpoint c2s (ws : list word) : list cell := match ws with [] => [] | w :: r => C2 w :: c2s r end.

Lemma c2s_wf : forall ws, cells_wf (c2s ws).
Proof. induction ws as [|w r IH]; cbn [c2s cells_wf cell_wf]; [exact I| split; [exact I| exact IH]]. Qed.
Lemma c2s_bytes : forall ws, cells_bytes (c2s ws) = u16s ws.
Proof. induction ws as [|w r IH]; cbn [c2s cells_bytes cbytes u16s]; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma c2s_size : forall ws, cells_size (c2s ws) = (2 * length ws)%nat.
Proof. induction ws as [|w r IH]; cbn [c2s cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.

Lemma u16arr_to_cells : forall m A ws, u16arr usegs m A ws -> rw_cells usegs m A (c2s ws).
Proof.
  intros m A ws [Hb Hw]. split; [split|].
  - apply c2s_wf.
  - rewrite c2s_bytes. exact Hb.
  - rewrite c2s_size, <- u16s_length. exact Hw.
Qed.
Lemma u16arr_of_cells : forall m A ws, rw_cells usegs m A (c2s ws) -> u16arr usegs m A ws.
Proof.
  intros m A ws [[_ Hb] Hw]. rewrite c2s_bytes in Hb. rewrite c2s_size, <- u16s_length in Hw. split; assumption.
Qed.

Definition ctw_z (fc dl : arr) (n : Z) (k : Z) : word := if Z.even k && (k / 2 <? n) then wz 0 else ctw fc dl k.

Lemma avct_fill : forall fc dl N n, 0 <= n <= N -> N <= arr_len fc ->
  avct (arr_fill fc 0 n 0) dl N = map (ctw_z fc dl n) (zseq (2 * N)).
Proof.
  intros fc dl N n Hn HN. unfold avct. apply list_ext_nth.
  - rewrite !length_map. reflexivity.
  - intros k Hk. rewrite length_map, zseq_length in Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    rewrite !map_zseq_nth by lia. f_equal. unfold ctw_z, ctw.
    destruct (even_div2_cases (Z.of_nat k) ltac:(lia)) as [[E D]|[E D]]; rewrite E; cbn [andb]; [|reflexivity].
    rewrite arr_get_fill. unfold arr_inb.
    destruct (Z.ltb_spec (Z.of_nat k / 2) n) as [C|C].
    + replace ((0 <=? Z.of_nat k / 2) && (Z.of_nat k / 2 <? 0 + Z.max 0 n) && ((0 <=? Z.of_nat k / 2) && (Z.of_nat k / 2 <? arr_len fc))) with true; [reflexivity|].
      symmetry. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
    + replace ((0 <=? Z.of_nat k / 2) && (Z.of_nat k / 2 <? 0 + Z.max 0 n) && ((0 <=? Z.of_nat k / 2) && (Z.of_nat k / 2 <? arr_len fc))) with false; [reflexivity|].
      symmetry. rewrite !andb_false_iff, !Z.leb_gt, !Z.ltb_ge. lia.
Qed.

Lemma zseq_122 : ltac:(let v := eval vm_compute in (zseq 122) in exact (zseq 122 = v)).
Proof. vm_compute. reflexivity. Qed.
Lemma zseq_78 : ltac:(let v := eval vm_compute in (zseq 78) in exact (zseq 78 = v)).
Proof. vm_compute. reflexivity. Qed.

Lemma arr_fill_unfold : forall {X} (a : parr X) ofs n v, arr_fill_nat a ofs (Z.to_nat n) v = arr_fill a ofs n v.
Proof. reflexivity. Qed.

Ltac mv_group LEM H MUx WMx :=
  lazymatch type of MUx with
  | munch ?W ?ma ?mb => apply (LEM ma mb _ _ W) in H; [ | exact MUx | exact WMx | cbn [disjoint_from]; slia ]
  end.

Ltac fix_lit_store :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
           change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) =>
           change (Z_to_le_bytes 1 z) with [Z_to_bv 8 z]; mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?signed_wz, ?unsigned_lit by lia.
Ltac br_solve := br_norm; solve_cond_rec.
Ltac br_true :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_solve]
  end.
Ltac br_false :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_solve]
  end.
Ltac bool2prop K :=
  repeat first [ rewrite Bool.negb_true_iff in K | rewrite Bool.negb_false_iff in K ];
  first [ apply Z.ltb_lt in K | apply Z.ltb_ge in K | apply Z.leb_le in K | apply Z.leb_gt in K | apply Z.eqb_eq in K | apply Z.eqb_neq in K ].
Ltac br_cases K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; unfold bv_eqb, bv_ltu, bv_lts, bv_leu in K; rewrite ?signed_wz, ?unsigned_lit in K by lia; bool2prop K
  end.

Lemma av8_blit : forall dst src N dofs sofs n, 0 <= dofs -> 0 <= n -> dofs + n <= N -> N <= arr_len dst ->
  av8 (arr_blit dst dofs src sofs n) N
  = firstn (Z.to_nat dofs) (av8 dst N) ++ map (Z_to_bv 8) (arr_slice src sofs n) ++ skipn (Z.to_nat (dofs + n)) (av8 dst N).
Proof.
  ltac2:(KReplay.run1z (kr_c_Z_tr_kit ()) [] "#,;]p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g001;S11O1Q10Q!s-%!s%,g001YS12g0025S13f2O2S14Q12Q13f1O2S15Q!sE%SS16f4f2O2f5O2Q12f6g0030S17Q11f8O2O2g004>g005Rg0065g006SS18Q!s%$g0078S19O1O1S1:O1S1;O1S1<O1S1=g007]S1>g008hS1?Q11f9f6f8f5f4O6S1@f7O2S1Ag00:7S1BQ!sZ$:TS1C!s1%;3S1Df6O1Q1>f9!sT%EO3S1FQ!sT';SS1G!up$!s4$oS1HQ!tN%Ig00<US1J!uB$!tB$4S1KO4S1Lg00=eS1MQ1=Q1DQ16f6f4O2S1NO1S1OQ!t4%PO3S1QO3S1Rg00>CS1Sg00>aS1Tg00?@S1Ug00?WS1V!so$FO2S1WQ!s4&QO2S1XO2Q!sT$@7S1YQ1T!sD'>Q!v/%:f7!v3$5O6!w7%S1Zf0O3i201npB0120Q1S!s_$U!sb'LO2S1[!s4'PO2S1\!t6$Q!t1&Z!sS-C!uZ%f7!vd%:f8O2S1]O3O2f0O2O3!t3/g00@QS1^Q!w='!sj%EO2S1_!t14f0!t6-!wK&Q1IQ!w9%!uL%4S1`O!vy$a!sP'!w<-7f5O2S1bO1S1cQ!td%!s$$!td4hS1dQ1_Q1O!u`6^!uW+!t0%]O2S1eO2S1f!sF$a!u`$!s|2!sS$1Q1KO2S1g!sz4f!uW&dQ1eQ1cO2S1h!sk7!tG&!sd&!v1&f!v7'1Q1`O2S1iQ!sdGQ1Df8O1!uJ0f0O2!s7$iQ1df0!tY$!sp94!spB!s:&!su$!uP&!sK&!sy2g00A?S1j!sq,7!sq/!y/$!s:$O2S1k!s?$!tL&d!sS+OO2S1lO2S1mO2S1nO3!st$1g00AjS1oQ13!~-%pQ16g00BGS1qQ!s>%6O2S1rQ1pO2S1sQ16!s>&!y]$t!s3%g00BdS1uQ1p!s7%Q1NO2S1v!|R%wO2S1xO2S1yO3g00CAS1z!uC$1!uL%O1g00CfS1{!tf%!vZ&Tg00DF!s9%Q1{f!s>${f0O1!u7&Tf1f0!sy$Dc!s1$2O3i211y!vY$1i221x!s1$2S1|!v++pg00EFS1}!s}$T!#7S&DQ11f0!sU%Q1{!s:$!u`$0O2!sk'~g00EkS20f7f7g00FXS21Q11f7O2O<S22Q1nQ1yg00G2S23!u<%!t2-1g00GXS24!t/$!s%%6g00H8S25Q1kQ1sQ!s]:H[S26!s]-qg00I;S27!xt+rQ!uID~Q20f6f6Q!u+%6O2O<!v6,Q22OBQ1mQ1x!tT8Q!u-1Q25!z&+t!tJJ4f4!tJ&4!tJ%lQ1w!ui;I^S28!t@-!s@%!yv%u!x^&2i231m!t5$!|?&S29g00J>S2:!uQ0Q1OQ1v!tvIQ1NQ1N!tx%!{2$O<OB!s$$<g00JeS2;!{L'g00KGS2<g00KaS2=g00L<S2>!sF'!z}'vQ1NO3O2Q2=Q12!t/$3!sD03!#6n$!uW'bO2!w9$;Q13f9O2Q2<Q2=Q!t#$f9O2S2?!sc'o!s9+@f9!t2,f9!t1$S2A!sO&2@!t42f:O2S2B!t6+Q1uf0f2O2S2C!t@1Q!s7$!t>-!s7$S2DQ2C!uL-2C!uL/2D!uL4uf1f!s7&!uR':!uR2!tb$E!si'Bf:!uH-:!uH&!~s'2B!uH3;O2S2G!t+,>O2S2H!t/0>!u@1!sI%If>!t6->!u=0I!t3+S2J!s[&?O2S2K!zf%LXS2Lf0f6!u@-!s5&!t6&q!s5%S2Mf0!t5-6!#9F$!t4%Mf6!u@'qf1f7!vB%!s%=g00M:S2Ng00MZS2Og00NFS2Pg00O2S2Q!sI%O[S2R!s1%PD!s-&eQ19O1O2S2Sg00QCS2T!s@%QlS2UQ!s%Ig00RKS2VO1O1S2WO1S2XO1S2YO1S2ZO1S2[O1S2\O1S2]O1S2^O1S2_O1S2`O1S2aO1S2bO1S2cO2S2dO3S2eQ!u,$Q!u$$Q2SQ!tg$Q2_O2S2fO3S2g!sH:]O2S2hO3S2i!s9'VO2S2jO3S2kO3S2lO3g00RjS2mO2S2nQ2NQ2OQ2P!sx'd!s/'f!s/'hQ2jO3O3S2oO3S2pQ!sa%q!sa'!s/+n!s/4!sJ>!t?+!tu%UQ2cO1S2rO2S2s!sB1aO2S2t!s:1\O2S2u!uw4[O2S2vO3S2wO3O3O3!t{&x!tE'x!tN:bO2S2y!s:1`O2S2z!s4'ZO2S2{!sz-|!sq'!s/>!t42^O2S2}!s:'v!u54YO2S2~O3S30!t7,31!st4!y8+!xw+}Q!xN$32O3S3!sa,4!sa&!sj+!ss6!w4+t!ss-!s/%{Q30O3S35!vk/36!sr'6!vt4!s/b!uW5zQ2lO3S37!tL+8!sS4u!t},!vf&XO2S39!u%-:!s[4z!s[4UQ!}}$2S3;O3S3<!sc+=!uf'!s/>!t/'!tm+!tv6!w/5!tS+wQ!t}%!u%->!tDF!s/+>!v`?3!s},!sM4!zK-35O3S3?!tO+@!t''!s/+!y[4!yv6@!sA44!v#F!tU'30!wT'WO2S3A!v20!sn4!}f+{Q!sQ%!u0&B!v+=!|?+i!s/'!yT+w!s/'~Q2jO3S3C!tL'!tN2!#55F!sJF!tu+!s/,:!s/3!vR6!#39'tO3S3D!s='z!vi-~!vUAsQ2p!vJ+E!t\=!s/4!si,!#8t'!x0+!#8}-!s/$30!s/'A!vn&F!vn:!wl4!uL6!w~-3CO3S3GO3S3H!st5!zuH!s/5!s\4!td83HO3S3I!v[+J!v7[!v-$K!v+0S3L!tR'!~PF!t@P!{A+39!tI&MO3S3N!wTS!#9d,3G!sa%S3O!wF2!{&4!#6>P:!tV<2yQ3O!t}=!u~S!s/%;!v/&PO3S3Q!z_9!wVt30Q!t?%R!wHI2yQ3IO!{Oh!#@DF!zG,!{F5!#8~'!#65-~!vR6E!t?OE!t64!#5E&3DQ2v!t'+g00SVS3SQ2OO1!ws,!s$~!s$~!s$cg00T6S3T!v'$g00TVS3U!vR$U!#L6$U4S3V!#Vc%S3Wf2!s@%Q!s;%9O!#jz$URS3XQ11O1O4S3YO4f!sh&!sT08O2f5Q!sO-Zf3!sA&7O2S3[O4O4g00V0S3\!sK$g00VNS3]g00W2S3^!s;'W]S3_g00X<S3`Q3`g00X\S3ag00Y<S3bQ!sQ&Q3_Q!sG$Q!sB%`S3c!sB:ZDS3d!sB;hS3e!v-%[SS3fQ11!#m<$\6S3gQ18!#Ol$1S3h!#D'$ig00\[S3jQ!sS&9O2S3k!uT$]BS3lO7Q!t<9Q!t7$!s]'!t#&2S3mg00]bS3nQ3iO4Q3lO7O7Q!uD9!t%Bkg00^IS3o!sq,!sXBmQ3nQ3k!sS&S3pO7O7g00_0S3qQ3`O1Q3]!sg9!wQ8!u-Wg00_R!v3$3O2S3rQ!v{+3hO2S3s!tl+t!uDBi!uD$s!vdbsQ3oQ3r!tD+u!tDH!sV'O7O7S3vQ!v]~!v]1Q!vP/18Q3g!zr+wO2S3x!xxI!w7%g!zU+y!uL$x!vjbx!vj0!sSBy!vg0S3z!tF%!vg~!vg6g00`5S3{!|_%!v6-:!v6%|O3S3}!vrN1:O2S3~!uR$}!vmb}!vmO~!vm140!vm~!vm<!v_,!zV+O2S41!u9IkQ3nQ!sS+!vTZ41!vTOk!vT22!zC~!zC@XS43!s7$sQ3xO3S44!u7I|!vR$4!vRb4!vRO|!vR25!vRH!tNE!y=-!sr^3r!uB$x!srn!#:1'46!su,!{0F!x?%m!s/'yQ3~O3S47O3!wu'8!s$3g00a;!t$,aO2S4!s;$]f0f2Q21g00bOS49g00boS4:!#jK$!s6$cO!#nh$Q4:O3dg00d;Q11!$/|$3O4S4;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#xG$8i294__x!#sg$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?Q!#lY=!#mi'8!#mE+f1f8!#m_,0f8!s@-0O3S4<O2O!#pg05O2S4=!sL&9f5!sf-5!#@/$4>!sD'!#pe+!sh/7O2S4!#s}%f4f7!sh-7!sh&@!sD'!sh$S4A!sk3Q1uf!#rC$4B!u&+6Q4B!#sM,4B!#q6,f6!sq&C!sq/E!tT+!#r~'2FQ!t=76f9!t=%D!sx+<Q4D!t=/D!t=/<!#sY,2Q16f:f;O2f<!s6&3f<O2S4EQ4E!vK,6f:Q16f;!sB%F!$'D$1000!s+V127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0f3f;fDfAfCf7f5f1f9f2f4f6f8f:f<f>f?f@OBi2@7__arith!{[$@i2A2z5!s2$Ai2B2H!s2%Bi2C2z4!s2$Ci2D2H!s2%Di2E2z3!s2$Ei2F2H!s2%Fi2G2z2!s2$Gi2H2H!s2%Hi2I2z1!s2$Ii2J2H!s2%Ji2K2z0!s2$Ki2L2H!s2%LO4Q1gg00dZS4GQ!$89+O6Q1_g00f2S4H!$93$O6!$3#&AO2Q4HQ!$9x$O6Q1[g00gDS4I!|O$!$4t$K!sk%\g00gc!s;$!$8g$O6Q1Wg00hDS4J!$6\%6O1!sB+Xg00hfS4K!$7S$Q1P!s>%!tI%RO2Q!sA&FQ1Q!sA%Tg00iES4Lf0Q1ZO2g00i]S4MQ1!$9#3;!wf$7f6O6S4Nf9!z4%TQ4Lf2!$,N'0f0Q1Df9O1Q4HQ!sM&6Q4Lf1!s>&O2Q!$2?,Q1{f2O1O1S4Of2O3S4P!#y~&!#|s$!sE%2S4Q!s2'3Q!$0_2Q1!$0Z,|Q4OQ4Q!$%rJ!sz$!s,'!$%z%!tB+RO<f2!sC'4RO<g00j9S4S!uk$Q1Df:!uG$2>!sh+BO2S4T!tq,4LQ1{Q2>g00j`S4U!sv/!sg&Q1~!s,%!$,lG:f:!$,l%:O2O<O<f0O4Q4Tg00kBS4Vf3O1!~[%Q1{f3!tn%!$%g${f4!s5%!#3y-!s;'!w<2!s;$S4W!s2'!#40+!s7%!$#[-4W!$%r3{f5!s|%1Q2HQ2JQ2KQ!#8v/!#\81~!s/'!#jW&39O3!#a+$4X!#_`939Q3FO3S4Y!sE24X!s7%!#\q/Q!#Yz%!#Y#/2O2S4Z!#YB+!#Y0$!#Y''3O2S4[O4O4Q!#X~%!#H~~!#H~0m!#@j'\!#GQG!sV,]!#LEZm!#EC0!#HB$S4^!#C1f!tm,_!suamQ3j!#Eh+S4`!su+4]O8S4aO8O8Q48Q4;!#B+$!#Ax$!#Ao$!#Ag$!#A_$!#AW$Q!#@I3!#Bv$!#<P&0f!{b-f!{]/f0!#>&%bO!y]$cQ14Q2>f!$>m$4d!sL&3f4!#<O9!#<'1f0f1Q1{f9O!s[$f5f6O6!#;A$!#:3$!#:,$!#:#$!#9y$i2M4cstr!s4$Mi2N3Hk!#:<$NO4Q!#6I%!#6e&3!#6e$ef!#bt$kgg00laS4fQ1=O1S4gQ1YQ4gO1S4hg00mC!s3$g00n3S4i!#8Y/>f;f=f:f9O6!#?+$jf4O3Q!sL%4j!t?&4!t?%k!t=$nQS4lQ3T!t;&mQ1TQ4g!up$0S4n!tJ$mO1S4og00oLS4p!sH%!#82'4hO4S4q!t3%O1S4rg0103Q4mQ4n!vr%S4sQ4p!s8%Q4oQ4qO4S4tg010`S4uQ4sQ!s4$1VS4v!sM'qQ4v!t9&4hg012M!un$O4O!uI$rO4S4wQ4jg013<S4x!s^$jO2f4Q4kg013hS4y!w+$!$Cd&14SS4z!u+&kf4f0O6O;!v<&1B!s+$!$M3&;O1Q1>f>!ve%{O3!sG'!$LD3!w6%4O4!$L6/;f9O2O1Q4{!#5<$f4O3S4|Q4|Q4x!uJ$|O2O9i2O5lemma!{[$Of0Q1SQ4gg015BS4}!sv$HQ1<g015dS4~!tK$?!tE'<f9f8O6S50!y^'3S51O2O2!wg&4gf0Q4|O3i2P1o!t2$PQ1SQ11Q49Q11g0172S52Q52g017PS53f:!#:='g017mS54!s7&!#Ex%oQ13!$QO$O2!sJ$8!u}%!tQ+O2Q!tw$f<Q16f9Q1u!sA&f:!sZ$3!sE&!sX,n010!s#$20000S55!u]$Y!vE$!uz,!$BI$!uE&Q1z!uE$Qg019XS56!t2-g01:?S57!#>=%!s<&!$=Q%!uR&O2Q!sG+4O1f;!sG%;Q!#<f-!tN1!vQ%Q!vL$Q53f<!#<<+!vB%5!vB%<Q2B!v;%!sO%!#<f/!sP-7Q11f?!vg'!v3&>!yS$!vR&5O1f<!vR0?!sp'!vR2!sh%!{/7<!{/%?f=O2S58!{/>>f;f:!{/4<!w|$1Q58!{/&5!s+$0!vZ&!tq&g01:_S59Q49!v?,!xO$6O1O2S5:!up&6!vB%=Q2GO2O2S5;O2S5<!vH0!sY&=!sY/!vK$@!sY%>O2S5?O2S5@g01;;S5Ag01;[S5B!w|$9Q5@Q5AO3Q2<!s7'<!s7$S5C!s7'?!s7&D!{+&<4S5Ep-0Q5Bp-0p-0g01<VS5Ff0f1!#Gk%!#U-$2S5Gg01=4S5H!st'!ui'!v2$!$Rf$5I!u6&7!ui%>!|I&!x?%2S5JO2S5K!up0!s`&L!s`/!up$A!sY%MO2S5NO2S5O!uW3K!uF&P!s7'N!s7&QO2f0O!#<J$Og01=jS5R!v/$?O2Q5BQ5C!sm-:!s\&S!s7';!s7$!vC&>LS5T!v=%p-0i2R1BpB112Ri2S1A!s1$SS5UQ4p!sK+!#8P$Q5B!s;+!tB$BO4S5VO4S5WQ2<g01?;S5X!s_212R!s_2g01?l!sI+Q5FO4S5YO4S5ZO4S5[Q3lg01@JS5\!so6!sf$A=!sq%O2S5]Q5VQ5ZQ!sT'!sK%Q5]!s+$YQ!y$'Q5GQ5HO4O8O8S5^Q5P!vQ-I!vQ&_!s7'J!s7&`O2S5af0Q5QQ5Qg01AjS5b!sx&4u!uH+B]O3S5cQ5QO4O=!wo%Q5R!wS$;!wj&D!t?-=!t-&d!s7'>!wj+Q4l!un7ZQ2<Q!x$-!sA%!#=3%5eQ!wK$Q5XQ!v`$Q5^O7S5fQ5aQ!t~+5cQ5aO4Q5Q!tX-L!tX&g!s7'M!s7&hO2S5if0O;!uE-=Q5>!uE&S!#3E%6O1f=!#6%$TQ5U!tW5Q5aQ2<!sT&7O1f!~[$jQ!v{%k!sQ$_Q5jf0Q5`!s%$!u#/`O4O6Q5i!s%$!s?/i!w0,g01CMS5l!#4],!sL$d!tq,Q1!v{EfQ5k!t21kO4Q5i!u40!#]v$5mQ5hO2!u2$gQ5mf0Q5h!s%$!se/hO4O6!v^,l!#5s-Q!#RH$6Q1Df>O!#RH+6O1Q2IO2S5n!#RH4Q4Uf6!sL+!#SX&!#6k%o!sq&Q1~!s,%!#RRG>f>!#RR%>O2O<S5pO<f4O4S5qQ5nQ4V!uk%2!#550r!$Ru%=O2S5s!#IV/=!#RO0!sI%tf=!#Ia,=!#R@-5t!#R@'S5uQ2IQ1!$S{&!~?$v!t+0B!t+2!sI$wf!#al,f!#ak-Q5w!t+-x!s[&CO2S5yQ11!#39%!v?%!#R1%!#R'1!#Qy$!$'}&!#QbC!#P\B!#Q4-5z!#Nm+b!#RYN5zg01CmS5{!sE7f4O6O7Q!sC:5O6S5|O7!#O/Hi2T4__p!#;|$Ti2U4__p!#<8$U!v[02>!#<S$!ws$<Q2>f1f2O2f3O2f4O2!#NW9T!s+$Uf0!|q,=!#XN,49!#<4%=!#<4'G!#3p$AO!sI86fD!$[]%5AO3fD!s?&f7O5!#OT,E!s+$F!s+$G!s+$H!#OL$!#OE%2!s$+4!t1'AQ5@O3Q4M!s4&49!s@$!#E35f0!#Cn%A!#>p%uQ1{f8O!#DV&3S5}!sH&B!s@&O3S5~!#D;J?!#D;$Bf@O2S60!#D;=Af>f=!#D;3!#Dt$61O1Q60O3O3S62O3f8O3O3i2V1b!xK$V!#L3$!tQ'!tK'>!tK%Af?O2S6!sc$4f7O3S65!#Ku'!v105~O2O2f0!$nD%PS66!t$'9!#M;$DQS67f7!#5]'S68!tD&63f7O3Q3q!#QK$69!vA1Q66g01E1!sb-g01EVS6:Q4L!s<1F:S6;!s7&f7O2Q68O3Q67f8!vq&O2Q49Q!s`%9Q1Df@!s:$!s[%@O1f9!#Jm8!x6$EQ1{f;!#MN$!so%4gf1!vZ'>fEfCO2S6<f;O3Q!u=3O3f1Q4Lf:Q1DfAO!#fB5;O1O1S6=f;O3S6>Q!#b+1;!vT%?!tS+!#fBB6=Q6?!#fBL;!sg$!s,$!#9h'!tB&@O<S6A!#N0$;O1Q6@O<!#:v%!vW$B!#:v,;O1Q5wO2S6B!#:v8!sl-!sb&Q1~fBO1S6C!#:jIBfB!#:j%BO2O<S6D!#fA%6B!te&<Q1DfD!te-<O!#9@&DO2S6EO2S6F!to9<!sV'!u}+<!u}%G!s{&Q1~!s,%!t{HDfD!t{&D!#h;%:O4S6HQ6FQ4V!#4~$!#<d&=!t7%I!#h<+!#>q%!#h<0!s;%!y62!|d&J!s2'!#h</>O!#h</6J!#h<5!|,%!#=''HO2S6K!#='/H!#='1!sI$LfH!#=',H!#An$6M!t8'L!#=-+6N!s^&IO2S6O!t9,!s6$P!t90!s9$Q!sk'OfI!t2-I!t2&R!sE+!t2-S!t2&JO2S6!wa+!#c#'!#jR33M!$Pe&6U!sE4{Q3K!#jX33K!#j9E!s+/Wf4!#?@+f2!s2-!#jS24Q4[O4S6V!#?hD!#gyD!#gLg!$7_%;O2S6W!#@_&6X!#gW+a!$'b$!#gTL!s+$:!w\0!#fv,5O2S6YQ2>f4!%4F$YQ11!s2$3!#|2Rf0f3!#g5$EO1f5f6f7f8f9O8!#>a,C!s+$D!#>mF!s+$LO4Q!#7A%!#7]&<!#7]$Zf<O3g01F!#d5+GO!s1+HA!#d@$3!#9M5G!~X'!{$&[!#9H+GfEO2S6\f=!#gA'6\!tF&=!tF%]O3Q4l!#f/-Q4rQ4wQ6\Q!#e@$6\O2f=Q6]Q!#e;/Q!#e6&6]f=!#e6$!#Vy&!#cb&!t{6F!ui'3S6^!t~%_!#>Q+6[!#>A-`Q21!s<$_O2S6a!uM,F!#7'$bQ6ZO3S6cg01I2S6dfFf!vq'!#7n-C!#7n15yO2S6e!#7dA!#7U$C!#7U$CO1S6f!#7XICfC!#7X%C!#9U$gO<f1O4Q6e!te&=Q1DfE!te-=!#9U'!ww$hO2S6i!to9=!sV'!#9U'=!#6w$!sx$Q1~!s,%!txHEfE!tx&E!#9R%;O4Q6iQ4V!#8A$2!#9=0;Q13fGO2S6j!#6l/G!#8#1!sI$kfG!#6s,G!#6s%l!#6s&k!#6s,mQ6L!s;$KQ6NQ6O!#N121!#7%=!$jw-9O3S6nO3S6o!$[/8fQ6n!$[K:!$oD-jO3S6p!sP;h!sY7!#{V$A!$\_$6q!#7}%!#884!#8::Wf2!#{9%5O2S6r!#8,5!#{Z&6O2S6s!#{Z~!#{Z<y!#7k't!#PI:8O6S6u!#{HZy!$PB06v!sVBx!$Ah06w!$E<t!#~=B41!#~=/!up=!vO:9O6S6x!t2H!u^,yO7S6z!$Bch!$W\'6{!suak!#~X06|!suf!$EE'S6}!sug!{$,~!su`47!$&4/!wNg~!ti'70!su,!ya96{Q5zO7S71!$Fe2!#B%R!s+$!#b[$<!s+$T!s+$U!#7$<!#8H,2O2S72!%3Q$=Q12f2!#JF$!$AP/7!#Bf&6f2!#8a%f8Q4CO2S73O2!#CC'8O2S7!s2$4!s2%5Q2>f5f7O2S76!$AU%8f9O2!%3u$2Q!%76&!#Kn$!sh&7!$F;$9O2S78!#\B,!$AJr!#]++12fL!#M6,f1fKO3f3f1fIfKfLQ1{fDO1f2!$,%$f7f>fFfGO@!#Dx,!#DlIO6O!$@z$Li2W1H!wp$Wf0O1!#W&%A!#{H%4S!s7&B!#{8'Q5wQ!#TB'79!#?D+6;Q1{Q12g01JAS7:!#S]&6CQ6D!#Td0f0O4Q79Q!#Q5/!#P~&fFO2S7;!y60!s9$<!#>[/!s9$=fF!#>[,F!#>[$7!#W[&7=!#>[+7?Q6k!tu$jQ!#>g&!zY6!#=:$!#NB-3R!#<l3!#<h16Vf!#f=,4Q3W!#<B~!#<B<!#6}&!#;0Gk!#9\C!#5[C!$8p-!#:196O6S7@!#<9F!$Tf-!#5PVs!#9%/!srax!$VQ/!tff!wa-!sr&!vN:7O6S7A!#7'a!#6w<!|a/!$TC+2!%B|/0!|S$f4!#Z4$4Q6YQ12f5f4O2!#6E$4O2S7Bf:!#5U]!#5I,!#ck9MQ1{fC!#ck'69!%Tk&!$<g$3S7C!#S]&CO1fJf2!#5i%=O;!#5eR!#5T+n200212V000010211000!s'$i2X2b!$<>$X!s+$VQ65g01Jc!#hy,63f7O4O6!#jh/64!#jP;@f=f<!#jP3!$8O$7D!sw$O!ua$EO3f7O3g01KHS7F!s}&7Ef7!%Yp&^!tR'!$Nh$63O2S7GO!$NT&8!$NT+!%ZJ+?O1!sE'!sg&?!%[1$!sQ,j!#iQ%!t,,!#i5%S7H!#Q''7O1Q1qQ2IQ2KO2S7IO2!#Q%87!sT'!#Q%'!#x,$7JQ7HQ7I!%T+9!%UU/Q2!#k0&Q2IQ5p!u?'2K!#QbI?f?!#Qb%?O2O<S7KOB!#gm'7!uW+!uR-!uL%L!uJB7J!vr+~!s,$7KO<f5O4Q7LQ4V!%]{$!#Rf&8!#Rf,AO2S7M!}Q0A!#Rf1!sI$NfA!}\-A!#dv-7N!#;-,OQ5wQ11Q5vQ5xQ5y!vb$L!%R?%7!#ce+!$bg%!t6&q!sG'Q!~k02!%Ni,7Q!#BU$O2S7R!%Nl$!y}$S!#SmN~!$Np,AO3S7T!#c~&7!#c~4!%=J4{Q!%0R&!#SY8iQ3F!sB1!s}+!t-?wQ3P!s{=u!u&-;O3S7V!t14!#>['S7W!#TN&!#ehC6sf6!%'%,7X!#ek8Wf3Q6rO4S7YO4S7Z!#??~!#??16W!#NG07[!#;4AmQ3nQ!#ex+7\!#?E<6u!srG!$sq,!#T=r6t!usEn!#ON+O7S7]!sr<v!srH!#S}'7^!$tsu!uFB!#UQ%!%&k+S7_Q!#UQF!#T|D!#TOD!#S',5z!#Pu~!#Pu97B!#Mj'5O3S7`!#PM$6!s<+4!#?P%!#7--3O2S7a!#Q''3O!s7$b!#5r%3!#K4%cQ!$lR$S7d!sd&!$nm'6!$nm$S7eQ2=f9!sO&!#Ps%!s?$fQ75Q76Q2>f6f7!#PtK!#PhR6M!#CK$3O2f3f5fHfG!#As$@!#P^%!#nT$:O>!#As,!#nTMO4Q7GQ4H!$'2$!$h8'64O2Q!$ho'>!#@a&6O5O6Q5Of0!$W}%Wi2Y2C!$1m$Yf0O1Q12!$L\-!$+L/!#B+9?f<f;!#B+3=f;O2O1Q1>f@f>O2S7g!#B2$hQ1df6!%z@2=O1Q7gO3S7iO2S7j!$Lw$!$,A6!$NY%O!#F-%@!$K&$!$0M$!$>t%!$M\,A!#@|&!$M\5S7k!#nm+!#CW/=!#CW'7gO2S7lO2S7m!sF$!t^$7k!v2&7EQ1df7!%ri$!%w<4>O1!s[=!#Cd+f0O2S7n!sj1!%w$,!t]$!tg,!$/h&7oO3S7p!#>d%5tQ1qQ5t!$>T$7q!$+OD!sv&5!%p[J=f=!#CH%=!#CH$rQ7oQ7q!#DmM!t>&7r!#Dz/OBS7sO<Q!$?1/!$>z'@O2S7t!~~0!s9$u!#C1/!s9$vf@!#Az,@!#3-%w!#A~&!%o\+S7xQ7N!s;$MQ!#C@'7PQ7RQ!#B6,!#B9>!#@n>hQ!%Z}+7y!sN'y!#A><vQ!#n0$!#A>8!%cO-!#ne';O3S7z!s[3!td5!tm0k!t/9!%X9'uO3S7!#pN%7|!sS%!#B72!#B?3!#APr6uQ3p!#XmY6W!#j//Q7\!#@N~!#@N8!$l|%y!#[/C6xQ42O7S7}!#?y~!#?y6!#AM%!%CfD!#X}9:O6S7~Q!#B+I!#jXD!#Fh+80!su`41Q3j!#G/,81!tlay!tl22!su+4]!#B+vi2Z4__p!#8T$Z!#44?<!#A~$4<!#5G'5f0O2Q7`!#l%-!#A|&1!#A|$!#l%$7!%/B-!#Ak'7!%1Z'f:!s9'!#[:$83!#Au,7O2S84Q78Q12f7!$A$&11f6f7!%-FK!#A~O!s+$Zf0Q6lQ7>Q6Yf5Q!$9g$fGfFf1f3!#B%,9O?!#B%\pQ!%&V%!#=R1!$gB=?!#VV+!$K$$8O1Q16f?Q5tO!$gB4!sP47Q!$?n%!sR&}Q!$I[=62Q1d!#\D$!#>j,!$j1$7O1Q7D!$id-!s8+12Q7D!#[>'!sI/8O1Q61!sI%61!to,!umD@Q!$u~$!uC+9!um%@Q2I!um6!sP4!um$CO!$j10B!vW%!#CS$9O!$g,%!#CS'C!sp'!$j1C!#E{3Bf?f>!#E{3!#Ep$85!#E~$CfA!vu%Q1d!$IT,O!$i{-9O1Q85O2Q!$iw1AQ1{!%,`$S86!u^&:!v0%A!#]_$8!|F$8O2S89!v90!s\&:!s\/!v<$DO2S8;O2S8<O2S8=O2S8>Q4:Q!$is'!s5$O3!~]$!s7%9!s7$S8?!s7'=!s7&!vh$!$cl1!sJ&!u;+BQ!#sf'8A!t]&;!u;%BQ7vO2S8BO2S8CO2S8D!u;0!s\&E!s\/!u;$EO2S8FO2S8GO2S8HO2S8I!u+3D!ts&J!s7'H!s7&K!$iH1KkS8LQ89Q8=!$`J$8?!sm-6!s\&M!s7'8!s7&N!us%!$bV'=g01LLS8O!$b[+8J!so-A!s^&!$k$&8C!s7&QO2S8Rf0Q8KQ8K!$`T/8K!$fQ,8LQ86Q88!ts&@!t&-:!sq&!$k=&8<!s7&T!{,%!$bW:=!u6$!$f?$=Q!u1-O7S8UQ8R!t\1RO4Q8K!tF-E!t5&V!s7'G!s7&WO2S8X!$f?,8LQ8:Q8<!u3&M!#c}%!zh&!vg1!tW/Q8R!#:#%!y_/YQ!vT%ZQ8OQ8PQ8Yf0Q8QQ8Q!u#1QO4O6Q8XQ8X!s?1X!$f?/M>S8[!t]-!tq$S!#f`+!tr'!vf>8UQ8Z!t21ZO4Q8XQ!$#n&!u5-\Q!v?%]!u5$VQ8\f0Q8WQ8W!sh1W!$fB/8[!t]/!tr$N!#3H%:O1Q87!vfA!tu%Y!sX&;O1Q!}/%^O2S8_!uR:V!sm&8Y!th1YO4!w6$^f0O;Q8]Q8]!sG1]!w#1^S8`!tw/!u4$T!u4/;!w$G_!t31_O4Q8]!sC$\!uN/!~y$a!su<!uK+\!su1\O4!wL$af0O;!w=,`!tr/!#mr%!$%F&O2!u:-5wO2S8b!#mr8:!sL'!#p>'!x5%!$&6-O<f8O4S8cQ8bQ4V!uC%\!#P]0;Q!$%3&!#CL;11!#il;2~!$@_$8d!#O~:~Q6q!#Pu&8e!sE&!s/+!sN+7{Q3C!$?rS6s!#j&,6rf3Q3!%<5u!$;=B!%cP%!%U|'8f!#P#=uQ7~!$%%G!$R8C!%:1,!#JUW!%;$$!%WA$kQ3sO3S8g!$$egk!%<y08h!suax!$9n/!sr`8g!%[c9c!y#O8h!vyQy!%[7+!y/<4_!szG!u|+!s$$!$<Ap!#6]$!#jPB!#O<'7Q!#Mh$2!#j<$!#<D%4!$+O$8O2!$+O$!$;q%Q16f3f!#9H$12!$XF$S8iQ12!&`?$!$;~%6f:O2f;!st%!sw%7f8O2S8jQ2>f8Q16!#O4$!so$2=Q!$<6&!%71$!$<5P!%VSN!$,j/11!#lM$3S8kQ7<f1fIfF!#Dy%KO2S8lf3Q1{fAO1fH!$<=';fBfC!$<=/!#O^:!$qr42!$qv,4:Q8>!$qv'4:Q!$qvEE!#GE$!#Kz$<O!#LC&3S8mQ6^!#KoSEfBfA!#Ko3!#Ka$1S8nQ6bO3S8o!#Kl$!$X-+S8p!#Ox'VS8q!#l%0!t54DfAf@O4S8rO4S8sQ1d!$kQ,S8tO3S8u!#kG88mO2O2S8v!$ZJ,8w!%?t'N>S8x!t=,4i!~z$rQ8tO3O4S8yQ!sS&f!}E%4}Q11!vj&!ub$AQ1{Q8tO1S8zO2S8{O3S8|O2S8}!s[+!td%8vQ!t9-f0O4!t_'g01NbS8~Q1=!u5+O1S90Q90!$4]/!t@'u!#?w%!#T8$S91O3S9!s0$3!um'|O2Q2!t:$4g!{O%Q90O2Q8~!v{-IQ92Q8|!#>x&=!sO&1I!sO,!uc+O2S94Q94Q91Q8{!sY'1!t&'4O!$rA'1!sI%!$6I&Q9!#Pg%!$kB%!u3'Q5w!u4%5O2S96!#lp%!s}%!#le&!#lF,!s9+!%Ce$O?Q4<O!#rj$!%:]%Q9!t:$!th%91O2Q8{Q96Q23Q!#4i416!t+0!s196!sS&2!tC']!tN+P@Q16!&^e%4!$4y%!#X0%fAfA!#n9%AO2Q8zQ95Q1}!#n-/!#n$%!tE9T!#CQ+0O!%=:&2Q8tQ95!#n}9!&`X,29Q2:!$t#65wQ6DOBS97O<!$4<,;Q!$bT1;!$bT&98!$u'GCO1Q6fQ6gO<f9O4S99Q98Q4V!$t5$!#Kh&!$s]$9:!#p6%!yf$!$HL0!%hQ'Q6Ef!%hQ,f!%hP-Q6E!#o~+9<Q6h!uv$;!yq,!$9U%S9=O2S9>!t1/Q9!%1>1!s7$S9?Q9!%1@,Q9!%1A/9?!t?-@!{+0@O1f1!s?%A!tj$PQ6SQ!$q?4!wk&!#Ga33FO3S9B!#G:$9C!#qP5!#G:'!s8&{!$3I%S9D!$`~B7{Q6pO3S9E!sP1!t66u!#pi3{O3S9F!#pi$9G!t949E!s73D!$5'@2vQ9GO!$bB:!#IV@!#IJ&!$s^B7Xf3!s=,O!$M1~!$M19!&+k$mQ3|O3S9H!#E2'!sa@~Q3nQ!sS+!#sPY9H!%_110!#sP~!#sP9|!$4x29I!$4x=!%~l$S9J!#Lod!$wI,!#pF\!#Km+9K!#s'e!$`H+9L!su,!#rl?!#JE'!y^+y!{|%n!sB-~!%~r7!#Ij^Q!#4Y5!#62,1uf!$lT$9M!#pK'3Q9M!#6/-M!#6/$8kO2O2Q7dQ7f!$^W$!$^8$f6f5O2Q84!#6z&6f6Q1u!#II$O!#Ig%9!%xgM!#I$Cf0f5f1f3fKQ!$]e%J!#q&'>fHO<!#HL,A!s+$B!#HXG4!w5&!#E?-93O2S9N!#Cd-Q8}O4O3e!#E#$g01Pd!#FF%!#ko&4Q8tO3g01R8!s\$!%6O$DfAQ8t!$M$$!s/$!%6r&2>Q95Q7vO!$Lc8!#>Z%97!sX&Q7!&w2If@f@!#@:%@O2O<S9OO<Q!#=X/9:!$I[/!#[n,!#<e/A!#<e&PO2S9Q!#<e0P!#<e2!sK$RQ9P!y\/P!#<e/R!#<e,S!#<e/B!#<e+T!tU+fKO2S9U!#?8/K!tE1!sI%VfK!#?B,K!$0E$9W!tE'V!tE-X!s^&LO2S9Y!#^XA!#=x5vQ!$K?+9Z!sE4f!#;l3w!&o{%!s[+[!#=K&!s/+!sm=7{Q6nO3S9\!#>Y:!t?+iQ3NO3S9]!sPD}Q9]O3!sMDhQ9\!#=u^3[!%2UDZf3Q!$y?~!$y?>{Q!$'5%|O3S9^!#8%'_!#^?DnQ!sV+!#=s<7~Q!&>pH!#;uD!usu!$rG'9`!#]1Dn!#]1-!tDY~!$|C09!$1O;;O6!vRG!$0tD!$0Ga!$1>$47O!#bwH!$0f,!t<X7!$g_8!$L`0!#a@m>!s+$!#aFE!#>x4!$ue$9bO2S9c!#>{%0Q9b!$1T+!%zl$!$1w28!$1w'Q7!s^'8!#_Q$9d!sW-!$2,'3!&<a+4>f!#rR$!#aJ$9!$vs$>!&9<$!#a|$9e!#?~$8!$st&4D!s0$78!#aoO!#auT>!#a{183Q12!#:u%FO1!%=\$3O2f5!$MO$FO1fNfKfMf7f3!&9j%9f:f<f@fHO!#@B$@i2[2z!$LQ$[i2\2H!s2%\!#@lTS9fO6O6!#@m%9NQ8yO3eQ8ug01SW!xQ$!#@m$tQ8rO5!$hS18s!#a=/!%T<$9gO1S9hQ6<O3S9iO3Q8tO3S9jQ!$h1$8sQ9iQ8tQ!'EA-8rO2S9kQ1TQ4LQ8p!$h#+S9l!$K8+@O1Q9lQ9fQ9kQ!&:r$!#aa&9m!$P,'8sO2S9nQ!&:Q-8rO4S9o!$P2%8I!$P2-]2C!t;%]!$P2%Q85Q!$24+9Q!$-J$5AQ!$-Y-!%nu089!%gW$9p!s7'!%iS%9qO!$-Y;8I!sl3D!s[&r!s7'H!s7&s!$,A-Q5R!$,<-9p!sh-6!sW&t!s7'8!s7&uO!#}k0!%hl09r!sj-A!sY&v!s7'C!s7&wO2S9xf0Q9sQ9s!#{:/9s!%lb0!$,7,9q!t&-!%qN%9y!s7'!%u#%9zO!#}M?<Q5fQ9x!tB1xO4Q9s!t+-E!ss&{!s7'G!s7&|O2S9}!%l60!$+u,9t!#|l+!%tR$!vH=xQ2<!#^x+fBO2S9~Q!v:$:0Q5XQ9vQ9~f0Q9wQ9w!u#1wO4O6Q9}Q9}!s?1}!v\/l!$+p19y!#~Z,13!vGF:0!t,0:0O4Q9}!u/0!#G-$:1Q!v:$:2!u0${Q:1f0Q9|Q9|!to1|!%l48!tr,u!|G$7Q!$0X7!va1:0Q2<Q9~!sX$!$0\,:!t`$4!$&K<!sm$9~!th1~O4Q9wQ:3f0O;Q:2Q:2!us12!$+p/T9S:5Q!$+p19z!tZ$;Q!$0rF!w$%4!t314O4Q:2Q2<Q:!#3I$F!uN-6!$+p>!uK$:1!su11O4Q9|Q:6!$+p/!u/-;O2Q!$'eO!#=[5!#L,44Y!#Ip:vQ3MO3S:7!#Ih3!%mA67Y!#I'stQ!$&<>7AQ!&g,H!$hDf!#ZtFmQ3sO3!$T]0!#^6B!%-&C!#^X-b!vsO!$o|B!u',yO3S:8!u-0O7Q6x!#\mk!#E,&B!$Oi?!#DM12!$OF+5!s9'!#DL$:!&OM%5Q2>f!%=A$!$#8$4f6!%q0$Q8!'fa&!'J1&<f<Q12Q9ef6O2O2f=!$j?k!$O92!#6o'A!#6o%!~y$l!s8&!#FV$!sF'fHO2Q7>f1fFf3fH!s<'!$#+&DfE!$jeG!$#&@5A!$#&-5AQ!#|z19iQ1dQ8tQ9n!$hs06_!#|?,::!#Br%!#C9$!sH'!sj&8o!sj$p!$O-0S:;!#CO0!s6%!tH+6<Q1UQ9h!tN&!#^H&S:<O2S:=O3Q::!$g^+6=Q:=O3S:!%<C&6?!'^L'Q9gO2S:?!#\2+!#_1%O2S:@O2S:A!%m6J6AQ:=Q:A!'YxJ9hQ:!%mlJ9gQ9g!#z\&gO2O<Q:<Q:@!#x@I!#a969O!'Xe$!#`_K9QQ9SQ!#_<,!'Vs$4O2S:BO!%jy0:!&#\1!s7$S:CQ:!&bL-:!&#_/:CQ!%ji1!#g{$!t<+6fLfJO2S:D!t<3D!t<3DO2S:EQ:!&bK-:!#xy/:E!t<316fMfK!s7%!tB+{fG!#e:$!#Qq-!s;'!tA/!s;'S:F!s2'!tI,!s7%!tM0F!tM4{fH!s|%!#c;&Q!tF1!s6$!tA-fQO2S:GfQ!#c8,Q!t20G!t22fRO!'WAA!s%&!#=g2!xb%!'VA'rO1S:HO1S:IO1S:!wZ$K!sR'!'P-0:HO2S:LO3S:M!sH'e!#y1$:NO3S:O!#?':!sn':KO3S:!s=':L!sF'd!#d='S:Q!si9!tP%IO2S:R!#c:+3;!#dr+:S!s[&!s/>!sv+!sk,z!'I3/:T!sY'!s/>!t7O!'G`+!'JM&3DQ2hO!#f{,:!$o2&:U!wt<:J!zO%V!st-g!si-W!si'W!tsN!uQ5!u,6tQ2i!t7-X!sY'X!sY@!wg'!sb%!sd+Y!sd'!s/>X!s/F!snX!xk,K!xt3!{7,sQ:!'Eo0S:!#kP3!wL+:RQ!'Z2-:!#l'&!s/,Z!s/4[!st4!zI-2}!st-\!sb3!u78:!'Ek+S:]!sY'U!tX4]!s/4[!sS4!sJ>!sn=!xo,!'Ro'!#ml,3<!vj-!sa'\!sj<!{G0f!uP-^!sY'!s/=!v=6!#4V-!tr4!'Ox3S:_!sq4!#4[66p!s[0`!tW'!s/+!sm'!~85!sJ+!t{?s!u+33DQ2oO3O3S:a!vm5!sqT!uw'!s/&h!$32%!t/%b!wv6`!uF<!|bA:aO3S:c!xn<!w,A!s/&tQ37!wm0!um?!u5%!sM;:c!w{+d!tQQ2l!tQ0S:e!u9R3!u9L!sZ&!wwA!zy-!vz2!#6'i!snl!#<,W!v}+!wn+!z06VQ:Q!wV+f!sN'f!s{=!sJ5!tk5!sn>^!sJ=^Q!'O|~!'O|~!'O|q!#~9CVQ11f;O2!#~;$Y!#~62!s1&!sL$:O2f;!$=?-!#~O~!#~O9!%&R'!#~>F!%'#+:gO!%1`_!&uA1!#~I~!#~I7!#[^%~!$`s$:h!u{ImQ3nQ!sS+!uxZ:h!ux1!$#oF!$#%':i!vM~!vM=!$<w%!'M8'w!#H{$jQ3iO3S:!%j$Iy!v]$!%j$a:!%j$1!'LS~!'LS<!v0&6W!'Hm,!'X/$:lO3S:m!v0H:j!v0$m!v0bm!ygN!tA%!sS+!vZu!$0%B:l!$0%I9a!soH!u@Pv!#ix_!$FN$!#60,!sr^!%[1$3|!srg!#3X$!tfi!$3z$!sri!#5@%!'JVJ!#m=D!&&>-!u;@k!|f$8!y1'8!s$;!$2vo?i2^5__x1!#d@$^i2_!s5$!$_|$_Q!#]`D!#^~,!+7='f0!+6p$!#^s%6!#^s$!$33/!#`x%6!$m[%:n!sb+2Q:n!#b4-n!sd%!#mr%!$4Q1<f:O2S:o!sd+4Q:o!sd/o!tJ&!'H<79f<O2S:p!sd+=Q:p!sd/p!#`},!&fb$3S:q!sq-!'Ij'=!'Ij+4@Q!sJ02!sJ,!+?&'2A!sJ'4EQ2>f=!+<&$2Q4F!s0&f<f?O!#pN&!sE$!s6+!+;j$:rQ:r!ti,6f>f?!'H,_!#pvZ!'HE5!s+$^!s+$_f0f9f;f=!$5j$LO1fTfQfSf7f5!$5l'!'HX'fBfFfNfOfPO!%A$$@i2`2z9!s2$`i2a2H!s2%ai2b2z!&LO$bi2c2H!s2%ci2d2z7!s2$di2e2H!s2%e!s+$[!s+$!$6ZUQ:>!%BN%6Z!#pt,!&L/&6\f0O!%YL/!#q:$6`Q6aQ6cQ!&Ih0!&-R2!%'E=!#Mv139Q7z!#Qf33!#ev%!#~G<!s+&!&B|%2Q4[!#I[$!&ltK!#<>O5|!#5BA!&,6$!#?&D7@Q!&A\H!$#0E!&=$+!&:#&!#6HQ!#{s%S:s!wk4<Q2=f!&#d&2!'=['f4Q!#{Y14!~]%7fQ4d!#{/9!|}7!#zi%S:tf0Q6RQ6Qf1fI!#z4&2f3f4!&UC/!$XL86Q1UQ8n!#x_$Q!&es&O2!$<-+!#yo+:!&U:$TY!s6$hQ6<Q:<!$5G$kQ9mO6Q9nQ9oO6Q9jg01U=S:u!$>P5!#z2$6;f0Q8p!$>E':v!#yt1vQ1j!&hi+Q8t!#5@$7vQ95O2!&8N4Q!&8I$!#vh'!#v~'!#vm59;Q!$n%'9>Q9@Q!$l^$!#vy/UQ9XQ!$U|C!}C22}Q7|!#\'92fQ2k!sB=32!sB;!%_$'h!t'$!sMC!$mt+vQ!+-'&!t_<!s/%iQ:7!sM=zQ6o!siD!&Pe'vQ7V!tC/!$m2Us!$V;D!#WQ&7!sC-!%{7$!#4hr!$S'Ck!#J$2!%^Pt9!%2bE!$W>G!sl@9^!#N@0!#TT_!$mB<7~Q!'m0H!$U>~!$U>$7Q!'mtN!$U>D!$m1,8hO8S:w!#Hww!%71J!$6_+0!$6_+7!#HD0!$Tu'2!$Tu+Q12Q9b!#H3:f4!#F~'8!%81'f:Q!$Tw%!%_D&Q9e!%_E$2!%7,$!#E~%!s9+9!&LK}!%7B32f!$o9%9Wf7!$T9+KfM!#EI,!$T7&JOA!#<#,!#DO\!#;]1!$QQ3!x4$]f0O1i2f1si2g1ln200112f!&>G$12g!s'$!sV$fQ7H!#=-,7lQ4H!%[K%:xO6Q7j!%{{+!%z0':y!$U'17iQ7hO3f6O3Q!#=6$!s8$f6!#<n%!%xx$6;f0!&#?$!%xb76;Q7n!sF/j!s9$o!$=6&7qQ!'7i'!#=@7!%vy$7s!'7O+5o!%vB57tQ!%uBd!#:K+{Q!%KU'S:z!sE4!&dH4vQ9F!#</>!+@6,7T!sM3!t0+!t96}Q9B!s{;!tU-!%vV4:z!#<?C!%u$r7[Q!#jF[!+&R$!#Y~+6u!#9I]!&5_=xQ!&52_7_!#:K=6y!t$G!%NUf!%$7,!#900!&4]kB!%qOG!&4f+0!$e]+8i!$Gu$Q2<Q7bQ73!s1&e!#8L$!&3k/!&Nt'!%I8$f7!~w$77Q8j!#8<u!%pw87`f3f5fG!&w\$?O1f!&3z-9!%HAI!%py9lQ!#6q&:y!#8$$!vy$Y!&O5&!#7i;1!%Eh355!#[;$!%H#-!&2w&:O1Q1>!&3U$S:!'`+>!'^a$!%HH2:f8O2O1Q:!'`+&!s+$eQ51g01U`Q!'_F-Q!'[y%7!#9#+>Q50f;O2Q4eO3Q6d!s5$!sN&!%>l%3Q!'a{$O!$LX&3O1Q2GO2S:|!%>l83!sL+!z2%!'s&&!'bk&~!s,%!%$|G;f;!%$|%;!&xQ%1O4Q:|Q4V!'s&$!%?T&!'^%$5sQ!'Gc':sQ:tf0Q7wQ7uf1!%rq$8!#SA7!'ic%!xr1!&cR'Wi2h2Hk!s2$h!to$hi2i1k!s1$iO5i2j2H!&UD$ji2k2HN!s2$ki2l2H!,4W$li2m2Hd!s2$!+|M$0i2n4sofs!s4$ni2o4d!s4'oi2p1!sk%pi2q3src!s3$qi2r3dst!s3$ro").
Qed.

Lemma av8_blit' : forall dst src N dofs sofs n, 0 <= dofs -> 0 <= n -> dofs + n <= N -> N <= arr_len dst ->
  firstn (Z.to_nat dofs) (av8 dst N) ++ map (Z_to_bv 8) (arr_slice src sofs n) ++ skipn (Z.to_nat dofs + Z.to_nat n) (av8 dst N)
  = av8 (arr_blit dst dofs src sofs n) N.
Proof. intros. rewrite av8_blit by assumption. rewrite Z2Nat.inj_add by lia. reflexivity. Qed.

Lemma u8arr_join3z : forall m A (b1 b2 b3 : list byte) (k n : Z), 0 <= k -> 0 <= n -> length b1 = Z.to_nat k ->
  u8arr usegs m A b1 -> rw_cells usegs m (A + k) [CB (Z.to_nat n) b2] -> u8arr usegs m (A + k + n) b3 ->
  u8arr usegs m A (b1 ++ b2 ++ b3).
Proof.
  intros m A b1 b2 b3 k n Hk Hn L1 H1 H2 H3. apply (u8arr_join3k m A b1 b2 b3 (Z.to_nat k) (Z.to_nat n) L1 H1).
  - rewrite Z2Nat.id by lia. exact H2.
  - rewrite !Z2Nat.id by lia. exact H3.
Qed.

Ltac shl_norm :=
  rewrite ?Z.shiftl_mul_pow2 by lia;
  change (2 ^ 1) with 2; change (2 ^ 2) with 4; change (2 ^ 3) with 8.

Ltac strip32 :=
  repeat match goal with
  | |- context [bv_swrap 32 ?z] => rewrite (Z_dkit.bv_swrap32_id z) by lia
  | |- context [sx32 (Z_to_bv 64 ?v)] => rewrite (Z_dkit.sx32_wz v) by lia
  | |- context [zx32 (Z_to_bv 64 ?v)] => rewrite (Z_dkit.zx32_wz v) by lia
  end.
Ltac zs2 := zstep; strip32.

Ltac zsb := zstep; cbv beta.

Ltac reg_as e e' := replace (Z_to_bv 64 e) with (Z_to_bv 64 e') in * by (f_equal; lia).

Lemma bv_eqb_wz : forall a b, - 2^63 <= a < 2^63 -> - 2^63 <= b < 2^63 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. destruct (Z.eqb_spec a b) as [->|NE]; [apply Z.eqb_refl|].
  apply Z.eqb_neq. intros E. apply NE. apply bv_eq in E. rewrite <- (Z_dkit.signed_wz a Ha), <- (Z_dkit.signed_wz b Hb), E. reflexivity.
Qed.

Ltac br_cases_s K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; rewrite ?bv_eqb_wz in K by lia; bool2prop K
  end.
