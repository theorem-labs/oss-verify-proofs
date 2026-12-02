(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZGp_drep ZGp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface ZA_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZAp_trkit () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9Morphisms:forall_defC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C46Stdlib5Lists4List:firstn_nilC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6shiftrK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2eq01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell03I47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells=cell_at_splitI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells<cells_wf_appC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells?cells_bytes_appC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le2C47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnK47Corelib4Init9Datatypes6option01C47Corelib4Init9Datatypes6lengthC47Corelib4Init3Nat3subc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit9le2_bytesC46Stdlib5Lists4List7skipn_0C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib5Arith8PeanoNat3Nat8sub_diagC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5CellsBcells_bytes_lengthI47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List:skipn_all2C46Stdlib5Lists4List9skipn_appC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le2C46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@bytes_at_ov_readC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega:ZMicromega;ZArithProof01C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05C56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions@Z_to_bv_unsignedI47Corelib7Numbers7BinNums1N00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit6Z8_eqmC35stdpp7tactics<f_equal_helpC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview<map_zseq_nthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface4parrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface<arr_get_fillC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview3av8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview9av8_writec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit6le1_Z8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z7div_posK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit:shr8_smallC56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitions:bv_modulusC45stdpp9bitvector;definitions=Z_to_bv_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7mod_modC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface9wrap8_modC56Stdlib6ZArith6BinInt1Z9mod_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:wrap16_modC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litI47Corelib4Init5Logic5False00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit3c2sC47Corelib4Init9Datatypes8list_indK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit4u16sC47Corelib4Init3Nat3mulC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib6ZArith4Znat5Nat2Z8inj_succC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit6u16arrc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit6c2s_wfc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit9c2s_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit;u16s_lengthc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit8c2s_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview3ctwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4zseqc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit5ctw_zC46Stdlib5Lists4List:length_mapC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview;zseq_lengthC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview?even_div2_casesC56Stdlib6ZArith6BinInt1Z4evenC56Stdlib6ZArith6BinInt1Z3ltbC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_inbC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C47Corelib4Init5Logic3iffC47Corelib7Program6Basics4implC46Stdlib4Bool4Bool=andb_true_iffC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@subrelation_reflC47Corelib7Classes9Morphisms5flip2C47Corelib7Classes9MorphismsFsubrelation_respectfulC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsBsubrelation_properC47Corelib7Classes>Morphisms_Prop@and_iff_morphismC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C47Corelib4Init5Logic6eq_symC46Stdlib4Bool4Bool>andb_false_iffC47Corelib7Classes>Morphisms_Prop?or_iff_morphismC56Stdlib6ZArith6BinInt1Z6leb_gtC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview<list_ext_nthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4avctC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8arr_fillC47Corelib5Lists7ListDef3mapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z6inj_ltK47Corelib4Init9Datatypes4bool02C47Corelib7Classes9MorphismsIiff_flip_impl_subrelationC47Corelib7Classes?RelationClasses=iff_ReflexiveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface<arr_fill_natC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z8eqb_specC56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z8eqb_reflC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_dkit9signed_wzC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3accC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega:ZMicromega;ZArithProof03C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow5sh_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow2z8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit6shz_orC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sig00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit6shz_rdC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List=Forall_forallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;af_acc_litsC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow7acc_subc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit7shz_accC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr9u8ro_readC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8ACC_LITSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=af_acc_static".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma le2_bytes : forall v : word, le2 v = [Z_to_bv 8 (bv_unsigned v); Z_to_bv 8 (Z.shiftr (bv_unsigned v) 8)].
Proof. intros. reflexivity. Qed.

Lemma rw_cells_read_c2_b0 : forall m A cs k v a,
  rw_cells bsegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (bv_unsigned v)].
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C2 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read bsegs m A _ k 1 Hb).
  2:{ rewrite !length_app, length_le2, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite le2_bytes. reflexivity.
Qed.

Lemma rw_cells_read_c2_b1 : forall m A cs k v a,
  rw_cells bsegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k + 1) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (Z.shiftr (bv_unsigned v) 8)].
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C2 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  replace (A + Z.of_nat k + 1) with (A + Z.of_nat (k + 1)) by lia.
  rewrite (bytes_at_ov_read bsegs m A _ (k + 1) 1 Hb).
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
  u8arr bsegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> bv_unsigned w mod 2^8 = v mod 2^8 ->
  u8arr bsegs (write_to_mem m (wa (A + i)) (le1 w)) A (av8 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite (le1_Z8 w v E). apply (av8_write bsegs m A a n i _ v ARR Hi Hn eq_refl).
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
  pose proof (u8arr_store_ok bsegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av8_write_le1 m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(RNG)) as ARR';
      replace (A + idx) with E in ARR' by lia;
      let LN := fresh "LPB" in pose proof (av8_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNP" in pose proof (arr_len_set a idx v) as LA;
      let TG := fresh "zhTG" in try (assert (TG : ztgtA A n E 1) by (unfold ztgtA; lia));
      clear ARR; store_done; rename ARR' into ARR; try clear TG
  end.

Ltac ct_store_fc ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (avct fc dl n) (2 * idx) (wa (A + 2 * (2 * idx))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_fc bsegs m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength (arr_set fc idx v) dl n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set fc idx v) as LA;
      let TG := fresh "zhTG" in try (assert (TG : ztgtA A (4 * n) E 2) by (unfold ztgtA; lia));
      clear ARR; store_done; rename ARR' into ARR; try clear TG
  end.
Ltac ct_store_dl ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (avct fc dl n) (2 * idx + 1) (wa (A + 2 * (2 * idx + 1))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_dl bsegs m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx + 1)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength fc (arr_set dl idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set dl idx v) as LA;
      let TG := fresh "zhTG" in try (assert (TG : ztgtA A (4 * n) E 2) by (unfold ztgtA; lia));
      clear ARR; store_done; rename ARR' into ARR; try clear TG
  end.

Ltac arr_len_syn :=
  repeat match goal with
  | |- context [arr_len (arr_set ?a ?i ?v)] => rewrite (arr_len_set a i v)
  | |- context [arr_len (arr_fill ?a ?o ?n ?v)] => rewrite (arr_len_fill a o n v)
  | |- context [arr_len (arr_blit ?d ?o ?s ?so ?n)] => rewrite (arr_len_blit _ _ _ _ _ : arr_len (arr_blit d o s so n) = _)
  end.

Ltac close_lens_with LENS U :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; U; dsred;
  first [ solve [ arr_len_syn; assumption ] | rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; assumption ].

Fixpoint c2s (ws : list word) : list cell := match ws with [] => [] | w :: r => C2 w :: c2s r end.

Lemma c2s_wf : forall ws, cells_wf (c2s ws).
Proof. induction ws as [|w r IH]; cbn [c2s cells_wf cell_wf]; [exact I| split; [exact I| exact IH]]. Qed.
Lemma c2s_bytes : forall ws, cells_bytes (c2s ws) = u16s ws.
Proof. induction ws as [|w r IH]; cbn [c2s cells_bytes cbytes u16s]; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma c2s_size : forall ws, cells_size (c2s ws) = (2 * length ws)%nat.
Proof. induction ws as [|w r IH]; cbn [c2s cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.

Lemma u16arr_to_cells : forall m A ws, u16arr bsegs m A ws -> rw_cells bsegs m A (c2s ws).
Proof.
  intros m A ws [Hb Hw]. split; [split|].
  - apply c2s_wf.
  - rewrite c2s_bytes. exact Hb.
  - rewrite c2s_size, <- u16s_length. exact Hw.
Qed.
Lemma u16arr_of_cells : forall m A ws, rw_cells bsegs m A (c2s ws) -> u16arr bsegs m A ws.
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

Ltac mv_group LEM H MUx :=
  lazymatch type of MUx with
  | munch ?W ?ma ?mb => apply (LEM _ ma mb _ _ W) in H; [ | exact MUx | cbn [disjoint_from]; slia ]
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

Ltac shl_norm :=
  rewrite ?Z.shiftl_mul_pow2 by lia;
  change (2 ^ 1) with 2; change (2 ^ 2) with 4; change (2 ^ 3) with 8.

Ltac strip32 :=
  repeat match goal with
  | |- context [bv_swrap 32 ?z] => rewrite (ZGp_dkit.bv_swrap32_id z) by lia
  | |- context [sx32 (Z_to_bv 64 ?v)] => rewrite (ZGp_dkit.sx32_wz v) by lia
  | |- context [zx32 (Z_to_bv 64 ?v)] => rewrite (ZGp_dkit.zx32_wz v) by lia
  end.
Ltac zs2 := zstep; strip32.

Ltac zsb := zstep; cbv beta.

Ltac reg_as e e' := replace (Z_to_bv 64 e) with (Z_to_bv 64 e') in * by (f_equal; lia).

Lemma bv_eqb_wz : forall a b, - 2^63 <= a < 2^63 -> - 2^63 <= b < 2^63 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. destruct (Z.eqb_spec a b) as [->|NE]; [apply Z.eqb_refl|].
  apply Z.eqb_neq. intros E. apply NE. apply bv_eq in E. rewrite <- (ZGp_dkit.signed_wz a Ha), <- (ZGp_dkit.signed_wz b Hb), E. reflexivity.
Qed.

Ltac br_cases_s K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; rewrite ?bv_eqb_wz in K by lia; bool2prop K
  end.

Tactic Notation "callx" uconstr(SPEC) "drop" ne_hyp_list(HS) :=
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ ?m _) => eapply evt_cut; [ eapply SPEC | clear HS; post_call segs m ]
  end.

Definition shz_or (RT : rt_sig) (Σ : rts RT) (p n : Z) : Prop :=
  forall (m : mem) (E : Z) (a : word), ART RT Σ m -> p <= E < p + n -> a = wz (Z.shiftr E 3 + SHB) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 0].

Lemma shz_acc : forall (m : mem) p n E, acc bsegs m p n -> 0 <= p -> p mod 8 = 0 -> n mod 8 = 0 -> p <= E < p + n -> bytes_at bsegs m (shad E) [z8].
Proof.
  intros m p n E ACC P0 P8 N8 HE.
  assert (G0 : p <= E / 8 * 8 + 7 < p + n) by (Z.div_mod_to_equations; lia).
  destruct (ACC (E / 8 * 8 + 7 - p) ltac:(lia)) as (b & HB & OK).
  replace (p + (E / 8 * 8 + 7 - p)) with (E / 8 * 8 + 7) in HB, OK by lia.
  replace (shad (E / 8 * 8 + 7)) with (shad E) in HB by (unfold shad; Z.div_mod_to_equations; lia).
  assert (Eb : b = z8).
  { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H3 & H4)]; [exact H0|].
    replace ((E / 8 * 8 + 7) mod 8) with 7 in H4 by (Z.div_mod_to_equations; lia). lia. }
  subst b. exact HB.
Qed.

Lemma shz_or_sub : forall RT (Σ : rts RT) p n p' n', shz_or RT Σ p n -> p <= p' -> p' + n' <= p + n -> shz_or RT Σ p' n'.
Proof. intros RT Σ p n p' n' H H1 H2 m E a HA H3 Ha. exact (H m E a HA ltac:(lia) Ha). Qed.

Section ShzOr.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma shz_or_live : forall Σ p n, (forall m, ART RT Σ m -> In (p, n) (rt_live RT Σ)) -> p mod 8 = 0 -> n mod 8 = 0 -> shz_or RT Σ p n.
Proof using AF.
  intros Σ p n HIN Hp Hn m E a HA HE ->. exact (shz_rd RT AF Σ m p n E _ HA (HIN m HA) Hp Hn HE eq_refl).
Qed.

Lemma shz_or_lits : forall Σ p n n8, In (p, n) ACC_LITS -> 0 <= p -> p mod 8 = 0 -> n8 mod 8 = 0 -> 0 <= n8 <= n -> shz_or RT Σ p n8.
Proof using AF.
  intros Σ p n n8 HIN P0 P8 N8 Hn m E a HA HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (proj1 (List.Forall_forall _ _) (af_acc_lits RT AF Σ m HA) _ HIN) as ACC. cbn [fst snd] in ACC.
  apply (u8ro_read bsegs m (shad E) [z8] 0 z8); [| reflexivity| lia| unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; lia].
  exact (shz_acc m p n8 E (acc_sub bsegs m p n p n8 ACC ltac:(lia) ltac:(lia)) P0 P8 N8 HE).
Qed.

Lemma shz_or_static : forall Σ p n, 0 <= p -> p mod 8 = 0 -> n mod 8 = 0 ->
  (forall i, 0 <= i < n -> client_static (p + i) /\ ~ (0xc3c10 <= p + i < 0xc4d50)) -> shz_or RT Σ p n.
Proof using AF.
  intros Σ p n P0 P8 N8 CS m E a HA HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_acc_static RT AF Σ m p n HA P0 CS) as ACC.
  apply (u8ro_read bsegs m (shad E) [z8] 0 z8); [| reflexivity| lia| unfold wa, shad; rewrite Z.shiftr_div_pow2 by lia; f_equal; change (2 ^ 3) with 8; lia].
  exact (shz_acc m p n E ACC P0 P8 N8 HE).
Qed.
End ShzOr.

Ltac solve_load_shzo_with sc :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | OR : shz_or ?RT ?Σ ?T ?n, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m |- _ =>
          rewrite (OR m E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) ltac:(sc) eq_refl)
      | OR : shz_or ?RT ?Σ ?T ?n, HA : ART ?RT ?Σ m |- _ =>
          rewrite (OR m E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA ltac:(sc) eq_refl)
      end; fold_lit_load; load_post
  end.
Ltac solve_load_shzo :=
  first
  [ solve_load_shz_rng
  | solve_load_shzo_with ltac:(solve [ trg_prune_mem; lia ])
  | solve_load_shz
  | solve_load_shzo_with ltac:(lia) ].

Ltac gsep1 := first [ exact I | solve [ trg_prune; first [ zsepA | lia ] ] | zsepA | lia ].
Ltac gsepF := first [ exact I
                    | solve [ trg_prune_nm; repeat (match goal with |- _ /\ _ => split end); first [ exact I | zsepA | lia ] ]
                    | solve [ repeat (match goal with |- _ /\ _ => split end); gsep1 ]
                    | slia ].
Ltac tr_groupsF MUf :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ?sg ma ?L ?s |- _ => apply (dsA_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dsBi ?I ?sg ma ?L ?s |- _ => apply (dsBi_munch I sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dsD ?sg ma ?L ?s |- _ => apply (dsD_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dwin ?sg ma ?L ?s |- _ => apply (dwin_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dprev ?sg ma ?L ?s |- _ => apply (dprev_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dhead ?sg ma ?L ?s |- _ => apply (dhead_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dpend ?sg ma ?L ?s |- _ => apply (dpend_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dzs ?I ?sg ma ?L ?c |- _ => apply (dzs_munch I sg ma mb L W c) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dzq ?I ?sg ma ?L ?z |- _ => apply (dzq_munch I sg ma mb L W z) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      end
  end.
Ltac tr_groupsA MUf ::= tr_groupsF MUf.
