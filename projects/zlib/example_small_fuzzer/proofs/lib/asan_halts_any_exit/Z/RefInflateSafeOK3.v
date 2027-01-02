(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeOK3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 792 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeD.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeD.InftreesCoverage.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItTable.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItProof.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS11.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_CODELENS1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_CODELENS11.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeR.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeF3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeOK2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeOK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeTY2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeOK3 () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5ItCtx00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4ItSt00I47Corelib4Init9Datatypes4bool00I47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_workC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_symK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees8it_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4x_tyK47Corelib4Init9Datatypes4prod01K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees8it_extraC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_baseK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01I47Corelib4Init5Logic2eq00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7t_countC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5x_maxK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees4ItSt01C47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees<it_incr_backC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_huffC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_lensC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees:x_lens_ofsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_currC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_dropC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_lowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6t_usedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5shl32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9code_packC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_tblC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_rootC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6x_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees=it_not_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees@it_subtable_currK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5t_minK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees6ItStep01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7x_tableK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre:count_specI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre3CNTC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs1WC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel7it_safeK47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath9MAXL_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4MAXLC56Stdlib6ZArith6BinInt1Z2ltC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefInflateSafeOK3@RefInflateSafeIT2T15room2C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeD@InftreesCoverage7it_roomC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefInflateSafeOK3@RefInflateSafeIT2T13NZCC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs2NZC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel:itm_rejectC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees=it_left_checkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel:it_sort_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel8itm_offsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel8itm_usedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel8itm_rootC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel7itm_minC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel:it_loop_okC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel7itm_ctxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel7itm_st0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel8itm_workC47Corelib4Init5Logic6eq_symC47Corelib4Init9Datatypes?andb_true_introK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z6leb_leC46Stdlib9micromega;ZifyClasses7rew_iffI47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes6lengthK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4MINLI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4LEFTK47Corelib4Init9Datatypes6option01C47Corelib4Init9Datatypes3orbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees<codetype_eqbK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8codetype01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath9LEFT_signC47Corelib4Init5Logic3iffC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs2TMC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega5Tauto8GFormula09K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4bool02C46Stdlib4Bool4Bool=orb_false_iffC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre9offs_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre3OFSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs3OFFC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath9MINL_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4ROOTC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula0:K46Stdlib9micromega5Tauto4kind02K46Stdlib9micromega5Tauto8GFormula02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItSim2:ROOT_rangeC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefInflateSafeOK3@RefInflateSafeIT2T14Hty'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath:root_rangeC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefInflateSafeOK3@RefInflateSafeIT2T19root_roomK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees5ItCtx01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs6applywC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs;sort_writesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItSim21XC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath6NZ_posC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefInflateSafeOK3@RefInflateSafeIT2T17loop_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath7lay_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs6islongC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4noffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4currC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4usedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs6len_atC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs3PfxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs2GRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs2hfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4dropC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs3lowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItSim13REMC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs4wsymC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath8len_at_0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs3revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs7rank_atC47Corelib4Init5Logic<eq_rew_r_depC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs9lens_listC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs5wl_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7ItTable5ty_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre2HWC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre2HLC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre3HllI47Corelib5Lists7ListDef6Forall00K46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath>OFF_below_MINLC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItSort;sorted_workC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItSort8NZ_le_NCC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs2NCC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefInflateSafeOK3@RefInflateSafeIT2T16NC_ll'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItSim23StMC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs3layC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItMath5lay_0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ItDefs8fails_atC56Stdlib6ZArith4Znat5Z2Nat2idC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ItGen:shl32_pow2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees7it_sortC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre9sort_specC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefInflateSafeOK3@RefInflateSafeIT2T17sort_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre?left_check_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees;it_find_minC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre=find_min_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8Inftrees;it_find_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z8ItSimPre=find_max_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;ItableModel7itm_max".

Module RefInflateSafeT1spec.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeD.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeD.InftreesCoverage.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItTable.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition IT_SAFE_INTRO : Prop :=
  forall (ty : codetype) (lens : arr) (lens_ofs codes : Z) (tbl : arr) (table bits : Z) (work : arr),
    0 <= codes <= 288 -> codes <= arr_len work -> arr_len work <= 65536 ->
    0 <= lens_ofs -> lens_ofs + codes <= arr_len lens ->
    (forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens i <= 15) ->
    ty_ok ty (lens_list lens lens_ofs codes) bits ->
    1 <= bits <= 15 -> 0 <= table -> table + it_room ty <= arr_len tbl ->
    it_safe ty lens lens_ofs codes tbl table bits work = true.
End RefInflateSafeT1spec.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeOK3.RefInflateSafeT1spec.

Module RefInflateSafeIT.



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeD.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeD.InftreesCoverage.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItMath.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSort.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSimPre.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSim1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSim2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItCover.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItTable.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeOK3.RefInflateSafeT1spec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Local Ltac bsplit := repeat (apply andb_true_intro; split).
Local Ltac blia := first [apply Z.leb_le | apply Z.ltb_lt | apply Z.eqb_eq]; lia.


Lemma it_step_min : forall x st,
  match it_step x st with ItCont s' | ItBreak s' | ItFail s' => t_min s' end = shl32 1 (t_curr st).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInflateSafeOK3 ()) [] "p%1p%2p%3p'2g0000g001Hg002_S10g003?S11g003_S12Q12O2S13g004=S14g004ZS15g0057S16Q12g006MS17f0O1g007dS18f0O1O3S19g009:S1:g009XS1;O1O2g00:=g00;VS1<f1O1O1S1=O2g00<kS1>Q12Q12g00=KS1?Q19O4Q10Q13g00=iQ1=Q19O2Q1>Q12Q12g00>FS1@g00?ZQ1<f1O1Q17f0O1g00A3S1AQ19Q1=O2S1BO3O1g00APQ1<f1O1Q17f0O1Q1BO3O4Q1>Q12Q12Q1:g00BhS1CQ1CQ1CQ1CQ1Cg00CMQ1;O1O1O1O1O1O1O1Q1?O4n0100000020000n0100000020001Q13Q11Q12Q12g00D2S1DQ12g00DLS1EQ12Q11Q12Q12Q1Ef0Q10Q1Eg00EeS1Fg00FCS1Gg00F`S1HQ1AQ16Q12g00H5S1If4O1g00IMS1Jf4O1O3Q1:Q1;O1O2O1S1KQ1?O2S1LQ1GQ1Jf4O1g00JcS1Mf5O1O2S1NO2g00L9S1Og00MRS1PQ10Q12g00NiS1QQ1Gg00OGS1Rg00PdS1Sf4O1Q1Jf4O1O2S1TQ1?O2O1Q15g00R;S1UQ1Sf4O1Q1AQ1TQ1:Q1;O1O2O2Q1TO2Q1?n0100000020000S1Vg00RYS1WQ15Q18f4O1Q1:Q1;O1O2O1S1XQ10Q12Q1FQ1LQ1QQ1NO1O2Q16Q12g00SnS1Yf5O1Q15g00UES1Zf5O1Q16Q12Q17f4O1Q1XO3O2O3Q1Jf4O1n0100000020000S1[g00V`S1\f4O1g00X7S1]f4O1g00YNS1^f4O1g00ZeS1_f4O1g00\;S1`f4O1g00]RS1aQ1:Q1;O1Q1]f4O1O2S1bg00^fS1cQ12Q1If4O1Q1Jf4O1Q1KO4S1dg00`<S1eg00aTS1ff1Q1@Q1AQ1Jf4O1Q1^f4O1O2S1gO1f0O3Q1aQ1:Q1;O1Q1gO2Q1Sf4O1Q1^f4O1Q1\f4O1Q1bg00c2S1hf4O1O7S1iQ17f4O1O<S1jO1Q10Q1EQ1FQ14g00dHS1kf5O1Q1[O2Q1QQ1GQ1UQ1Vg00e_S1lf5O1O2S1mQ1_Q1jO1S1nO2O1O2Q10Q1Eg00g6S1oQ1<f5O1Q1WQ15Q1`Q1jO1g00hTS1pQ1:Q1;O1g00i4S1qQ1dQ1[Q10Q12Q1GQ1^Q1jO1S1rQ1?O2Q1kf5O1Q1rn0100000020001S1sQ1Mf5O1O4S1tO2O2O1S1uO2g00jUS1vQ1PQ1VQ1XQ1[Q15Q1\Q1jO1g00knS1wQ1jO1S1xO2S1yQ1tQ1sQ1nQ1uQ1xQ1dQ1iQ17Q1jO1O<S1zO1g00mDS1{Q1PQ1VQ1XQ1[Q1yQ1tQ1sQ1mQ1uQ1wQ1zO1Q1dQ1cQ12Q1iQ15g00n]S1|f5O1Q1mO2Q1fQ1tQ1kf5O1Q1AQ1yQ1|f5O1O2O3O4Q17Q1zO1O<O1n0100000020101Q1{Q1jO1n0100000020101i203brkn0112000020101i211xi227here_opi238here_valn2001121000121122123Q1wf0O1Q1wf0O1Q1wf0O1i242s'n011210003101241012410124Q1aQ1:Q1;O1Q1]f2O1O2O3f0Q12Q12Q1FQ1GQ1HQ1AQ16Q12Q1If5O1Q1Jf5O1O3Q1:Q1;O1O2O1S1}Q1?O2S1~Q1GQ1Jf5O1Q1Mf6O1O2S20O2S21Q10Q10Q1DQ12Q1EQ12Q10Q1Ef0Q1OQ1PQ10Q12Q1QQ1GQ1RQ1Sf7O1Q1Jf7O1O2S22Q1?O2O1Q15Q1UQ1Sf7O1Q1AQ22Q1:Q1;O1O2O2Q22O2Q1?n0100000020000S23Q1WQ15Q18f7O1Q1:Q1;O1O2O1S24Q10Q12Q1FQ1GQ1HQ1AQ16Q12Q1If7O1Q1Jf7O1O3Q1:Q1;O1O2O1S25Q1?O2Q1QQ1GQ1Jf7O1Q1Mf8O1O2O1O2Q16Q12Q1Yf8O1Q15Q1Zf8O1Q16Q12Q17f7O1Q24O3O2O3Q1Jf7O1n0100000020000S26Q1\f7O1Q1]f7O1Q1^f7O1Q1_f7O1Q1`f7O1Q1aQ1:Q1;O1Q1]f7O1O2S27Q1cQ12Q1If7O1Q1Jf7O1Q25O4S28Q1eQ1ff3Q1@Q1AQ1Jf7O1Q1^f7O1O2S29O1f2O3Q1aQ1:Q1;O1Q29O2Q1Sf7O1Q1^f7O1Q1\f7O1Q27Q1hf7O1O7S2:Q17f7O1O<S2;O1Q10Q1EQ1FQ14Q1kf8O1Q26O2Q1QQ1GQ1UQ23Q1lf8O1O2S2<Q1_Q2;O1S2=O2O1O2Q10Q1EQ1oQ1<f8O1Q1WQ15Q1`Q2;O1Q1pQ1:Q1;O1Q1qQ28Q26Q10Q12Q1GQ1^Q2;O1S2>Q1?O2Q1kf8O1Q2>n0100000020001S2?Q1Mf8O1O4S2@O2O2O1S2AO2S2BQ1vQ1PQ23Q24Q26Q15Q1\Q2;O1Q1wQ2;O1S2CO2S2DQ2@Q2?Q2=Q2AQ2CQ28Q2:Q17Q2;O1O<S2EO1Q1{Q1PQ23Q24Q26Q2DQ2@Q2?Q2<Q2AQ1wQ2EO1Q28Q1cQ12Q2:Q15Q1|f8O1Q2<O2Q1fQ2@Q1kf8O1Q1AQ2DQ1|f8O1O2O3O4Q17Q2EO1O<O1n0100000020101Q1{Q2;O1n0100000020101n0112000020101Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q27O3f0g0105S2FQ12Q1aQ1:Q1;O1Q1]f6O1O2S2GO2Q1FQ14Q1kf7O1Q10Q12Q1FQ1GQ1HQ1AQ16Q12Q1If6O1Q1Jf6O1O3Q1:Q1;O1O2O1S2HQ1?O2Q1QQ1GQ1Jf6O1Q1Mf7O1O2O1O2Q16Q12Q1Yf7O1Q15Q1Zf7O1Q16Q12Q17f6O1Q1WQ15Q18f6O1Q1:Q1;O1O2O1S2IO3O2O3Q1Jf6O1n0100000020000S2JO2Q1QQ1GQ1UQ10Q12Q1QQ1GQ1RQ1Sf6O1Q1Jf6O1O2S2KQ1?O2O1Q15Q1UQ1Sf6O1Q1AQ2KQ1:Q1;O1O2O2Q2KO2Q1?n0100000020000S2LQ1lf7O1O2Q1_Q1PQ2LQ2IQ2JQ1\f6O1Q1]f6O1Q1^f6O1Q1_f6O1Q1`f6O1Q2GQ1cQ12Q1If6O1Q1Jf6O1Q2HO4Q1eQ1ff2Q1@Q1AQ1Jf6O1Q1^f6O1O2S2MO1f1O3Q1aQ1:Q1;O1Q2MO2Q1Sf6O1Q1^f6O1Q1\f6O1Q2GQ1hf6O1O7Q17f6O1O<O1O2O1O2Q10Q10Q1DQ12Q1EQ12Q10Q1Ef0Q10Q1EQ1oQ1<f9O1Q1WQ15Q1`Q1PQ10Q12Q1QQ1GQ1RQ1Sf8O1Q1Jf8O1O2S2NQ1?O2O1Q15Q1UQ1Sf8O1Q1AQ2NQ1:Q1;O1O2O2Q2NO2Q1?n0100000020000S2OQ1WQ15Q18f8O1Q1:Q1;O1O2O1S2PQ10Q12Q1FQ1GQ1HQ1AQ16Q12Q1If8O1Q1Jf8O1O3Q1:Q1;O1O2O1S2QQ1?O2Q1QQ1GQ1Jf8O1Q1Mf9O1O2O1O2Q16Q12Q1Yf9O1Q15Q1Zf9O1Q16Q12Q17f8O1Q2PO3O2O3Q1Jf8O1n0100000020000S2RQ1\f8O1Q1]f8O1Q1^f8O1Q1_f8O1Q1`f8O1Q1aQ1:Q1;O1Q1]f8O1O2S2SQ1cQ12Q1If8O1Q1Jf8O1Q2QO4S2TQ1eQ1ff4Q1@Q1AQ1Jf8O1Q1^f8O1O2S2UO1f3O3Q1aQ1:Q1;O1Q2UO2Q1Sf8O1Q1^f8O1Q1\f8O1Q2SQ1hf8O1O7S2VQ17f8O1O<S2WO1Q1pQ1:Q1;O1Q1qQ2TQ2RQ10Q12Q1GQ1^Q2WO1S2XQ1?O2Q1kf9O1Q2Xn0100000020001S2YQ1Mf9O1O4S2ZO2O2O1S2[O2Q1vQ1PQ2OQ2PQ2RQ15Q1\Q2WO1Q1wQ2WO1S2\O2S2]Q2ZQ2YQ1_Q2WO1Q2[Q2\Q2TQ2VQ17Q2WO1O<S2^O1Q1{Q1PQ2OQ2PQ2RQ2]Q2ZQ2YQ1UQ2OQ1lf9O1O2S2_Q2[Q1wQ2^O1Q2TQ1cQ12Q2VQ15Q1|f9O1Q2_O2Q1fQ2ZQ1kf9O1Q1AQ2]Q1|f9O1O2O3O4Q17Q2^O1O<O1n0100000020101Q1{Q2WO1n0100000020101Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q2SO3f0Q2BQ10Q10Q1DQ12Q1EQ12Q10Q1Ef0Q1vQ1PQ10Q12Q1QQ1GQ1RQ1Sf9O1Q1Jf9O1O2S2`Q1?O2O1Q15Q1UQ1Sf9O1Q1AQ2`Q1:Q1;O1O2O2Q2`O2Q1?n0100000020000S2aQ1WQ15Q18f9O1Q1:Q1;O1O2O1S2bQ10Q12Q1FQ1GQ1HQ1AQ16Q12Q1If9O1Q1Jf9O1O3Q1:Q1;O1O2O1S2cQ1?O2Q1QQ1GQ1Jf9O1Q1Mf:O1O2O1O2Q16Q12Q1Yf:O1Q15Q1Zf:O1Q16Q12Q17f9O1Q2bO3O2O3Q1Jf9O1n0100000020000S2dQ15Q1\Q1PQ2aQ2bQ2dQ1\f9O1Q1]f9O1Q1^f9O1Q1_f9O1Q1`f9O1Q1aQ1:Q1;O1Q1]f9O1O2S2eQ1cQ12Q1If9O1Q1Jf9O1Q2cO4S2fQ1eQ1ff5Q1@Q1AQ1Jf9O1Q1^f9O1O2S2gO1f4O3Q1aQ1:Q1;O1Q2gO2Q1Sf9O1Q1^f9O1Q1\f9O1Q2eQ1hf9O1O7S2hQ17f9O1O<S2iO1Q1wQ2iO1S2jO2S2kQ1qQ2fQ2dQ10Q12Q1GQ1^Q2iO1S2lQ1?O2Q1kf:O1Q2ln0100000020001S2mQ1Mf:O1O4S2nQ2mQ1_Q2iO1Q1WQ15Q1`Q2iO1Q1pQ1:Q1;O1Q2nO2O2O1S2oQ2jQ2fQ2hQ17Q2iO1O<S2pO1Q1{Q1PQ2aQ2bQ2dQ2kQ2nQ2mQ1UQ2aQ1lf:O1O2S2qQ2oQ1wQ2pO1Q2fQ1cQ12Q2hQ15Q1|f:O1Q2qO2Q1fQ2nQ1kf:O1Q1AQ2kQ1|f:O1O2O3O4Q17Q2pO1O<O1n0100000020101Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q2eO3f0Q2FQ12Q2SO2S2rQ2ri251bn0112501020000pB2125Q2FQ12Q27O2n0112501020100pB2125n0112501020001pB2125Q1DQ12Q1EQ12Q10Q1EQ21Q1OQ1PQ10Q12Q1QQ1GQ1RQ1Sf5O1Q1Jf5O1O2S2sQ1?O2O1Q15Q1UQ1Sf5O1Q1AQ2sQ1:Q1;O1O2O2Q2sO2Q1?n0100000020000S2tQ1WQ15Q18f5O1Q1:Q1;O1O2O1S2uQ10Q12Q1FQ1~Q1QQ20O1O2Q16Q12Q1Yf6O1Q15Q1Zf6O1Q16Q12Q17f5O1Q2uO3O2O3Q1Jf5O1n0100000020000S2vQ1\f5O1Q1]f5O1Q1^f5O1Q1_f5O1Q1`f5O1Q1aQ1:Q1;O1Q1]f5O1O2S2wQ1cQ12Q1If5O1Q1Jf5O1Q1}O4S2xQ1eQ1ff1Q1@Q1AQ1Jf5O1Q1^f5O1O2S2yO1f0O3Q1aQ1:Q1;O1Q2yO2Q1Sf5O1Q1^f5O1Q1\f5O1Q2wQ1hf5O1O7S2zQ17f5O1O<S2{O1Q10Q1EQ1FQ14Q1kf6O1Q2vO2Q1QQ1GQ1UQ2tQ1lf6O1O2S2|Q1_Q2{O1S2}O2O1O2Q10Q1EQ1oQ1<f6O1Q1WQ15Q1`Q2{O1Q1pQ1:Q1;O1Q1qQ2xQ2vQ10Q12Q1GQ1^Q2{O1S2~Q1?O2Q1kf6O1Q2~n0100000020001S30Q1Mf6O1O4S31O2O2O1S32O2Q1vQ1PQ2tQ2uQ2vQ15Q1\Q2{O1Q1wQ2{O1S33O2S34Q31Q30Q2}Q32Q33Q2xQ2zQ17Q2{O1O<S35O1Q1{Q1PQ2tQ2uQ2vQ34Q31Q30Q2|Q32Q1wQ35O1Q2xQ1cQ12Q2zQ15Q1|f6O1Q2|O2Q1fQ31Q1kf6O1Q1AQ34Q1|f6O1O2O3O4Q17Q35O1O<O1n0100000020101Q1{Q2{O1n0100000020101n0112000020101Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q2wO3ei264hvalpB0126i273hoppB0127f1f0O2i281pi291zn2001128010121129129i2:1ypB212:Q1DQ12Q1EQ12g010Of1f0O2Q1wf0O1Q1wf0O1Q1wf0O1n011210003101241012410124Q1aQ1:Q1;O1Q1]f0O1O2O3ei2;2stpB012;pB0121o").
Qed.

Section T1.
  Variable ty : codetype.
Variable lens : arr.
Variable lens_ofs : Z.
Variable codes : Z.
Variable ll : list Z.
Variable wl : list Z.
Variable table : Z.
Variable bits : Z.
Variable tbl : arr.
Variable work : arr.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens i <= 15.
  Hypothesis Ell : ll = lens_list lens lens_ofs codes.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hty : ty_ok ty ll bits.
  Hypothesis Hbits : 1 <= bits <= 15.
  Hypothesis HWN : codes <= arr_len work.
  Hypothesis HWN2 : arr_len work <= 65536.
  Hypothesis Hofs : 0 <= lens_ofs.
  Hypothesis HLN : lens_ofs + codes <= arr_len lens.
  Hypothesis Htable : 0 <= table.
  Hypothesis HTN : table + it_room ty <= arr_len tbl.

  Let HW := HW lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let HL := HL lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let Hll' := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSimPre.Hll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.

  Local Notation W := (W wl).
  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation MINL := (MINL wl).
  Local Notation len_at := (len_at wl).
  Local Notation rank_at := (rank_at wl).
  Local Notation hf := (hf wl).
  Local Notation wsym := (wsym wl ll).

  Lemma NC_ll' : NC ll = codes.
  Proof. exact (NC_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl). Qed.

  Lemma Hty' : ty = CODES -> codes <= 19.
  Proof. intros ->. cbn [ty_ok] in Hty. rewrite NC_ll' in Hty. lia. Qed.

  Lemma NZC : NZ <= codes.
  Proof. exact (NZ_le_codes lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl). Qed.

  Lemma room2 : 2 <= it_room ty <= 852.
  Proof. destruct ty; cbn [it_room]; unfold ENOUGH_LENS, ENOUGH_DISTS; lia. Qed.

  
  Lemma match_ok : forall w, 0 <= w < codes ->
    (if w + 1 <? it_match ty then true
     else if it_match ty <=? w then w - it_match ty <? it_ext_len ty (arr_len work) else true) = true.
  Proof.
    intros w Hw. pose proof Hty as T. pose proof NC_ll' as E. destruct ty; cbn [it_match it_ext_len ty_ok] in *.
    - rewrite E in T. destruct (Z.ltb_spec (w + 1) 20); [reflexivity | lia].
    - rewrite E in T. destruct (Z.ltb_spec (w + 1) 257); [reflexivity|]. destruct (Z.leb_spec 257 w); [| reflexivity]. blia.
    - rewrite E in T. destruct (Z.ltb_spec (w + 1) 0); [reflexivity|]. destruct (Z.leb_spec 0 w); [| reflexivity]. blia.
  Qed.

  
  Lemma sort_ok : forall O, arr_len O = 16 -> (forall l, 1 <= l <= 15 -> arr_get O l = OFF wl l) ->
    it_sort_ok lens lens_ofs codes O (arr_len work) = true.
  Proof.
    intros O HOL HO. unfold it_sort_ok. pose proof NZC as NZC0. pose proof Hll' as FL.
    enough (G : (fun sym st =>
                   arr_len (fst st) = 16 /\
                   (forall l, 1 <= l <= 15 -> arr_get (fst st) l = OFF wl l + countz l (firstn (Z.to_nat sym) ll)) /\
                   snd st = true) codes
                (forZ 0 codes (fun sym st => let '(offs, ok) := st in
                   let l := arr_get lens (lens_ofs + sym) in
                   if negb (l =? 0) then
                     let o := arr_get offs l in (arr_set offs l (wrap16 (o + 1)), ok && ((0 <=? o) && (o <? arr_len work)))
                   else (offs, ok)) (O, true))).
    { cbn beta in G. destruct G as [_ [_ G]]. exact G. }
    apply forZ_ind.
    - intros i [offs ok] Hi [L [G E]]. cbn [fst snd] in L, G, E. cbn zeta. subst ok.
      pose proof (Hlens (lens_ofs + i) ltac:(lia)) as R.
      rewrite <- (LofS_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl i) by lia.
      rewrite <- (LofS_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl i) in R by lia.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      destruct (Z.eqb_spec (LofS ll i) 0) as [Z0|NZ0]; cbn [negb fst snd].
      + split; [exact L|]. split; [|reflexivity]. intros l Hl.
        rewrite countz_firstn_S by (rewrite (ll_length lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl); lia).
        replace (nth (Z.to_nat i) ll 0) with (LofS ll i) by reflexivity. rewrite Z0.
        destruct (Z.eqb_spec l 0); [lia|]. rewrite G by lia. lia.
      + pose proof (sidx_range ll FL i ltac:(rewrite NC_ll'; lia) NZ0) as [SR LR].
        unfold sidx in SR. rewrite <- Ewl in SR. rewrite <- G in SR by lia.
        pose proof (OFF_mono wl HW HL (LofS ll i + 1) 16 ltac:(lia)) as M. rewrite (NZ_eq wl HW HL) in NZC0.
        pose proof (OFF_nonneg wl HW HL (LofS ll i)) as ON.
        split; [rewrite arr_len_set; exact L|]. split.
        * intros l Hl. rewrite arr_get_set. unfold arr_inb. rewrite L.
          rewrite countz_firstn_S by (rewrite (ll_length lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl); lia).
          replace (nth (Z.to_nat i) ll 0) with (LofS ll i) by reflexivity.
          destruct (Z.eqb_spec (LofS ll i) l) as [EQ|NE].
          -- rewrite <- EQ. destruct (Z.leb_spec 0 (LofS ll i)); [|lia]. destruct (Z.ltb_spec (LofS ll i) 16); [|lia]. cbn [andb].
             rewrite Z.eqb_refl. rewrite wrap16_small by lia. rewrite G by lia. lia.
          -- cbn [andb]. destruct (Z.eqb_spec l (LofS ll i)); [congruence|]. rewrite G by lia. lia.
        * cbn [andb]. apply andb_true_intro. split; blia.
    - cbn [fst snd]. split; [exact HOL|]. split; [|reflexivity]. intros l Hl. rewrite HO by lia.
      change (firstn (Z.to_nat 0) ll) with (@nil Z). rewrite countz_nil. lia.
    - lia.
  Qed.

  
  
  
  Section Loop.
    Variable root : Z.
    Hypothesis Hroot : MINL <= root <= MAXL.
    Hypothesis HM1 : 1 <= MAXL.
    Hypothesis HK : TM wl MAXL <= 2 ^ MAXL.
    Hypothesis Eroot : root = ROOT wl bits.
    Hypothesis NE0 : it_not_enough ty (2 ^ root) = false.

    Local Notation noff := (noff wl root).
    Local Notation curr := (curr wl root).
    Local Notation used := (used wl root).
    Local Notation drop := (drop wl root).
    Local Notation low := (low wl root).
    Local Notation Pfx := (Pfx wl root).
    Local Notation islong := (islong wl root).
    Local Notation newtable := (newtable wl root).
    Local Notation XX := (X ty lens lens_ofs wl table root).
    Local Notation SM := (StM ll wl table root).

    
    Lemma codes_flat : forall k, ty = CODES -> 0 <= k < NZ -> islong k = false /\ used k = 2 ^ root /\ root <= 7.
    Proof.
      intros k Hc Hk. subst ty.
      destruct (codes_short wl ll bits Hll' Ewl Hbits Hty HM1) as [E7 M7]. rewrite <- Eroot in E7.
      pose proof (len_at_range wl HW HL k Hk) as LR.
      assert (HS : islong k = false) by (unfold ItDefs.islong; apply Z.ltb_ge; lia).
      destruct (lay_inv wl HW HL root Hroot HM1 k Hk) as [LI _]. destruct (LI HS) as [_ [_ U]].
      split; [exact HS|]. split; [exact U | lia].
    Qed.

    Lemma root_room : 2 ^ root <= it_room ty.
    Proof.
      pose proof (root_range wl HW HL root Hroot HM1) as RR. pose proof (NZ_pos wl HW HL HM1) as NP.
      destruct (codetype_eqb ty CODES) eqn:TC.
      - assert (E : ty = CODES) by (destruct ty; cbn in TC; congruence).
        destruct (codes_flat 0 E ltac:(lia)) as (_ & _ & R7). rewrite E. cbn [it_room].
        change 128 with (2 ^ 7). apply Z.pow_le_mono_r; lia.
      - apply (room_enough wl ll bits Hll' Ewl Hbits ty); [exact NE0 | destruct ty; cbn in TC; congruence].
    Qed.

    Lemma used_room : forall k, 0 <= k < NZ -> it_not_enough ty (used k) = false -> used k <= it_room ty.
    Proof.
      intros k Hk Hne. destruct (codetype_eqb ty CODES) eqn:TC.
      - assert (E : ty = CODES) by (destruct ty; cbn in TC; congruence).
        destruct (codes_flat k E Hk) as (_ & U & _). rewrite U. exact root_room.
      - apply (room_enough wl ll bits Hll' Ewl Hbits ty); [exact Hne | destruct ty; cbn in TC; congruence].
    Qed.

    
    Lemma trip_ok : forall k st, 0 <= k < NZ -> SM k st -> 0 <= t_min st <= 32768 ->
      it_not_enough ty (used k) = false ->
      it_trip_ok XX (arr_len work) (arr_len lens) (arr_len tbl) st = true.
    Proof.
      intros k st Hk SMk Hmin Hne.
      pose proof (trip_spec ty lens lens_ofs codes ll wl table root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k st Hk SMk) as TS.
      pose proof (root_range wl HW HL root Hroot HM1) as RR.
      pose proof (len_at_spec wl HW HL k Hk) as [L1 _].
      pose proof (rank_at_spec wl HW HL k Hk) as RK.
      pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as [CR1 [CR2 CR3]].
      pose proof (used_eq wl HW HL root Hroot HM1 k Hk) as UE.
      pose proof (used_room k Hk Hne) as UR. pose proof room2 as R2. pose proof root_room as RRm.
      pose proof (hf_div_bound wl root HW HL Hroot HM1 HK k Hk) as HB.
      pose proof (rev_bound (len_at k) (code wl k) ltac:(lia)) as HFB. rewrite <- (hf_spec wl HW HL HK k Hk) in HFB.
      pose proof (pow2_le_15 (len_at k) ltac:(lia)) as P1. pose proof (pow2_le_15 (curr k) ltac:(lia)) as P2.
      pose proof (wsym_facts ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k Hk) as [WR WL].
      pose proof NZC as NZC0.
      assert (Hdrop : 0 <= drop k <= root /\ drop k <= len_at k).
      { unfold ItDefs.drop. destruct (islong k) eqn:E; [unfold ItDefs.islong in E; apply Z.ltb_lt in E; lia | lia]. }
      assert (WB : W (len_at k) <= NZ).
      { pose proof (OFF_mono wl HW HL (len_at k + 1) 16 ltac:(lia)) as M. rewrite (OFF_step wl HW HL) in M by lia.
        pose proof (OFF_nonneg wl HW HL (len_at k)). rewrite <- (NZ_eq wl HW HL) in M. lia. }
      destruct st as [huff sym len next cur drp lw usd mn cnt tb wk].
      destruct SMk as (Eh & Es & El & En & Ec & Ed & Elw & Eu & Lc & Hc & Hw).
      cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work] in *.
      subst huff sym len next cur drp lw usd.
      
      assert (CC : (if (W (len_at k) - rank_at k - 1 =? 0) && negb (len_at k =? MAXL)
                    then (k + 1 <? arr_len work) && (0 <=? arr_get wk (k + 1)) && (0 <=? lens_ofs + arr_get wk (k + 1))
                         && (lens_ofs + arr_get wk (k + 1) <? arr_len lens)
                         && ((1 <=? arr_get lens (lens_ofs + arr_get wk (k + 1))) && (arr_get lens (lens_ofs + arr_get wk (k + 1)) <=? 15))
                    else true) = true).
      { destruct (Z.eqb_spec (W (len_at k) - rank_at k - 1) 0) as [Hc0|Hc0]; [| reflexivity].
        destruct (Z.eqb_spec (len_at k) MAXL) as [HlM|HlM]; cbn [andb negb]; [reflexivity|].
        pose proof (last_iff wl HW HL k Hk) as LI.
        assert (Hk1 : k + 1 < NZ) by (destruct (Z.eq_dec k (NZ - 1)) as [E|E]; [apply proj1 in LI; specialize (LI E); lia | lia]).
        rewrite (Hw (k + 1)) by lia.
        pose proof (wsym_facts ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' (k + 1) ltac:(lia)) as [WR1 WL1].
        rewrite <- (LofS_ll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl (wsym (k + 1))) by lia.
        rewrite WL1. pose proof (len_at_spec wl HW HL (k + 1) ltac:(lia)) as [L2 _].
        bsplit; blia. }
      unfold it_trip_ok. cbv zeta.
      lazymatch goal with |- context [it_step ?x ?s] => destruct (it_step x s) as [st'|st'|st'] end.
      all: cbv beta iota delta [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work
                               x_ty x_lens x_lens_ofs x_table x_root x_max x_mask OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSim2.X].
      all: rewrite (Hw k Hk).
      all: rewrite (Hc (len_at k)) by lia.
      all: rewrite (REM_self ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k Hk).
      all: rewrite (wrap16_small (W (len_at k) - rank_at k - 1)) by lia.
      all: rewrite Z.shiftr_div_pow2 by lia. all: rewrite !Z.shiftl_1_l.
      all: rewrite (match_ok (wsym k) WR).
      all: rewrite CC.
      
      1: { destruct TS as (Hk1 & Hfa & SM' & _ & _).
           destruct st' as [huff' sym' len' next' cur' drp' lw' usd' mn' cnt' tb' wk'].
           destruct SM' as (_ & _ & _ & En' & Ec' & _ & Elw' & _).
           cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work] in *.
           subst next' cur' lw'.
           pose proof (curr_range wl HW HL root Hroot HM1 (k + 1) ltac:(lia)) as [CS1 _].
           destruct (newtable (k + 1)) eqn:HN.
           - pose proof (lay_S_new wl HW HL root Hroot HM1 k ltac:(lia) HN) as [En1 _].
             pose proof (drop_low_new ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k HN) as [_ Elo1].
             rewrite En1, Elo1.
             pose proof (rev_bound root (Pfx (k + 1)) ltac:(lia)) as RB.
             match goal with |- _ && (if ?c then _ else _) = true => destruct c end; bsplit; try blia; reflexivity.
           - pose proof (lay_same_proj wl HW HL root Hroot HM1 k ltac:(lia) HN) as [En1 _].
             pose proof (drop_low_same ty lens lens_ofs codes ll wl root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k ltac:(lia) Hk1 HN) as [_ Elo1].
             rewrite En1, Elo1, !Z.eqb_refl. cbn [negb orb]. bsplit; try blia; reflexivity. }
      all: bsplit; try blia; try reflexivity.
      all: match goal with |- ?g => idtac "TRIPLEFT" g end.
    Qed.
  
    
    Hypothesis Hinc : 0 < LEFT wl -> codetype_eqb ty CODES = false /\ MAXL = 1.

    
    Lemma loop_ok : forall n k st, 0 <= k < NZ -> SM k st -> 0 <= t_min st <= 32768 ->
      it_not_enough ty (used k) = false ->
      (forall j, 0 <= j < k -> fails_at wl root ty j = false) ->
      NZ - k <= Z.of_nat n ->
      it_loop_ok n XX (arr_len work) (arr_len lens) (arr_len tbl) st = true.
    Proof.
      induction n as [|n IH]; intros k st Hk SMk Hmin Hne Hnf Hf; [change (Z.of_nat 0%nat) with 0 in Hf; lia|].
      rewrite it_loop_ok_S. rewrite (trip_ok k st Hk SMk Hmin Hne). cbn [andb].
      pose proof (trip_spec ty lens lens_ofs codes ll wl table root Hcodes Hlens Ell Ewl Hroot HM1 HK Hty' k st Hk SMk) as TS.
      pose proof (it_step_min XX st) as TMIN.
      pose proof (root_range wl HW HL root Hroot HM1) as RR.
      pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as [CR1 _].
      pose proof SMk as (_ & _ & _ & _ & Ec & _).
      destruct (it_step XX st) as [st'|st'|st'].
      - 
        destruct TS as (Hk1 & Hfa & SM' & _ & _).
        apply (IH (k + 1)); [lia | exact SM' | | | | rewrite Nat2Z.inj_succ in Hf; lia].
        + rewrite TMIN, Ec, shl32_pow2 by lia. pose proof (pow2_le_15 (curr k) ltac:(lia)). lia.
        + unfold ItDefs.fails_at in Hfa. destruct (Z.ltb_spec (k + 1) NZ); [|lia]. cbn [andb] in Hfa.
          destruct (newtable (k + 1)) eqn:HN; cbn [andb] in Hfa; [exact Hfa|].
          pose proof (lay_same_proj wl HW HL root Hroot HM1 k ltac:(lia) HN) as (_ & _ & EU). rewrite EU. exact Hne.
        + intros j Hj. destruct (Z.eq_dec j k) as [->|NE]; [exact Hfa | apply Hnf; lia].
      - 
        destruct TS as (Hk1 & Eh & _ & _ & En & _ & _ & _). rewrite Eh, En.
        destruct (Z.eqb_spec (hf NZ) 0) as [Z0|Z0]; cbn [negb]; [reflexivity|].
        pose proof (LEFT_sign wl HW HL) as [LS1 [LS2 LS3]].
        destruct (Z.eq_dec (LEFT wl) 0) as [HC0|HC0].
        { exfalso. apply Z0. apply (hf_NZ_complete wl root ty HW HL Hroot HM1 HK (proj1 LS2 HC0)); [| exact NE0].
          intros j Hj. apply Hnf. lia. }
        assert (HLp : 0 < LEFT wl) by lia.
        destruct (Hinc HLp) as [TC HMx].
        destruct (incomplete_facts wl ll bits Hll' Ewl Hbits HLp HMx) as (Emin & W1 & NZ1 & R1 & _).
        rewrite <- Eroot in R1.
        assert (Ek : k = 0) by lia. subst k.
        pose proof (len_at_0 wl HW HL HM1) as EL. rewrite Emin in EL.
        assert (Ehf1 : hf 1 = 1).
        { unfold ItDefs.hf. cbn [Z.eqb]. change (1 - 1) with 0. rewrite (code_0 wl HW HL HM1), EL. reflexivity. }
        rewrite NZ1, Ehf1. unfold ItDefs.noff. rewrite (lay_0 wl HW HL root Hroot HM1). cbn [fst].
        pose proof room2 as R2. bsplit; blia.
      - reflexivity.
    Qed.
  End Loop.

  
  Theorem it_safe_main : it_safe ty lens lens_ofs codes tbl table bits work = true.
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefInflateSafeOK3 ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g011gp,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3EwlO9g013BS10g00D2S11g003_S12g013]S13Q12g0153p,4lensp,8lens_ofsp,5codesO3S14O2g009:S15g00BhS16Q16Q16Q16g009XS17O1O1S18O1S19O1S1:O1S1;O3S1<Q12Q10g016GS1=g00=KS1>f0O2S1?Q1=f0Q15g00CMS1@Q1@Q1@Q17O1O1S1AO1S1BO1S1CO2S1DO2S1EQ11Q12g0057S1FQ12Q14f1O3g016cS1Gp,2wlf1O2S1HO3pB1000i201lpB1120S1IO2Q10Q1<Q1IQ11g002_S1Jg0183p,2typ,4lensp,8lens_ofsp,5codesp,3tblp,5tablep,4bitsp,4workO8g019NS1KO3S1Lf0Q1<Q1IQ14g019nS1Mg01;@p,2wlp,2HWp,2HLO3Q10Q10Q1=Q1>g01<XS1Np,2wlO1O2S1OQ1=Q1Np,2wlO1Q1CO2S1PO2S1QQ10Q12g01=kS1RQ1Np,2wlO1f0O2Q11Q12Q1HQ1>O3S1SpB1000pB1120S1TQ1=Q15Q17O1Q1Np,2wlO1O2S1UQ1=Q15Q17O1Q1Gp,2wlQ1Np,2wlO1O2O2pB1000S1VO2S1WO2Q10Q1QQ1WQ1Lf0Q1QQ1WQ10Q1TQ1VQ1Lf0Q1TQ1Vg01>GQ10Q1=Q15Q16Q17O1O1S1Xg01@:S1Yp,2tyO1O2Q1=Q1Yp,2tyO1Q15Q16Q16Q1@Q16Q1@Q16Q1@Q16Q1@Q17O1O1S1ZO1S1[O1O1O1O1O1O1O1O2S1\O2g01AjQ1=g01C[S1]p,2wlO1p,5codesO2g01DlS1^Q12Q1Np,2wlO1Q12Q11Q1Jg00EeS1_Q1_Q1_g00=iS1`Q1>p,5codesO2S1aQ1`p,5codesQ13Q12p,4workO2S1bO2S1cO2S1dQ1`Q1bQ15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q1:O1S1eO1O1O1O1O1O1O1O1O1O1S1fO1O1S1gO2S1hO2S1iQ1JQ1Jg00FCS1jf0Q1>O2Q1_Q1`Q1>p,5tableO2S1kQ1`g004ZS1lp,5tableQ1XO2S1mQ13Q12p,3tblO2S1nO2S1oO2S1pQ1JQ1Jg01EJS1qp,2tyf0g01FhS1rf<O1O3Q1KQ1_g01HFS1sp,4lensp,8lens_ofsp,5codesg01IdS1tf<O1Q1bO5S1uQ1JQ1Jg00g6S1vp,2tyg01K@S1wg01L\S1xp,4bitsf0g01N8S1yf<f0O2S1zO3S1{O1S1|O2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ1|O2Q1nO2O2g01OSS1}g01Q1Q1lp,5codesQ15Q17O1O2S1~O1S20g01QQS21p,2typ,4lensp,8lens_ofsp,5tableQ1{f0O6Q1bQ13Q12p,4lensO2S22Q1ng01RlS23Q1zp,5tableQ1{f<p,3tblg01TGS24p,4lensp,8lens_ofsp,5codesQ1tf<O1p,4workO5S25O6O6O2n0100000020001O2n0100000020001n0100000020001O2Q1KO3i211zpB0121g01UcS26Q1JQ1iQ1Kg01V?S27Q1dQ1hg01VhS28Q11Q1JQ1dQ1KO3Q11Q1JQ1hQ1KO3Q27Q1aQ1cQ28Q11Q1JQ1aQ1KO3Q11Q1JQ1cQ1KO3Q12Q12Q10Q11Q1JQ1`f1f0O2Q1KO3Q1=f2f1O2S29pB1000Q1=f1f0O2Q11Q1JQ1`f2f1O2Q1KO3pB1000S2:Q29Q11Q1JQ1`f3f2O2Q1KO3pB1000g01WCf1f0O2f0n2001000000120000000i221mpB0122i231npB0123S2;Q12Q12Q2:pB1122pB1123S2<f0Q1>p,5codesg01WcS2=Q11g01XJS2>g01XiS2?Q12p,2wlO2S2@g01YIS2AQ2AQ2AQ2AQ2AQ2AQ2AQ2AQ2AQ2AQ2AQ2AQ2AQ2AQ2AQ2Ag01YhS2BO1O1S2CO1O1O1S2DO1S2EO1S2FO1O1O1O1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO3S2MQ11Q12g01ZGS2NQ2@O1S2OQ1;O3S2Pg01ZgS2QQ2>Q12Q11Q2>O1Q2NQ11Q12O1Q2>Q2>g01[LQ11Q12Q2Nf1O1Q2Nf0O1O3Q11Q2>f1f0O3g01[if1f0O2O3i241ypB0124i251xpB0125S2RQ2@Q2Og0105S2SQ12Q2OO2Q2LQ1;Q2SQ12Q1;O2S2TO<p,2HLO4S2UQ2Pg01\LS2VQ2@O1S2WQ1=Q1>Q2OO2S2Xp-0Q12g01]1S2Yg01]QS2ZO1g01^=S2[Q2ZO1g01^]S2\Q12f1O2S2]g01_;S2^Q12O1g01_YS2_g01`=S2`Q12O1g01`hS2ag01aGS2bQ2bg01agS2cg01bGS2dQ2`Q12O1Q2aQ2bQ2bQ2cg01bkS2eQ2`Q12O1Q2aQ2bQ2bQ2cg01cOS2fQ12g01d:S2gQ12Q1>O2S2hg01d]S2ig01eDS2jQ12Q17O2S2kO4g01egS2lO7S2mg01fGS2nQ2`Q12O1Q2aQ2bQ2bQ2cf3O6S2oO7S2pg01fkS2qQ2bO1Q2mO8g01gMQ2`Q12O1Q2cO2S2rg01gof0f2Q2SQ1JQ1KO2S2sQ11Q1Jg01haf0f2O2Q1KO3dg01iMQ12Q1>f1O3O4S2ti264__ffpB2126i278__varmappB2127i285__witpB2128i294__x1pB0129i2:4__p1pB012:p-0Q12Q10Q1?f1O2Q1=Q1>f1O2S2upB1000pB1129pB112:f0Q1=p,5codesQ15Q16Q16Q16Q16Q16Q1@Q18O1S2vO1S2wO1O1O1O1O1O2S2xp,5codesp,6HcodesO3i2;7__arithpB212;i2<4cstrpB212<i2=3HL0pB212=O3i2>1HpB212>Q2;Q2<f0p,5codesQ1bQ2UQ2PQ2WQ2XQ12Q12Q2YQ2ZO1Q2[Q2ZO1g01ilS2yQ12Q2\Q12f2O2S2zf1g01jJS2{Q12O1O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ2iQ2jQ12Q16Q17O1O2S2|O4Q2lO7S2}Q2qQ2bO1Q2}O8Q2rQ2tpB2126pB2127pB2128pB0129i2?4__x2pB012?Q12Q12Q1=f0f1O2S2~Q1=f1f2O2S30pB1000pB1129pB112?f0Q1bp,5codesp,3HWNO3pB212;pB212<pB212=O3pB212>O4O3Q2;Q2<f0Q1bQ1gQ2UQ2PQ2WQ2XQ12Q2YQ2ZO1Q2[Q2ZO1Q2]Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ2iQ2gQ12Q1gO2O4Q2lO7S31Q2qQ2bO1Q31O8Q2rQ2tpB2126pB2127pB2128pB0129Q12Q1=f0Q1gO2Q1=f1Q1gO2pB1000pB1129f0Q1bp,4HWN2O2pB212;pB212<pB212=O3pB212>O4O3O4Q11Q1JQ1KQ1iO3g01jhS32Q1JQ1KQ1JQ11Q1JQ1_f0Q1JQ1JQ1jQ1Np,2wlO1Q1>O2S33Q1pQ1JQ1JQ1qp,2tyQ1Np,2wlO1Q1rf=O1O3Q1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tf=O1Q1bO5Q1JQ1JQ1vp,2tyQ1wQ1xp,4bitsQ1Np,2wlO1Q1yf=Q1Np,2wlO1O2S34O3S35O1S36O2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ36O2Q1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tableQ35Q1Np,2wlO1O6Q1bQ22Q1nQ23Q34p,5tableQ35f=p,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tf=O1p,4workO5O6O6O2n0100000020001O2n0100000020001n0100000020001O2Q1KO3i2@1bpB012@g01kDS37Q1Np,2wlO1Q1>O2g01kfS38Q11Q12Q1Np,2wlO1Q1>O3S39Q33O2Q33Q1JQ38Q39Q11Q1JQ1JQ1Jf1Q1pQ1JQ1JQ1qp,2tyQ1Np,2wlO1Q1rf@O1O3Q1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tf@O1Q1bO5Q1JQ1JQ1vp,2tyQ1wQ1xp,4bitsQ1Np,2wlO1Q1yf@Q1Np,2wlO1O2S3:O3S3;O1S3<O2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ3<O2Q1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tableQ3;Q1Np,2wlO1O6Q1bQ22Q1nQ23Q3:p,5tableQ3;f@p,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tf@O1p,4workO5O6O6O2n0100000020001O2n0100000020001n0100000020001Q1KO3f1Q39Q27Q1kQ1oQ28Q11Q1JQ1kQ1KO3S3=Q11Q1JQ1oQ1KO3Q2;Q2<f0Q1>p,5tableQ2UQ2PQ2WQ2XQ12Q2YQ2ZO1Q2[Q2ZO1Q2]Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2mQ2qQ2bO1Q2mO8S3>Q2rQ2tpB2126pB2127pB2128pB0129Q12Q1?Q2upB1000pB1129f0p,5tablep,6HtableO2pB212;pB212<pB212=O3pB212>Q2;Q2<f0Q1mQ1nQ2UQ2PQ2WQ2Xp-0Q12Q12Q12g01lIS3?Q2Zg01liS3@g01mUS3AQ12g01n>S3BQ12Q2CO2Q3AQ12Q3BQ12Q2AQ2BO1O2S3CQ3BQ12Q2BO2S3DO3S3EO3g01ngS3FO2Q2YQ2ZO1O3Q2[Q2ZO1Q2yQ12Q2yQ12Q2yQ12Q2\Q12f3O2S3Gf3Q2{Q12O1O4f2Q2{Q12O1O4f1Q2{Q12O1O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2gQ12Q1XO2S3HQ2iQ2jQ12Q19O2S3IO4Q2lO7Q2nQ2`Q12O1Q2aQ2bQ2bQ2cf5O6O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12g01oSS3JQ12Q2kQ3IO3Q2iQ2|O4Q2lO7Q2qQ2bO1Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q3JQ12Q2kQ3HO3Q2iQ2|O4Q2lO7O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?i2A4__x3pB012ApB012:p-0Q12Q12Q12Q10Q1=Q1Xf2O2f3O2Q1=Q1lf1f3O2f2O2Q1=Q1lf2Q1XO2f3O2pB1000pB1000pB1129pB112?pB112ApB112:f0Q1\Q1Yp,2tyO1Q1np,5tablef:p,3HTNO6pB212;pB212<pB212=O3pB212>O4O3i2B3HM0pB012Bf0O1g0206S3KQ39O1Q2UQ2PQ2WQ2Xp-0Q12Q2YQ2ZO1Q2[Q2ZO1Q2]Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cg020OS3LQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kg0213S3MQ2hO4Q2lO7O6S3NQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2pQ2qQ2bO1Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2gQ12Q15Q17O1O2S3OQ2iQ2kO4Q2lO7S3PO8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012:p-0Q12Q11Q12f0Q1>O3g021ZS3QpB1000Q10Q2uf2O2Q1=Q15Q17O1f2O2S3RpB1000pB1000pB1129pB112:f0Q1PQ1Np,2wlO1f3f?O4pB212;pB212<pB212=Q1UQ1^Q12g0227S3Sp,2wlO1Q12Q11Q1JQ1JQ1JQ1qp,2tyQ1Np,2wlO1Q1rfBO1O3Q1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tfBO1Q1bO5S3TQ1JQ1JQ1vp,2tyQ1wQ1xp,4bitsQ1Np,2wlO1f0O3S3UO1S3VO2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ3VO2Q1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tableQ3UQ1Np,2wlO1O6Q1bQ22Q1nQ23f0p,5tableQ3UfBp,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tfBO1p,4workO5S3WO6O6O2n0100000020001O2n0100000020001Q1KO3pB0121Q1^g023JS3XQ12O1Q1JQ3XQ12O1g004=S3Yg023lS3Zp,2wlO1Q1>O2S3[Q2qQ12O1g025?Q12Q3Zp,2wlO1O2S3\n0100000020000S3]Q3XQ12O1Q11Q1JQ1JQ1JQ3XQ12Q1Jf0Q1_Q3YQ1>f0O2g025aS3^g026>p,2tyg027[O2S3_g00NiS3`Q1jQ1Np,2wlO1Q15Q17O1O2S3aO1S3bO2S3cO2S3dQ1Ki2C2lci2D3lftn10112C00021012D00Q1KQ1_Q3TQ1JQ1JQ1vp,2tyQ1wQ1xp,4bitsQ1Np,2wlO1Q3Sp,2wlO1O3S3eO1S3fO2S3gQ1KQ1_Q1_Q1kQ1`Q1lp,5tableQ3fO2Q1nO2O2S3hQ1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tableQ3eQ1Np,2wlO1O6S3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efBp,3tblQ3WO6O6O2n0100000020001O2n0100000020001Q1KO3i2E1opB012Eg029:p,2wlp,2HWp,2HLO3Q10g02:RS3jQ1RQ3Zp,2wlO1Q1>O2S3kQ1Rg02:kS3lQ1XQ1Np,2wlO1O2S3mg02;HS3np,2wlQ1Np,2wlO1O2S3oO2O2S3pQ10Q3jQ11Q12Q3Zp,2wlO1Q1>O3Q11Q12Q3oQ3mO3O2S3qQ3jQ1RQ1>Q3Zp,2wlO1O2S3rQ1RQ3oQ3mO2O2S3sO2S3tO2Q10Q3pQ3tQ11Q1JQ1JQ1JQ3XQ12Q1JQ3]Q3dQ1Kn10112C00021012D00S3uQ1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tfCO1Q1bO5Q1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efCp,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tfCO1p,4workO5O6O6O2n0100000020001O2n0100000020001Q1KO3f0Q3pQ3tQ10Q3qQ3sQ11Q1JQ1JQ1JQ3uQ1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tfGO1Q1bO5Q1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efGp,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tfGO1p,4workO5O6O6O2n0100000020001O2n0100000020001Q1KO3f0Q3qQ3sg02<YS3vQ3Zp,2wlO1Q1>O2g02=;S3wQ3kQ1=Q1>Q3Zp,2wlO1O2S3xQ3[O3Q3[Q1JQ3wQ3kQ3xQ11Q1JQ1JQ1JQ3XQ12Q1JQ1JQ3XQ12O1f1Q2qQ12O1Q3\n0100000020000Q3dQ1Kn10112C00021012D00Q1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tfNO1Q1bO5Q1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efNp,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tfNO1p,4workO5O6O6O2n0100000020001O2n0100000020001Q1KO3f1Q3kQ2spB012=f0O1Q3xQ2UQ2PQ2WQ2Xg02=_S3yQ1XQ1Np,2wlO1O2S3zQ1RQ1>Q1XO2S3{Q1OQ1RQ1>Q3mO2pB1000pB1000S3|Q1=Q1>Q1XO2S3}g02>GS3~g02>cS40Q1XQ1Np,2wlO1f1O3pB0000i2F2HapB012FS41Q3}Q3~Q1=Q1>Q3mO2pB1000pB112FS42p-0Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q2yQ12Q2yQ12Q2yQ12Q2{Q12O1f4Q3GO4S43f2Q2{Q12O1O4f1Q2yQ12Q2{Q12O1f4Q2yQ12Q2{Q12O1f4Q2\Q12f4O2S44O4S45O4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ2jQ12Q1BO2S46O4Q2lO7S47Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cg02?GS48Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hg02?kS49Q46O4S4:Q2lO7S4;Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ49Q2|O4Q2lO7S4<O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q46Q3MQ2hO4Q2lO7S4=Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ3MQ2|O4Q2lO7S4>O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q46Q49Q2hO4Q2lO7S4?Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2|Q49Q2kO4Q2lO7O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ3LQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2jQ12Q16Q1ZO1O2S4@Q3MQ2hO4Q2lO7O6S4AQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ4@O4Q2lO7S4BQ2nQ2`Q12O1Q2aQ2bQ2bQ2cf6O6S4CO7Q2qQ2bO1Q2}O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012Ai2G4__x4pB012GpB012:p-0Q12Q12Q12Q12Q1=Q1>f3O2S4DQ3jQ1RQ1>f4O2S4EQ1Rf1f2O2O2Q3jQ11Q12f5Q1>O3S4FQ11Q12f2f3O3O2Q3jQ1Rf6Q1>O2S4GQ1Rf4f3O2S4HO2Q11Q12f6Q1>O3S4IQ3QpB1000S4JQ10Q1=Q1>f7O2S4Kf9O2Q1=f6f7O2pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112:f0Q1PQ3Zp,2wlO1Q1Np,2wlO1Q3mQ3of5f9f:f>fCfOO;pB212;i2H6__sat4pB212Hi2I6__sat5pB212IpB212<i2J3HL1pB212JQ1=Q3oQ3mO2Q1_Q3YQ1>Q3Zp,2wlO1O2S4LQ3cO2S4MQ1JQ2SQ1Jf0O2S4NQ11Q1JQ4Mf0O3S4OQ1JQ4OQ11Q1JQ1JQ1Jf1Q1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tfSO1Q1bO5Q1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efSp,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tfSO1p,4workO5O6O6O2n0100000020001O2n0100000020001Q1KO3i2K4HrejpB112Kf1Q11Q1JQ4MQ1KO3Q2spB012KQ11Q1JQ4Mg02@RS4PO3Q3rQ3vQ1>Q3Zp,2wlO1O2Q3wQ3rQ1=Q3Zp,2wlO1Q1>O2S4QQ4LO3Q4LQ1JQ3wQ3rQ4QQ11Q1JQ1_f1Q3cO2Q4PO3Q10Q11Q1JQ3_Q4PO3S4RQ11Q12Q1Np,2wlO1Q15Q17O1O3S4SO2S4TpB112Kf1Q3rQ11Q1JQ1_Q1KQ3cO2Q4PO3Q1JQ1JQ10Q11Q1JQ3^f1f0O2Q4PO3Q10Q11Q1Jf2Q4PO3S4UQ11Q1Jf1Q4PO3S4VO2pB1000S4WQ10Q4VQ11Q1Jf0Q4PO3O2Q11Q1JQ3^f2f1O2Q4PO3S4XpB1000Q4XQ10Q11Q1Jf3Q4PO3Q4UO2pB1000g02A2f1f0O2f1n2001000000120000000i2L2b2pB012Li2M2b1pB012MQ1JQ1JQ4WpB112LpB112Mf0Q3_Q3bf1O3Q10Q4RQ11Q1JQ3bQ4PO3S4YO2Q10Q4RQ4YQ4Tf0Q4RQ4YQ1JQ10Q11Q1JQ3`f0O1Q4PO3Q11Q1Jf1Q1KO3pB1000S4ZQ11Q1Jf0Q1KO3Q11Q1JQ3`f1O1Q4PO3S4[pB1000Q4[Q11Q1Jf2Q1KO3pB1000g02ASf0O1f1n2001000000120000000pB012@Q1JQ4ZpB112@f0Q3af1O2Q11Q1JQ3aQ1KO3Q12Q12Q10Q11Q1JQ1jf1f0O2Q1KO3Q11Q12f2f1O3pB1000S4\Q11Q12f1f0O3S4]Q11Q1JQ1jf2f1O2Q1KO3S4^pB1000Q4^Q11Q12f3f2O3pB1000g02B5f1f0O2f1n2001000000120000000pB0122pB0123Q12Q12Q4\pB1122pB1123f0Q1Np,2wlO1Q15Q17O1f1O3Q4SQ28Q4RQ4Sf5f0O4i2N1BpB212Ni2O2H0pB212OpB212NpB212OpB012Ni2P1ApB012Pf1f0O2n2001000000121000000pB212KpB212OpB012KpB012>f0O1Q4QQ11Q1JQ1_Q4PQ3cO2Q4PO3Q2UQ2PQ2WQ2XQ3zQ3|Q41Q42p-0p-0Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q2yQ12Q2yQ12Q2{Q12O1f4Q43O4f1Q2yQ12Q2yQ12Q2{Q12O1f4Q2zO4f4Q45O4O4S4_Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2jQ12Q1[O2S4`Q2iQ2hO4Q2lO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ49Q4`O4Q2lO7S4aQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ4`O4Q2lO7S4bQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ4aQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q46Q49Q2jQ12Q16Q1AO1O2S4cO4Q2lO7S4dO7S4eQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4`Q3MQ2hO4Q2lO7S4fQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q46Q3MQ4cO4Q2lO7O7S4gQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4`Q49Q2hO4Q2lO7S4hQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4cQ49Q46O4Q2lO7S4iO7S4jQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ3NQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2mQ4CO7S4kQ2qQ2bO1Q2nQ2`Q12O1Q2aQ2bQ2bQ2cf7O6S4lO8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012:i2Q4__p2pB012Qp-0p-0Q12Q12Q12Q12Q1=f1Q1>O2Q1RQ1>f2O2S4mQ4DQ3jQ4EQ1Rf6f5O2O2S4nQ3jQ4FQ11Q12f7f6O3O2S4oQ3jQ4GQ1Rf7f8O2O2S4pQ4JQ10Q4Kf;O2S4qf=pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112:pB112Qf0Q4TQ1PQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1f6f:f?fCfDfHfMfYO>pB212;pB212HpB212IpB212<pB212JpB012KpB012>f0O1n200212@00000021100011000f3O1i2R2b0pB212RpB212@i2S3HLppB012SQ3rQ4TpB1000g02BUp,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3EwlfSfTO;Q10Q11Q12Q13Q12g02CoS4rfSO1O2Q1;O3Q12Q10Q1=Q15Q17O1f0O2S4sQ1DO2S4tQ11Q12Q1FQ12Q4rfUO1f1O3g02ECS4up,2wlf1O2S4vO3pB1000pB1120O2Q10Q11Q12Q13Q12Q4rfTO1O2Q1;O3Q12Q4tQ11Q12Q1FQ12Q4rfVO1f1O3Q4vO3pB1000pB1120Q11Q1JQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tfUO1Q1bO5Q1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efUp,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tfUO1p,4workO5O6O6O2n0100000020001O2Q1KO3f0Q11Q12Q13Q12Q4rfVO1O2Q1;O3Q12Q4tQ11Q12Q1FQ12Q4rfYO1f1O3Q4vO3pB1000pB1120Q4rfXO1Q1MQ1^Q1JQ1KQ1JQ11Q1JQ1_f0Q1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efZp,3tblQ24p,4lensp,8lens_ofsp,5codesf1p,4workO5O6O6O2n0100000020001O2Q1KO3pB012@g02FUS4wp,2wlp,2HWp,2HLfHO4Q10Q10Q1=Q15Q17O1Q3Sp,2wlO1O2S4xQ1=Q3Sp,2wlO1Q1Np,2wlO1O2S4yO2S4zQ10Q1=Q15Q17O1Q1Gp,2wlQ3Sp,2wlO1O2O2S4{Q12Q10Q4sQ1Rf0Q3Sp,2wlO1O2S4|O2Q1SpB1000pB1120S4}O2S4~O2S50Q10Q4zQ4~Q11Q12Q3eg02GmS51p,2wlp,4bitsO2S52O3S53f0Q4zQ4~Q3vQ1Np,2wlO1p,4bitsO2Q3wQ1RQ1Np,2wlO1p,4bitsO2S54Q1=p,4bitsQ1Np,2wlO1O2S55Q3YQ1Np,2wlO1p,4bitsO2S56O3Q56Q1JQ3wQ54Q55Q11Q12Q1JQ12Q3YQ1JQ12f1Q1Np,2wlO1p,4bitsn0100000020000S57Q3Sp,2wlO1O2Q3Sp,2wlO1Q57n0100000020000g02I@S58g02I]p,4bitsQ1Np,2wlO1O2S59Q3Sp,2wlO1O2S5:O3f1Q54Q3vQ1Np,2wlO1Q3Sp,2wlO1O2Q3wQ1RQ1Np,2wlO1Q3Sp,2wlO1O2S5;Q4yQ3YQ1Np,2wlO1Q3Sp,2wlO1O2S5<O3Q5<Q1JQ3wQ5;Q4yQ11Q12Q1JQ12f1Q3Sp,2wlO1Q1Np,2wlO1n0100000020000Q5:O3f1Q5;Q2UQ2PQ2WQ2Xg02J:p,4bitsQ1Np,2wlO1O2S5=g02J\S5>Q10Q1Rp,4bitsQ1Np,2wlO1O2Q11Q12Q59p,4bitsO3O2Q10Q1=Q1Np,2wlO1p,4bitsO2S5?Q11Q12Q59Q1Np,2wlO1O3O2O2S5@Q59Q12g02K6f0Q3Sp,2wlO1O2S5AQ5>Q10Q4|Q11Q12Q58f0Q3Sp,2wlO1O2S5BQ3Sp,2wlO1O3O2Q10Q1=Q3Sp,2wlO1f0O2Q11Q12Q5Bf0O3O2O2S5CQ58f1Q3Sp,2wlO1O2S5DQ12Q3zQ3|Q41Q42p-0p-0p-0Q12Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q2yQ12Q2yQ12Q2yQ12Q2yQ12Q44f5Q2{Q12O1O4f5Q2zO4f5Q2{Q12O1O4f1Q2yQ12Q2yQ12Q2yQ12Q2\Q12f5O2S5Ef5Q2{Q12O1O4f5Q2{Q12O1O4f5Q2yQ12Q2{Q12O1f5Q3GO4S5FO4S5GO4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4@Q49Q2kO4Q2lO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ4lQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ2iQ4@O4Q2lO7S5HO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ47Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ4;Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2jQ12Q1@Q19O1O2S5IQ49Q2jQ12Q1:O2S5JO4Q2lO7O7S5KQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ4=Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5IQ3MQ5JO4Q2lO7O7S5LQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ4?Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5JQ49Q5IO4Q2lO7O7S5MQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4AQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ4BQ2nQ2`Q12O1Q2aQ2bQ2bQ2cf8O6S5NO7Q2qQ2bO1Q2nQ2`Q12O1Q2aQ2bQ2bQ2cf9O6S5OO8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012Gi2T4__x5pB012TpB012:pB012Qi2U4__p3pB012Up-0p-0p-0Q12Q12Q12Q12Q12Q1Rf1f0O2Q10f6Q30O2Q1=Q1>f4O2S5PQ3jQ1RQ1>f5O2Q1Rf7f6O2S5QO2S5RQ3jQ4IQ11Q12f8f7O3O2S5SQ3jQ1Rf7Q1>O2Q1Rf8f9O2S5TO2S5UQ11Q12f7Q1>O3S5VQ3QpB1000S5WQ10Q1=Q1>f8O2f=O2S5Xf?pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112:pB112QpB112Uf0Q11Q12Q3Sp,2wlO1f3O3Q1PQ4xQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1Q3Sp,2wlO1f9fBfQfUfVfZf_fkO@pB212;i2V6__sat6pB212Vi2W6__sat7pB212Wi2X2z5pB212Xi2Y2H5pB212Yi2Z2z4pB212Zi2[2H4pB212[pB212<pB212JpB012Of0O1Q4yQ2UQ2PQ2WQ2XQ5=Q5@Q59Q12Q5AQ5CQ5DQ12Q3zQ3|Q41Q42p-0p-0p-0p-0Q12Q12Q12Q12Q12Q12Q12Q12Q3?Q2ZQ3@Q3AQ12Q3BQ12Q2DO2g02KXS5YQ12g02LAQ12g02LbQ17O1O2S5ZQ3BQ12Q2EO2S5[O3O3Q3FO2S5\Q3?Q2ZQ5\Q3?Q2ZQ3@Q3AQ12Q3BQ12Q2IO2S5]Q3AQ12Q3BQ12Q2HO2S5^Q3DO3O3Q3FO2S5_Q3?Q2ZQ3@Q3AQ12Q5YQ12Q5ZQ5]O3Q3AQ12Q5YQ12Q5ZQ5^O3S5`Q3DO3O3Q3FO2S5aQ3?Q2ZQ5aQ3?Q2ZQ5_Q3?Q2ZQ3@Q3AQ12Q3BQ12Q2JO2S5bQ3AQ12Q5`Q3BQ12Q2GO2S5cO3O3Q3FO2S5dQ3?Q2ZQ5dQ3?Q2ZQ5dQ3?Q2ZQ5dQ3?Q2ZQ5dQ3?Q2ZQ5dQ2YQ2ZO1O3O3O3O3O3O3O3O3O3O3O3O3Q2[Q2ZO1Q2yQ12Q2yQ12Q2yQ12Q2yQ12Q2\Q12f6O2S5ef8Q2{Q12O1O4S5ff3Q2yQ12Q2\Q12f8O2S5gf8Q2{Q12O1O4S5hO4f2Q2yQ12Q2yQ12Q2\Q12f7O2S5if8Q2{Q12O1O4S5jf8Q44O4S5kO4f1Q2yQ12Q2{Q12O1f8Q2yQ12Q2{Q12O1f8Q5EO4S5lO4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cg02M@S5mQ2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2jQ12Q16Q16Q1@Q16Q17O1O1S5nO1S5oO1O2S5pQ49Q2jQ12Q2wO2S5qO4Q2lO7Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2|Q3MQ5qO4Q2lO7O7Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2nQ2`Q12O1Q2aQ2bQ2bQ2cf:O6S5rQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2|Q3MQ5pO4Q2lO7S5sO7O7S5tQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5mQ2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2jQ12Q18O2S5uQ49Q2kO4Q2lO7S5vQ2nQ2`Q12O1Q2aQ2bQ2bQ2cf;O6S5wO7Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2nQ2`Q12O1Q2aQ2bQ2bQ2cf<O6S5xQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5pQ3MQ2kO4Q2lO7S5yO7O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5qQ2iQ2kO4Q2lO7S5zQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ49Q5uO4Q2lO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ4cO4Q2lO7S5{Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ49Q4cO4S5|Q2lO7S5}Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5JQ49Q46O4Q2lO7O7S5~Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4cQ3MQ2hO4Q2lO7Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5JQ3MQ46O4Q2lO7O7S60Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4cQ49Q2hO4Q2lO7Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q46Q49Q5JO4Q2lO7O7S61Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ3NQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2mQ2nQ2`Q12O1Q2aQ2bQ2bQ2cf=O6S62O7Q2qQ2bO1Q4>O8O8O8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012Ti2\4__x6pB012\i2]4__x7pB012]i2^4__x8pB012^pB012:pB012QpB012Ui2_4__p4pB012_p-0p-0p-0p-0Q12Q12Q12Q12Q12Q12Q12Q12Q5>Q10Q5QQ11Q12f1f6O3O2Q10f8Q11Q12f1f7O3S63O2O2S64Q5>Q10Q1Rf3f1O2f:O2Q10f;Q11Q12f8f1O3S65O2O2Q1=f8f2O2S66Q1Rf3f5O2Q4KQ3jQ1RQ1>f8O2S67Q1Rf:f9O2O2S68Q3jQ11Q12f9Q1>O3S69Q11Q12f;f:O3O2S6:Q3jQ1Rf:Q1>O2Q1Rf;f<O2O2S6;Q11Q12f8Q1>O3S6<Q3QpB1000S6=Q10Q1=Q1>f9O2S6>fDO2Q11Q12f:f;O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112\pB112]pB112^pB112:pB112QpB112UpB112_f0Q1PQ5?Q11Q12f5p,4bitsO3Q1=Q3Sp,2wlO1f5O2S6?f5Q3Sp,2wlO1Q3oQ3mQ3Zp,2wlO1p,4bitsf3Q1Np,2wlO1f4f6f9f=fQfUfVfZf_fkOFpB212;pB212VpB212WpB212XpB212YpB212ZpB212[pB212<pB212JpB012Of0O1n200212@00000021100011000pB212RpB212@pB012>f0O1Q55Q3vp,4bitsQ3Sp,2wlO1O2Q3wQ1Rp,4bitsQ3Sp,2wlO1O2S6@Q1=Q3Sp,2wlO1p,4bitsO2S6AQ3Yp,4bitsQ3Sp,2wlO1O2S6BO3Q6BQ1JQ3wQ6@Q6AQ11Q12Q1JQ12f1Q3Sp,2wlO1p,4bitsn0100000020000Q5:O3f1Q6@Q2UQ2PQ2WQ2XQ5=Q5@Q59Q12Q5AQ5CQ5DQ12Q3zQ3|Q41Q42p-0p-0Q1Jp-0Q12Q12Q12Q12Q12Q12Q12Q12Q3?Q2ZQ3@Q3AQ12Q5[Q5YQ12Q5ZQ3BQ12Q2FO2O3O3Q3FO2S6CQ3?Q2ZQ6CQ3?Q2ZQ3@Q3AQ12Q3BQ12Q2AQ2AQ2AQ2LO1S6DO1S6EO1O2S6FQ3AQ12Q5YQ12Q5ZQ3BQ12Q6EO2S6GO3S6HQ3DO3S6IO3Q3FO2S6JQ3?Q2ZQ3@Q3AQ12Q6GQ3AQ12Q3BQ12Q2LO2S6KQ3AQ12Q5bQ3AQ12Q5cQ3DO3O3O3O3Q3FO2S6LQ3?Q2ZQ6LQ3?Q2ZQ6JQ3?Q2ZQ6JQ3?Q2ZQ3@Q3AQ12Q6GQ3AQ12Q3BQ12Q6DO2S6MQ3AQ12Q6KQ3AQ12Q3BQ12Q2KO2S6NQ3DO3O3S6OO3O3Q3FO2S6PQ3?Q2ZQ6PQ3?Q2ZQ6JQ3?Q2ZQ6JQ3?Q2ZQ6LQ3?Q2ZQ3@Q3AQ12Q6GQ6OO3Q3FO2S6QQ3?Q2ZQ3@Q3AQ12Q6FQ3AQ12Q6KQ6NO3O3Q3FO2S6RQ3?Q2ZQ6RQ3?Q2ZQ6QQ3?Q2ZQ6QQ3?Q2ZQ3@Q3AQ12Q6MQ3AQ12Q5^Q3CO3O3Q3FO2S6SQ3?Q2ZQ3@Q3AQ12Q6MQ3AQ12Q5cQ3CO3O3Q3FO2S6TQ3?Q2ZQ6QQ3?Q2ZQ6QQ3?Q2ZQ6TQ3?Q2ZQ6CQ3?Q2ZQ6CQ3?Q2ZQ3@Q6IQ3FO2S6UQ3?Q2ZQ6UQ3?Q2ZQ6UQ3?Q2ZQ6UQ3?Q2ZQ6UQ3?Q2ZQ6UQ3?Q2ZQ3@Q3AQ12Q6FQ3AQ12Q5YQ12Q5ZQ6KO3S6VQ5]O3O3Q3FO2S6WQ3?Q2ZQ6WQ3?Q2ZQ6WQ3?Q2ZQ6WQ3?Q2ZQ6WQ3?Q2ZQ6WQ2YQ2ZO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2[Q2ZO1Q2yQ12Q2yQ12Q2yQ12Q5ff3Q2yQ12Q5gf4Q2{Q12O1O4S6XO4f2Q2{Q12O1O4f1Q2yQ12Q2yQ12Q5jf8Q2{Q12O1O4S6Yf8Q5lO4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5mQ2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5pQ49Q2kO4Q2lO7Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2|Q3MQ2kO4Q2lO7O7Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ2iQ5pO4Q2lO7Q5sO7O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5mQ2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5uQ49Q4@O4Q2lO7Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5pQ3MQ5uO4Q2lO7O7Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4@Q2iQ5uO4Q2lO7Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5pQ3MQ4@O4Q2lO7O7O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5vQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ3PQ5HO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4;Q2qQ2bO1Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ5rQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4@Q3MQ3OO4S6ZQ2lO7O7O8Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cg02MdS6[Q2`Q12O1Q2aQ2bQ2bQ2dQ2`Q12O1Q2aQ2bQ2bg02NHS6\Q2eQ2`Q12O1Q2aQ2bQ2bQ6\Q4:Q2lO7Q5mQ2`Q12O1Q2aQ2bQ2bQ6\Q2nQ2`Q12O1Q2aQ2bQ2bQ6\f;O6Q3LQ2`Q12O1Q2aQ2bQ2bQ6\Q2eQ2`Q12O1Q2aQ2bQ2bQ6\Q6ZQ2lO7O6O7O7g02NhQ2`Q12O1Q2aQ2bQ2bQ6\O5S6]O6Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ47Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5KQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5LQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5MQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4AQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ4BQ5xO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q3OQ2iQ5uO4Q2lO7Q62O7Q2qQ2bO1Q4>O8O8O8O8O8O8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012\pB012]pB012^pB012:pB012QpB012UpB012_p-0p-0Q1Jp-0Q12Q12Q12Q12Q12Q12Q12Q12Q5>Q10Q1Rf7f0O2Q4]O2Q10Q1=f0f7O2Q63O2O2Q5>Q10Q1Rf3f4O2Q11Q12f8f3O3S6^O2Q10Q1=f4f3O2Q11Q12f8f4O3O2O2Q1Rf4f2O2Q10Q1=Q15Q17O1f3O2Q1=f3f6O2O2Q67Q10f=Q11Q12f8Q15Q17O1O3S6_O2pB1000Q11Q1JQ1_Q3YQ1>f9O2S6`Q3^f>Q3`Q1jf8Q15Q17O1O2O1S6aO2O2Q4PO3Q1=Q1>f:O2S6bQ3jQ1RQ1>f;O2Q1Rf=f<O2O2S6cQ3jQ11Q12f<Q1>O3Q11Q12f>f=O3O2S6dQ3jQ1Rf=Q1>O2Q1Rf>f?O2O2S6eQ11Q12f=Q1>O3Q3QpB1000S6fQ10Q1=Q1>f>O2S6gfEO2Q10Q1=Q15Q17O1f>O2fGO2Q11Q12f=f>O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112\pB112]pB112^pB112:pB112QpB112UpB112_f0Q1=p,4bitsQ1CO2S6hQ1PQ3_Q4Rf5Q3oQ3mQ3Zp,2wlO1Q1Np,2wlO1p,4bitsf3Q3Sp,2wlO1f4f6f9fBfLfMfQfUfVfZf_fkp,5HbitsOIpB212;pB212VpB212WpB212XpB212YpB212ZpB212[pB212<pB212JpB012Of0O1Q6AQ2UQ2PQ2WQ2XQ5=Q5@Q59Q12Q5AQ5CQ5DQ12Q3zQ3|Q41Q42p-0p-0Q1Jp-0p-0p-0Q12Q12Q12Q12Q12Q12Q12Q12Q3?Q2ZQ3@Q3AQ12Q6GQ3AQ12Q6MQ3AQ12Q6KQ3DO3S6iO3O3Q3FO2S6jQ3?Q2ZQ3@Q3AQ12Q6HQ3AQ12Q6VQ3AQ12Q5bQ3DO3O3O3Q3FO2S6kQ3?Q2ZQ6kQ3?Q2ZQ6jQ3?Q2ZQ6jQ3?Q2ZQ6kQ3?Q2ZQ6kQ3?Q2ZQ6jQ3?Q2ZQ6jQ3?Q2ZQ6kQ3?Q2ZQ6CQ3?Q2ZQ6CQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6SQ3?Q2ZQ6SQ3?Q2ZQ3@Q3AQ12Q6GQ6iO3Q3FO2Q3?Q2ZQ3@Q3AQ12Q6HQ3AQ12Q6VQ3DO3O3S6lQ3FO2Q3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ3@Q3AQ12Q6FQ6lO3Q3FO2S6mQ3?Q2ZQ3@Q3AQ12Q6FQ3AQ12Q6VQ6NO3O3Q3FO2S6nQ3?Q2ZQ6nQ3?Q2ZQ6mQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ6TQ3?Q2ZQ3@Q3AQ12Q6FQ3AQ12Q6VQ3AQ12Q6NQ5bO3O3O3Q3FO2S6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ3?Q2ZQ6oQ2YQ2ZO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2[Q2ZO1Q2yQ12Q2yQ12Q2yQ12Q5ff8Q5hO4f2Q5kO4f1Q2yQ12Q2{Q12O1f8Q2yQ12Q3Gf8Q5EO4O4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5tQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5mQ2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ49Q2jQ12Q1@Q5nO1O2S6pO4Q2lO7Q5yO7Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q6pQ2iQ2kO4Q2lO7Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5pQ3MQ6pO4Q2lO7O7O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5zQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ2iQ6pO4Q2lO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ5wQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q5qQ2iQ6pO4Q2lO7O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5}Q2qQ2bO1Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ5xQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q6pQ3MQ3OO4S6qQ2lO7O7O8Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ6[Q2`Q12O1Q2aQ2bQ2bQ2dQ2`Q12O1Q2aQ2bQ2bQ6\Q2eQ2`Q12O1Q2aQ2bQ2bQ6\Q5|Q2lO7Q5mQ2`Q12O1Q2aQ2bQ2bQ6\Q2nQ2`Q12O1Q2aQ2bQ2bQ6\f=O6Q3LQ2`Q12O1Q2aQ2bQ2bQ6\Q2eQ2`Q12O1Q2aQ2bQ2bQ6\Q6qQ2lO7O6O7O7Q6]O6Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5{Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5~Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ60Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ61Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ3LQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q6pQ3MQ2hO4Q2lO7O6S6rQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ6pO4Q2lO7S6sQ2nQ2`Q12O1Q2aQ2bQ2bQ2cf>O6O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ3PQ2nQ2`Q12O1Q2aQ2bQ2bQ2cf?O6O7Q2qQ2bO1Q4>O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012\pB012]pB012^pB012:pB012QpB012UpB012_i2`4__p5pB012`i2a4__p6pB012ap-0p-0Q1Jp-0p-0p-0Q12Q12Q12Q12Q12Q12Q12Q12Q64Q5>Q10Q1Rf1f3O2Q65O2Q10Q1=f3f1O2Q6^O2O2Q66Q1=f3f5O2Q10f=Q1=f:f6O2O2Q67Q10f@Q6_O2pB1000Q11Q1JQ1_Q6`Q3^fAQ6aO2O2Q4PO3Q6bQ6cQ6dQ6eQ6fQ10Q6gfHO2Q10Q1=Q15Q17O1f=O2fJO2Q11Q12f>f?O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112\pB112]pB112^pB112:pB112QpB112UpB112_pB112`pB112af0Q6hQ1PQ3_Q4RQ4xQ6?f5Q3Sp,2wlO1Q3oQ3mQ3Zp,2wlO1Q1Np,2wlO1f3p,4bitsf4f6f9f=fBfLfMfQfUfVfZf_fkp,5HbitsOLpB212;pB212VpB212WpB212XpB212YpB212ZpB212[pB212<pB212JpB012Of0O1n200212@00000021100011000pB212RpB212@pB012>f0O1n200212@00000021100011000pB212RpB212@Q53ei2b2_HpB012bpB012Pf1f0O2n2001000000121000000pB212>Q53Q1^Q12Q52Q12Q11Q1JQ1JQ1JQ1vp,2tyQ1wf0O1O2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ1wf0O1O2Q1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tablef0Q1Np,2wlO1O6Q1bQ22Q1nQ23Q3Sp,2wlO1p,5tablef0f[p,3tblQ24p,4lensp,8lens_ofsp,5codesf2p,4workO5O6O6O2n0100000020001Q1KO3pB0121g02OLp,2typ,4lensp,8lens_ofsp,5codesp,2llp,2wlp,4bitsp,6Hcodesp,5Hlensp,3Ellp,3Ewlg02Pep,5HbitsfIO>Q10Q1=Q3Sp,2wlO1Q52O2Q1=Q52Q1Np,2wlO1O2O2Q52Q12g02RWp,2wlp,2HWp,2HLf0f1fKO6Q4tQ1^Q12Q3lQ1Xf1O2S6tQ12Q11Q1JQ1JQ1JQ1vp,2tyf0O2Q1KQ1_Q1_Q1kQ1`Q1lp,5tablef0O2S6uQ1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tablef2Q1Np,2wlO1O6Q1bQ22Q1nQ23Q3Sp,2wlO1p,5tablef2f^p,3tblQ24p,4lensp,8lens_ofsp,5codesf5p,4workO5O6O6O2n0100000020001Q1KO3pB0121Q1vp,2tyQ6tO2Q1JQ4NQ11Q1JQ1vp,2tyQ3lQ1Xf2O2O2f0O3Q1JQ11Q1JQ1vp,2tyQ3lQ1Xf4O2S6vO2f0O3Q11Q1JQ1JQ1Jf1Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ3lQ1Xf5O2O2Q1nO2S6wO2S6xQ1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tablef5Q1Np,2wlO1O6Q1bQ22Q1nQ23Q3Sp,2wlO1p,5tablef5fap,3tblQ24p,4lensp,8lens_ofsp,5codesf8p,4workO5O6O6O2n0100000020001Q1KO3i2c3NE0pB112cf1Q11Q1JQ1vp,2tyQ3lQ1Xf3O2O2S6yQ1KO3Q2spB012cQ11Q1JQ6yQ4PO3S6zg02T0f4f5fOQ2SQ12f4O2f0O5Q1=Q6vQ1Yp,2tyO1O2S6{Q26Q1JQ6xQ1KQ27Q1kQ6wQ28Q3=Q11Q1JQ6wQ1KO3Q2;Q2<f0Q1>p,5tableQ2SQ12Q52O2S6|Q11Q12f6Q52O3S6}eS6~Q6}Q2UQ2PQ2WQ2XQ3yQ1Xf9O2S70Q3{Q6bQ1RQ1>Q3lQ1Xf;O2S71O2pB1000pB1000S72Q3}Q3~Q40Q1Xf<f1O3pB0000pB012FS73Q3}Q3~Q1=Q1>Q3lQ1Xf<O2S74O2pB1000pB112FS75Q3zQ3|Q41Q42Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q4_Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4eQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4gQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4jQ2qQ2bO1Q3>O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GQ12Q12Q12Q12Q3jQ1RQ1>f1O2Q1Rf3f2O2S76O2S77Q3jQ11Q12f2Q1>O3S78Q11Q12f4f3O3O2S79Q3jQ1Rf3Q1>O2Q1Rf4f5O2S7:O2S7;Q4DQ5PpB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112Gf0Q3oQ3mQ3Zp,2wlO1p,5tablefPfQfUp,6HtableO8pB212;pB212HpB212IpB212VpB212WpB212<pB212Ji2d8heq_rootpB212dO3pB212>Q2;Q2<f0Q1lp,5tableQ3lQ1Xf6O2S7<O2S7=Q1nQ6~Q6}Q2UQ2PQ2WQ2XQ70Q72Q73Q75Q3zQ3|Q41Q42p-0p-0Q12Q12Q12Q12Q12Q12Q12Q12Q12Q3?Q2ZQ3@Q3AQ12Q5^Q3EO3Q3FO2S7>Q3?Q2ZQ7>Q3?Q2ZQ7>Q2YQ2ZO1O3O3O3S7?Q2[Q2ZO1Q2yQ12Q2yQ12Q2yQ12Q2yQ12Q5gf9Q2{Q12O1O4f9Q2{Q12O1O4f2Q2yQ12Q2{Q12O1f9Q5eO4O4f1Q2yQ12Q2yQ12Q44f9Q2{Q12O1O4f3Q2yQ12Q2yQ12Q2\Q12f9O2f5Q2{Q12O1O4f9Q5iO4O4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2|Q2iQ2jQ12Q2vO2S7@O4Q2lO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q3OQ2iQ2jQ12Q1@Q2vO1O2O4Q2lO7S7AQ5wO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5{Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5~Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ60Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ61Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ6rQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ6sQ5xO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q3JQ12Q2kQ7@O3Q2iQ2jQ12Q1@Q17O1O2S7BO4Q2lO7Q2qQ2bO1Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q3JQ12Q2kQ2|O3Q2iQ7BO4Q2lO7O8O8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012\pB012]pB012^i2e4__x9pB012epB012:pB012Qp-0p-0Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1=f1f3O2Q10Q1=Q15Q17O1f9O2f:O2Q4KQ68Q6:Q6;Q11Q12f:Q1>O3Q3QpB1000Q10Q1=Q1>f;O2S7CfAO2Q1=Q1lf8f;O2f:O2Q1=Q1lf9f:O2f;O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112\pB112]pB112^pB112epB112:pB112Qf0Q1PQ1=f>Q1CO2f>Q3oQ3mQ3Zp,2wlO1Q1Np,2wlO1Q1Yp,2tyO1Q1nQ3lQ1Xf>O2S7Dp,5tablef9f=fLfPfQfUfZffp,3HTNODpB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dO3pB212>O4O3O4Q11Q1JQ1KQ6xO3Q32Q1JQ1KQ1JQ11Q1JQ1_f0Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tablef7Q1Np,2wlO1O6Q1bQ22Q1nQ23Q3Sp,2wlO1p,5tablef7fcp,3tblQ24p,4lensp,8lens_ofsp,5codesf:p,4workO5O6S7EO6O2Q1KO3pB012@Q1^Q12Q7<Q12Q11Q1JQ1}Q20g02Ugp,2typ,4lensp,8lens_ofsp,5tablef7Q1Np,2wlO1g00A3S7Ff0Q15Q17O1O2O7Q1bQ22Q1nQ7EO6Q1KO3pB0121Q1^Q1Mg02W?S7Gg02XTS7Hp,2wlp,2llO2p,4workO2S7IQ1MQ11Q1JQ1}Q20g02YnS7Jp,2typ,4lensp,8lens_ofsp,2wlp,5tablef7O6S7KQ1bQ22Q1ng00MRS7LQ1>Q1>Q3Sp,2wlO1p,5tablef7Q1>Q15Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1BO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7Mg00]RS7NQ15Q17O1f7O2Q1>fcp,3tblf0O<O6Q1KO3i2f1apB012fQ1^Q12Q7<Q12Q11Q1JQ1}Q20Q7KQ1bQ22Q1nQ7LQ1>Q1>Q3Sp,2wlO1p,5tablef7Q1>Q7Mf0Q1>fcp,3tblQ7IO<O6Q1KO3pB0121g02[>p,2wlp,2HWp,2HLfQO4Q1=Q15Q17O1Q1]p,2wlO1O2g02\Sf7f8fRfDQ2SQ12f7O2f3f@Q20Q1>Q7LQ1>Q1>Q3Sp,2wlO1p,5tablef7Q1>Q7MQ3lQ1Xf7O2S7OQ1>fcp,3tblQ7IO<S7PQ6|Q11Q12f7Q52O3S7QeS7RQ7QQ2UQ2PQ2WQ2XQ3yQ1Xf:O2S7SQ3{Q7CQ1RQ1>Q74O2pB1000pB1000S7TQ3}Q3~Q40Q1Xf=f1O3pB0000pB012FS7UQ3}Q3~Q1=Q1>Q3lQ1Xf=O2S7VO2pB1000pB112FS7WQ3zQ3|Q41Q42p-0Q12Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q2yQ12Q2yQ12Q2{Q12O1f5Q2yQ12Q2{Q12O1f5Q44O4S7XO4f1Q2yQ12Q5Ff5Q2yQ12Q2zf5Q5EO4O4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ3PQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4bQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4eQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4gQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4jQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ6rQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ6sQ4lO7S7YQ2qQ2bO1Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ2hO4Q2lO7S7ZQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ49Q2kO4Q2lO7O7O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012:p-0Q12Q12Q12Q12Q12Q4sQ4DQ4nQ4oQ4pQ4JQ4qQ10Q1=Q1>Q1>O2S7[Q1RQ1>f7O2S7\O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112:f0Q1PQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1Q1]p,2wlO1f8fMfQfRfVf[fgO=pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dS7]g02^Hp,2wlp,2HWp,2HLf7f8fRQ1>Q7]O8Q10Q11Q1Jg02_^S7^p,2wlf7Q1>O3S7_Q4PO3Q10Q11Q12g02a3S7`p,2wlf8Q1>O3S7aQ1>O3Q10Q11Q12g02bFS7bp,2wlf8Q1>O3S7cf8O3Q11Q12g02cYS7dp,2wlf8Q1>O3S7eQ3lQ1Xf8O2S7fO3O2O2pB1000Q11Q1JQ7_Q1KO3Q10Q1=Q7fQ7aO2Q10Q10Q1=Q15Q17O1Q7Fg02dlp,2wlQ1>O2S7gf8O2S7hO2Q1=Q7hQ7cO2O2Q10Q1=Q7cQ7FQ1Np,2wlO1f8O2O2Q10Q11Q12Q7eQ1lQ7aQ3lQ1XQ7cO2O2O3Q5>Q1=Q1Np,2wlO1Q1lf8Q7cO2S7iO2Q1=g02fAS7jQ1lg02f^S7kp,2wlf8Q1>O3Q15Q17O1O2g02h0S7lp,2wlf8O2O2Q3np,2wlQ7iO2O2O2O2O2O2O2pB1000O2Q10Q11Q1JQ7^p,2wlf8Q1>O3S7mQ4PO3Q10Q11Q12Q7`p,2wlf9Q1>O3S7nQ1>O3Q10Q11Q12Q7bp,2wlf9Q1>O3S7of9O3Q11Q12Q7dp,2wlf9Q1>O3S7pQ3lQ1Xf9O2S7qO3O2O2pB1000Q11Q1JQ7mQ1KO3Q10Q1=Q7qQ7nO2Q10Q10Q1=Q15Q17O1Q7FQ7gf9O2S7rO2Q1=Q7rQ7oO2O2Q10Q1=Q7oQ7FQ1Np,2wlO1f9O2O2Q10Q11Q12Q7pQ1lQ7nQ3lQ1XQ7oO2O2O3Q5>Q1=Q1Np,2wlO1Q1lf9Q7oO2S7sO2Q1=Q7jQ1lQ7kp,2wlf9Q1>O3Q15Q17O1O2Q7lp,2wlf9O2O2Q3np,2wlQ7sO2O2O2O2O2O2O2pB1000Q10Q11Q12Q1>g02iAp,2wlQ1>O2S7tO3S7uQ10Q11Q12Q1>Q1>O3S7vQ10Q11Q12Q3Sp,2wlO1Q7gO3S7wQ10Q11Q12p,5tableQ1lp,5tableQ7nO2O3Q10Q11Q12f9Q7oO3Q10Q11Q12Q1>g02jRS7xp,2wlf9Q1>O3O3Q10Q11Q12Q7Mg02keS7yp,2wlf9Q1>O3O3Q10Q11Q12Q7qQ7pO3Q10Q11Q12Q13Q12feO2Q1;O3Q10Q12Q4tQ11Q12Q1FQ12fgf1O3g02m7S7zp,2wlQ1>f1O3S7{O3pB1000pB1120Q12Q10Q1?Q1Rf0Q1]p,2wlO1O2O2S7|Q11Q12Q1FQ12Q7If1O3g02nIS7}p,2wlp,2llf1O3S7~O3pB1000i2g1jpB112gS80O2O2O2O2O2O2O2O2O2O2f0Q11Q1JQ7^p,2wlf:Q1>O3Q4PO3Q10Q11Q12Q7`p,2wlf;Q1>O3Q1>O3Q10Q11Q12Q7bp,2wlf;Q1>O3f;O3Q11Q12Q7dp,2wlf;Q1>O3Q71O3O2O2pB1000Q11Q1JQ7^p,2wlf;Q1>O3Q1KO3Q10Q1=Q74Q7`p,2wlf<Q1>O3S81O2Q10Q10Q1=Q15Q17O1Q7FQ7gf<O2S82O2Q1=Q82Q7bp,2wlf<Q1>O3S83O2O2Q10Q1=Q83Q7FQ1Np,2wlO1f<O2O2Q10Q11Q12Q7dp,2wlf<Q1>O3Q1lQ81Q3lQ1XQ83O2O2O3Q5>Q1=Q1Np,2wlO1Q1lf<Q83O2S84O2Q1=Q7jQ1lQ7kp,2wlf<Q1>O3Q15Q17O1O2Q7lp,2wlf<O2O2Q3np,2wlQ84O2O2O2O2O2O2O2pB1000Q1^Q12Q3Sp,2wlO1Q12Q11Q1JQ3Yf=f0O2Q4PO3pB0121Q12Q12Q10Q11Q1JQ3Yf1f0O2Q4PO3Q30pB1000Q2~Q11Q1JQ3Yf2f1O2Q4PO3pB1000S85Q30Q11Q1JQ3Yf3f2O2Q4PO3pB1000g02o\f1f0O2f0n2001000000120000000pB0124pB0125Q12Q12Q85pB1124pB1125f0f=Q3Sp,2wlO1Q6|Q11Q12f=Q52O3S86eQ86Q2UQ2PQ2WQ2XQ3yQ1Xf@O2Q3{Q1=Q1>fAO2Q1RQ1>Q3lQ1XfBO2S87O2pB1000pB1000Q3}Q3~Q40Q1XfCf1O3pB0000pB012FQ3}Q3~Q1=Q1>Q3lQ1XfCO2S88O2pB1000pB112FQ3zQ3|Q41Q42p-0p-0Q12Q12Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q2yQ12Q2yQ12Q2yQ12Q2yQ12Q5Ef6Q2{Q12O1O4f6Q3GO4f2Q2{Q12O1O4f1Q2yQ12Q2yQ12Q2yQ12Q5ef6Q2{Q12O1O4f6Q2{Q12O1O4f6Q2yQ12Q2{Q12O1f6Q44O4O4O4S89Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2}Q5NO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ47Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5KQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5LQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5MQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4AQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ4BQ5OO7S8:Q2qQ2bO1Q2}O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012\pB012:pB012Qp-0p-0Q12Q12Q12Q12Q12Q12Q10Q2~f6O2Q5PQ5RQ5SQ5UQ5WQ5XQ1=f7f8O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112\pB112:pB112Qf0Q1PQ1=fEQ1Np,2wlO1O2Q3oQ3mQ3Zp,2wlO1Q1Np,2wlO1fEQ3Sp,2wlO1fFfSfWfXf\fafmO?pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dO3pB212>Q7gg030<S8;p,2wlp,2HWp,2HLfWO4O6Q11Q1JQ7^p,2wlf<Q1>O3Q4PO3S8<eQ8<f2f0O1Q10Q11Q12Q7`p,2wlf=Q1>O3Q1>O3Q10Q11Q12Q7bp,2wlf=Q1>O3f=O3Q11Q12Q7dp,2wlf=Q1>O3Q7VO3O2O2Q10Q11Q12Q7`p,2wlf>Q1>O3Q1>O3Q10Q11Q12Q7bp,2wlf>Q1>O3f>O3Q11Q12Q7dp,2wlf>Q1>O3Q7DO3O2Q10Q7uQ10Q7vQ10Q7wQ10Q11Q12p,5tableQ1lp,5tableQ7`p,2wlf?Q1>O3O2O3Q10Q11Q12f?Q7bp,2wlf?Q1>O3O3Q10Q11Q12Q1>Q7xp,2wlf?Q1>O3O3Q10Q11Q12Q7MQ7yp,2wlf?Q1>O3O3Q10Q11Q12Q3lQ1Xf?O2S8=Q7dp,2wlf?Q1>O3O3Q10Q11Q12Q13Q12fkO2Q1;O3Q10Q12Q4tQ11Q12Q1FQ12fmf1O3Q7{O3pB1000pB1120Q80O2O2O2O2O2O2O2O2O2O2f0Q11Q12Q7`p,2wlf@Q1>O3Q1>O3Q10Q11Q12Q7bp,2wlfAQ1>O3fAO3Q11Q12Q7dp,2wlfAQ1>O3Q3lQ1XfAO2O3O2Q10Q11Q12Q7bp,2wlfBQ1>O3fBO3Q11Q12Q7dp,2wlfBQ1>O3Q87O3Q10Q7uQ10Q7vQ10Q7wQ10Q11Q12p,5tableQ1lp,5tableQ7`p,2wlfCQ1>O3O2O3Q10Q11Q12fCQ7bp,2wlfCQ1>O3O3Q10Q11Q12Q1>Q7xp,2wlfCQ1>O3O3Q10Q11Q12Q7MQ7yp,2wlfCQ1>O3O3Q10Q11Q12Q88Q7dp,2wlfCQ1>O3O3Q10Q11Q12Q13Q12foO2Q1;O3Q10Q12Q4tQ11Q12Q1FQ12fqf1O3Q7{O3pB1000pB1120Q80O2O2O2O2O2O2O2O2O2O2f0Q11Q12Q7bp,2wlfDQ1>O3fDO3Q11Q12Q7dp,2wlfEQ1>O3Q3lQ1XfEO2O3Q1^Q12Q1>Q12Q10Q7uQ10Q7vQ10Q7wQ10Q11Q12p,5tableQ6uO3Q10Q11Q12fGQ7bp,2wlfGQ1>O3O3Q10Q11Q12Q1>Q7xp,2wlfGQ1>O3O3S8>Q10Q11Q12Q7MQ7yp,2wlfGQ1>O3O3S8?Q10Q11Q12Q3lQ1XfGO2S8@Q7dp,2wlfGQ1>O3O3Q10Q11Q12Q13Q12fsO2Q1;O3Q10Q12Q4tQ11Q12Q1FQ12fuf1O3Q7{O3pB1000pB1120Q80O2O2S8AO2O2O2S8BO2O2O2O2O2pB0121Q1^Q12fFQ12Q10Q7uQ10Q7vQ10Q7wQ10Q11Q12p,5tableQ1lp,5tableQ1>O2O3S8CQ10Q11Q12fGf0O3Q8BO2O2O2O2O2pB0121Q1^Q12Q3lQ1XfFO2S8DQ12Q10Q7uQ10Q7vQ10Q7wQ10Q8CQ10Q11Q12fGfGO3S8EQ10Q8>Q10Q8?Q10Q11Q12Q8@f0O3Q8AO2O2O2O2O2O2O2O2pB0121Q1^Q1JQ4PQ1JQ10Q7uQ10Q7vQ10Q7wQ10Q8CQ10Q8EQ10Q11Q12Q1>Q1JQ12f0fGQ1>n0100000020000O3Q10Q11Q12Q7MQ1JQ12f0g031SfGQ7kp,2wlfGQ1>O3O2Q7Mn0100000020001O3Q10Q11Q12Q8@Q8@O3Q8AO2S8FO2O2O2O2O2O2O2pB012@Q1^Q12Q3Sp,2wlO1Q12Q10Q7uQ10Q7vQ10Q11Q12Q3Sp,2wlO1f0O3Q10Q8CQ10Q8EQ10Q7vQ10Q11Q12Q7MQ7MO3S8GQ8FO2O2O2O2O2O2O2pB0121Q28Q7uQ10Q7vQ10Q11Q12Q3Sp,2wlO1Q3Sp,2wlO1O3S8HQ10Q8CQ10Q11Q12fFfFO3S8IQ10Q7vQ10Q8GQ10Q11Q12Q8DQ8DO3S8JQ10Q11Q12Q13Q12frO2Q1;O3S8KQ10Q12Q4tQ11Q12Q1FQ12ftf1O3S8LQ7{O3pB1000pB1120S8MQ80O2S8NO2S8OO2S8PO2S8QO2S8RO2S8SO2S8TO2S8UO2Q2SQ12Q7tO2Q28Q7vQ8UQ2SQ12Q1>O2S8VQ28Q8HQ8TQ2SQ12Q3Sp,2wlO1O2Q28Q8CQ8SQ6|Q11Q12fFQ52O3S8WeS8XQ8WQ2UQ2PQ2WQ2XQ3yQ1XfIO2S8YQ3{Q1=Q1>fJO2Q1RQ1>Q3lQ1XfKO2O2pB1000pB1000S8ZQ3}Q3~Q40Q1XfLf1O3pB0000pB012FS8[Q3}Q3~Q1=Q1>Q3lQ1XfLO2O2pB1000pB112FS8\Q3zQ3|Q41Q42Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q4_Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4eQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4gQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4jQ2qQ2bO1Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ3MQ3JQ12Q2kQ2hO3O4Q2lO7O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GQ12Q12Q12Q12Q77Q79Q7;Q11Q12f3Q1lf3Q1>O2O3pB1000pB1000pB1000pB1129pB112?pB112ApB112Gf0Q3oQ3mQ3Zp,2wlO1p,5tablef`fafeO7pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dQ28Q8IQ8RQ2SQ12fFO2Q28Q7vQ8QQ8VQ28Q8GQ8PQ2SQ12Q7MO2Q28Q8JQ8OQ2SQ12Q8DO2Q28Q8KQ8NQ8XQ8WQ2UQ2PQ2WQ2XQ8YQ8ZQ8[Q8\Q3zQ3|Q41Q42p-0p-0Q12Q12Q12Q12Q12Q12Q3?Q2ZQ3@Q3AQ12Q5YQ12Q5ZQ3CO3Q3DO3Q3FO2S8]Q3?Q2ZQ8]Q3?Q2ZQ8]Q2YQ2ZO1O3O3O3Q2[Q2ZO1Q2yQ12Q2yQ12Q2{Q12O1f6Q2yQ12Q2yQ12Q5ef2Q2{Q12O1O4f6Q44O4O4f1Q2yQ12Q2yQ12Q2{Q12O1f6Q3GO4f6Q2yQ12Q2{Q12O1f6Q5EO4O4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q3OQ2iQ5qO4Q2lO7Q5NO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4bQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4eQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4gQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4jQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ3LQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2jQ12Q5oO2S8^Q3MQ2hO4Q2lO7O6Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ8^O4Q2lO7Q5OO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ3MQ2gQ12Q1;O2O4Q2lO7S8_Q2qQ2bO1Q8_O8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012\pB012:pB012Qp-0p-0Q12Q12Q12Q12Q12Q12Q10Q1=Q15Q17O1f5O2S8`f6O2Q4DQ4nQ4oQ4pQ4JQ10Q4Kf=O2Q11Q12f7Q1;O3Q11Q12f8Q1;O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112\pB112:pB112Qf0Q1PQ1=fNQ1CO2fNQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1Q13Q12fzO2fMf\f`fafefjfvf|O@pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dQ28Q8MQ80Q12Q4tQ1^Q12Q1HQ12Q11Q12f0Q7zp,2wlQ1>f2O3O3pB0121Q1^Q12Q3Sp,2wlO1Q12Q11Q12Q1Gp,2wlf2O2S8aQ1JQ12Q3Yf2f0O2Q1>Q1JQ12Q1jf2f0O2Q7FQ8ag032ep,2wlQ1>O2S8bO2Q8an0100000020000n0100000020000O3pB0121Q4wp,2wlp,2HWp,2HLfcO4Q50Q10Q4zQ4~Q11Q12Q1Gp,2wlf3O2S8cQ1JQ12Q3Yf3Q3Sp,2wlO1O2Q1>Q1JQ12Q1jf3Q3Sp,2wlO1O2Q7FQ8cQ8bO2Q8cn0100000020000n0100000020000O3f0Q4zQ4~Q10Q4{Q4}Q11Q12Q1Gp,2wlf7O2S8dQ1JQ12Q3Yf7Q3Sp,2wlO1O2Q1>Q1JQ12Q1jf7Q3Sp,2wlO1O2Q7FQ8dQ8bO2Q8dn0100000020000n0100000020000O3f0Q4{Q4}Q1^Q12Q3Sp,2wlO1Q12Q11Q12Q1Gp,2wlf;O2S8eQ1JQ12Q3Yf;Q3Sp,2wlO1O2S8fQ1>Q1JQ12Q1jf;Q3Sp,2wlO1O2S8gQ7FQ8eQ7FQ1>Q4up,2wlf0O2O2O2Q8en0100000020000n0100000020000O3pB0121Q1^Q12Q1>Q12Q11Q12Q8eQ1JQ12Q8fQ1>Q1JQ12Q8gQ7FQ8eQ7FQ1>f0O2O2Q8en0100000020000n0100000020000O3pB0121Q3vf:Q3Sp,2wlO1O2Q3wQ1Rf:Q3Sp,2wlO1O2Q1=Q3Sp,2wlO1f:O2Q3Yf:Q3Sp,2wlO1O2S8hO3Q8fQ1JQ3wQ1Rf<Q3Sp,2wlO1O2Q1=Q3Sp,2wlO1f<O2Q11Q12Q1Gp,2wlf>O2S8iQ1JQ12f1Q1>Q1JQ12Q1jf>Q3Sp,2wlO1O2S8jQ7FQ8iQ7FQ1>Q1>O2S8kO2Q8in0100000020000n0100000020000O3f1Q1Rf=Q3Sp,2wlO1O2f4f>Q6|Q11Q12fUQ52O3S8leQ8lQ2UQ2PQ2WQ2XQ3yQ1XfXO2Q3{Q1=Q1>fYO2Q1RQ1>Q3lQ1XfZO2O2pB1000pB1000Q3}Q3~Q40Q1Xf[f1O3pB0000pB012FQ3}Q3~Q1=Q1>Q3lQ1Xf[O2O2pB1000pB112FQ3zQ3|Q41Q42p-0p-0Q12Q12Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q89Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4<Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ3PQ5NO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ47Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5KQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5LQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5MQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4AQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ8:Q2qQ2bO1Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ3PQ4<O7O8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012\pB012:pB012Qp-0p-0Q12Q12Q12Q12Q12Q12Q1Rf0f1O2Q10Q1=Q15Q17O1f1O2f7O2Q1=Q1>f5O2Q3jQ1RQ1>f6O2Q1Rf8f7O2O2Q3jQ5VQ11Q12f9f8O3O2Q3jQ1Rf8Q1>O2Q1Rf9f:O2O2Q6=Q10Q6>f>O2Q10Q1=Q15Q17O1f8O2S8mQ5TO2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112\pB112:pB112Qf0Q1PQ1=fFQ1CO2Q3oQ3mQ3Zp,2wlO1Q1Np,2wlO1Q3Sp,2wlO1fFf8fEfkfofpftfyp+01FO@pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dO2pB012>f0O1Q1=Q3Sp,2wlO1f=O2Q37f>Q3Sp,2wlO1O2Q38Q11Q12f>Q3Sp,2wlO1O3Q8jO2Q1jf?Q3Sp,2wlO1O2Q1JQ38Q11Q12f@Q3Sp,2wlO1O3Q11Q12Q1Gp,2wlfBO2S8nQ1JQ12f1Q7FQ8nQ8kO2Q8nn0100000020000O3f1Q11Q12fAQ3Sp,2wlO1O3S8og034;S8pQ2[Q12O1p,2llg034]p,4lensp,8lens_ofsp,5codesO3S8qQ2[Q12O1Q11Q2[Q12O1f0Q8qO3Q11Q2[Q12O1p,2wlg0365S8rf1O1O3g037IS8sp,2tyf2p,4bitsO3g038^S8tp,4lensp,8lens_ofsp,5codesf3p,2wlp,6Hcodesp,5Hlensf2f1O9Q12Q1=Q1>Q1Gp,2wlf0O2O2pB1120S8ug03:1S8vp,4lensp,8lens_ofsp,5codesf4p,2wlp,6Hcodesp,5Hlensf3f2O9Q2Mg03;DS8wp,4lensp,8lens_ofsp,5codesf5p,2wlp,6Hcodesp,5Hlensf4f3O9g03<XS8xQ12Q12Q1EpB0120S8yf5O3Q11Q12Q1Gp,2wlfIO2S8zQ7FQ8zQ8kO2O3i2h4Hll'pB212hi2i2HLpB212ii2j2HWpB212ji2k3HtypB112ki2l3EwlpB112li2m3EllpB012mi2n2llpB012nQ11Q2[Q12O1p,2wlQ8rQ8qO1S8{O3Q8sp,2tyQ8qp,4bitsO3Q8tp,4lensp,8lens_ofsp,5codesQ8qp,2wlp,6Hcodesp,5HlensQ2SQ2[Q12O1Q8qO2S8|f1O9Q8uQ8vp,4lensp,8lens_ofsp,5codesQ8qp,2wlp,6Hcodesp,5HlensQ8|f2O9Q2MQ8wp,4lensp,8lens_ofsp,5codesQ8qp,2wlp,6Hcodesp,5HlensQ8|f3O9Q8xQ12Q8yQ8qO3S8}Q8pQ2[Q12O1p,2wlQ8{Q2[Q12O1Q11Q2[Q12O1f0Q8{O3Q8wp,4lensp,8lens_ofsp,5codesQ8qf1p,6Hcodesp,5HlensQ8|f0O9Q8}Q8vp,4lensp,8lens_ofsp,5codesQ8qf2p,6Hcodesp,5HlensQ8|f1O9Q11Q2>Q2?Q12f2O2Q2LO3Q8tp,4lensp,8lens_ofsp,5codesQ8qf3p,6Hcodesp,5HlensQ8|f2O9Q12Q1=Q1>Q1Gf4f0O2O2pB1120Q12Q1EQ11Q12Q1FQ12p+01Rf1O3Q1Gf6f1O2O3pB1000pB1120Q10Q1=Q1>Q1Nf5O1O2Q1=Q1Nf5O1Q1CO2O2Q12Q1RQ1Nf7O1f0O2Q11Q12Q1Gf8f1O2Q1>O3pB1000pB1120Q1=Q15Q17O1Q1Nf7O1O2Q1=Q15Q17O1Q1Gf8Q1Nf8O1O2O2pB1000Q1=Q1]f8O1p,5codesO2Q3KQ11Q12Q1Nf9O1Q1>O3O1Q1=Q15Q17O1Q1Nf:O1O2Q3jQ1RQ3Zf;O1Q1>O2Q1RQ3lQ1XQ1Nf;O1O2Q3nf;Q1Nf;O1O2O2O2Q3jQ11Q12Q3Zf<O1Q1>O3Q11Q12Q3nf<Q1Nf<O1O2Q3lQ1XQ1Nf<O1O2O3O2Q3jQ1RQ1>Q3Zf=O1O2Q1RQ3nf=Q1Nf=O1O2Q3lQ1XQ1Nf=O1O2O2O2Q1=Q1>Q3Zf>O1O2Q1=Q3nf?Q1Nf?O1O2Q3lQ1XQ1Nf?O1O2O2Q11Q1JQ1_Q3YQ1>Q3Zf@O1O2Q3^Q3_Q3`Q1jQ1Nf@O1Q15Q17O1O2O1O2O2Q4PO3Q1RQ1>Q3ZfAO1O2Q10Q4RQ11Q12Q1NfBO1Q15Q17O1O3O2pB1000Q12Q4tQ11Q12Q1FQ12fvf1O3Q4ufDf1O2O3pB1000pB1120Q51fCp,4bitsO2Q12Q11Q12Q1xp,4bitsQ1NfDO1Q3SfDO1O3f0O3Q10Q1=Q3SfEO1f1O2Q1=f1Q1NfEO1O2O2Q10Q3RQ1=f2Q1CO2O2S8~Q6zQ6{Q1=Q15Q17O1Q1]fIO1O2Q11Q1JQ7^fJf6Q1>O3Q4PO3Q10Q11Q12Q7`fKf7Q1>O3Q1>O3Q10Q11Q12Q7bfKf7Q1>O3f7O3Q11Q12Q7dfKf7Q1>O3Q7OO3O2O2pB1000Q11Q1JQ7^fKf7Q1>O3Q4PO3Q11Q12Q7`fLf8Q1>O3Q1>O3Q11Q12Q7bfMf9Q1>O3f9O3Q11Q12Q7dfNf:Q1>O3Q3lQ1Xf:O2S90O3Q10Q1=Q15Q17O1Q3SfOO1O2Q1=Q3SfOO1Q1NfOO1O2O2Q1=Q15Q17O1Q1GfPQ3SfPO1O2O2Q12Q10Q4sQ1Rf0Q3SfRO1O2O2Q11Q12Q1GfSf1O2Q1>O3pB1000pB1120Q1=Q3SfRO1fjO2Q11Q12fkQ3SfSO1O3Q11Q12Q1GfTflO2S91Q7FQ91Q8kO2O3i2o1epB112opB112>i2p1DpB112ppB112NpB112Pi2q2U0pB112qi2r2C0pB112ri2s2N0pB112si2t2HSpB112ti2u2LIpB112ui2v2NPpB112vi2w3RRmpB112wpB112ci2x3RR2pB112xi2y2RRpB112yi2z2ERpB112zi2{4rootpB212{i2|2OCpB112|i2}4HincpB112}pB112Ki2~2HKpB112~pB112=i303LS3pB1130i313LS2pB1131i323LS1pB1132i333HM1pB1133pB112Bi344NZC0pB1134i352M3pB1135i362M2pB1136i372M1pB1137i382CCpB1138pB212jpB212ipB212hpB012li392wlpB0139Q8wp,4lensp,8lens_ofsp,5codesQ8qQ8{p,6Hcodesp,5HlensQ8|Q2SQ2[Q12O1Q8{O2S92O9Q8}Q8vp,4lensp,8lens_ofsp,5codesQ8qQ8{p,6Hcodesp,5HlensQ8|Q92O9Q11Q2>Q2?Q12Q8{O2S93Q2LO3S94Q8tp,4lensp,8lens_ofsp,5codesQ8qQ8{p,6Hcodesp,5HlensQ8|Q92O9Q12Q1=Q1>Q1GQ8{f0O2O2pB1120Q12Q1EQ11Q12Q1FQ12p+01Pf1O3Q1GQ8{f1O2S95O3pB1000pB1120Q10Q1=Q1>Q1NQ8{O1S96O2S97Q1=Q96Q1CO2O2Q12Q1RQ96f0O2Q11Q12Q95Q1>O3S98pB1000pB1120Q1=Q15Q17O1Q96O2S99Q1=Q15Q17O1Q1GQ8{Q96O2O2pB1000Q1=Q1]Q8{O1S9:p,5codesO2Q3KQ11Q12Q96Q1>O3O1Q99Q3jQ1RQ3ZQ8{O1S9;Q1>O2Q1RQ3lQ1XQ96O2S9<Q3nQ8{Q96O2S9=O2O2Q3jQ11Q12Q9;Q1>O3Q11Q12Q9=Q9<O3O2Q3jQ1RQ1>Q9;O2S9>Q1RQ9=Q9<O2O2Q1=Q1>Q9;O2Q1=Q9=Q9<O2Q11Q1JQ1_Q3YQ1>Q9;O2Q3^Q3_Q3`Q1jQ96Q15Q17O1O2O1O2O2Q4PO3Q9>Q10Q4RQ11Q12Q96Q15Q17O1O3O2pB1000Q12Q4tQ11Q12Q8LQ4uQ8{f1O2O3pB1000pB1120Q51Q8{p,4bitsO2S9?Q12Q11Q12Q1xp,4bitsQ96Q3SQ8{O1S9@O3f0O3Q10Q1=Q9@f1O2S9AQ1=f1Q96O2O2Q8~Q6zQ6{Q1=Q15Q17O1Q9:O2Q11Q1JQ7^Q8{f6Q1>O3Q4PO3Q10Q11Q12Q7`Q8{f7Q1>O3Q1>O3Q10Q11Q12Q7bQ8{f7Q1>O3f7O3Q11Q12Q7dQ8{f7Q1>O3Q7OO3O2O2pB1000Q11Q1JQ7^Q8{f7Q1>O3Q4PO3Q11Q12Q7`Q8{f8Q1>O3Q1>O3Q11Q12Q7bQ8{f9Q1>O3f9O3Q11Q12Q7dQ8{f:Q1>O3Q90O3Q10Q1=Q15Q17O1Q9@O2S9BQ1=Q9@Q96O2O2Q1=Q15Q17O1Q1GQ8{Q9@O2S9CO2Q12Q10Q4sQ1Rf0Q9@O2O2Q98pB1000pB1120Q1=Q9@fhO2Q11Q12fiQ9@O3Q1^Q12Q9@Q12Q4tQ9AQ11Q12Q1GQ8{f2O2S9DQ7FQ9DQ8kO2O3pB112>i3:2HlpB113:pB0120Q10Q9BQ1=Q9@Q1CO2O2Q1=Q9@Q9@O2Q2SQ12Q9?O2Q11Q12fBQ9?O3S9EeQ9EQ2=Q94Q11Q12Q2NQ93O1S9FQ1;O3S9GQ2QQ2>Q12Q11Q2>O1Q2NQ11Q12O1Q2RQ93Q9FQ2SQ12Q9FO2Q2LQ1;Q2TO<fTO4Q9GQ2VQ93O1Q1=Q1>Q9FO2Q3yQ1XQ96O2Q3{Q97Q1RQ1>Q9<O2pB1000pB1000Q3}Q3~Q40Q1XQ96f1O3pB0000pB012FQ3}Q3~Q1=Q1>Q9<O2pB1000pB112FQ3yQ1XfGO2Q3{Q1=Q1>fHO2Q1RQ1>Q3lQ1XfIO2O2pB1000pB1000Q3}Q3~Q40Q1XfJf1O3pB0000pB012FQ3}Q3~Q1=Q1>Q3lQ1XfJO2O2pB1000pB112FQ12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q4_Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ4hQ4dO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ4fQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q4cQ3MQ46O4Q2lO7O7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ48Q2`Q12O1Q2aQ2bQ2bQ2cQ4aQ4iO7Q2qQ2bO1Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ3Mg03=9S9HQ12Q2kQ9HQ12Q2hQ2hO3O3O4Q2lO7O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GQ12Q12Q12Q12Q3jQ1Rf1Q1>O2Q76O2Q3jQ78Q11Q12f3f4O3O2Q3jQ1RQ1>f3O2Q7:O2Q11Q12f3Q7Ff3Q8kO2O3pB1000pB1000pB1000pB1129pB112?pB112ApB112Gf0Q9<Q9=Q9;Q9CfRfQfPO7pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dpB012>pB013:fjf0fif1O8pB012opB012>pB012ppB012NpB012PpB012qpB012rpB012spB012tpB012upB012vpB012wpB012cpB012xpB012ypB012zpB212{pB012|pB012}pB012KpB012~pB012=pB0130pB0131pB0132pB0133pB012BpB0134pB0135pB0136pB0137pB0138pB212jpB212ipB212hf4p+01Lp+01Gp+01Cp+01Bp+01@fzfyfufqfpflfkfhfgfbf`f_f]fZfYfWfSfQfMfIfHfBf>f=f9f5OUpB212hpB212ipB212jpB012kpB012lp,3Ellp,3Ewlp,3HtyO8pB012of0O1Q3KQ8oO1Q2SQ12Q8nO2pB0123f0O1i3;1rn10212@13;00021112o10123pB212@pB213;pB012>f0O1n200212@00000021100011000pB212RpB212@Q4up,2wlQ3Sp,2wlO1O2g03=\p,2wlp,2HWp,2HLQ3Sp,2wlO1Q6|Q11Q12fQQ52O3S9IeS9JQ9IQ2UQ2PQ2WQ2XQ3yQ1XfTO2S9KQ3{Q1=Q1>fUO2Q1RQ1>Q3lQ1XfVO2O2pB1000pB1000S9LQ3}Q3~Q40Q1XfWf1O3pB0000pB012FS9MQ3}Q3~Q1=Q1>Q3lQ1XfWO2O2pB1000pB112FS9NQ3zQ3|Q41Q42p-0p-0Q12Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q2yQ12Q5Gf1Q2yQ12Q2{Q12O1f5Q2yQ12Q2zf5Q44O4O4O4S9OQ2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ3PQ4lO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5{Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5~Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ60Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ61Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ6rQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ6sQ5NO7Q2qQ2bO1Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ3PQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ2iQ2kO4Q2lO7O7O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012:pB012Qp-0p-0Q12Q12Q12Q12Q12Q10Q4sf5O2Q4DQ4nQ4oQ4pQ4JQ10Q4Kf<O2Q10Q1=Q15Q17O1f7O2Q1=f7f7O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112:pB112Qf0Q1PQ4yQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1Q3Sp,2wlO1f=fgfkflfpfup+01BO>pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dQ9JQ9IQ2UQ2PQ2WQ2XQ9KQ9LQ9MQ9NQ3zQ3|Q41Q42p-0Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q4_Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4eQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4gQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4jQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ3NQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4kQ2qQ2bO1Q3PO8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012:p-0Q12Q12Q12Q12Q77Q79Q7;Q11Q12f3Q1>O3S9PQ3QpB1000Q10Q5Pf8O2Q8`pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112:f0Q1PQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1fkflfpfup+01BO:pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dO6O6Q7gQ8;p,2wlp,2HWp,2HLflO4O6Q11Q12Q1Gp,2wlf:O2S9QQ1JQ12Q8hQ1>Q1JQ12Q1jf:Q3Sp,2wlO1O2Q7FQ9QQ8bO2Q9Qn0100000020000n0100000020000O3epB012ppB012Nf1f0O2n2001000000121000000pB012>pB012Pf1f0O2n2001000000121000000pB212>Q7gQ8;p,2wlp,2HWp,2HLfcO4O6Q11Q12Q1HQ7{O3eQ8Lfuf1Q6|Q11Q12fHQ52O3S9ReQ9RQ2UQ2PQ2WQ2XQ3yQ1XfKO2Q3{Q1=Q1>fLO2Q1RQ1>Q3lQ1XfMO2O2pB1000pB1000Q3}Q3~Q40Q1XfNf1O3pB0000pB012FQ3}Q3~Q1=Q1>Q3lQ1XfNO2O2pB1000pB112FQ3zQ3|Q41Q42p-0Q12Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q9OQ2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ3PQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ2iQ2gQ12Q1CO2O4Q2lO7S9SO7S9TQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5{Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5~Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ60Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ61Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ6rQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ7YQ2qQ2bO1Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2mQ9SO7O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012:p-0Q12Q12Q12Q12Q12Q4tQ4DQ4nQ4oQ4pQ4JQ4qQ10Q4KQ1=f7Q1CO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112:f0Q1PQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1f9f8f^fbfcfgflfxO=pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dO2O6pB013:pB0120Q12Q7|Q1^Q2[Q12O1Q8rp,2llO1Q2[Q12O1Q11Q12Q1FQ12Q7GQ7Hf0p,2llO2p,4workO2f2O3Q7}f0p,2llf2O3O3pB0139Q32Q2[Q12O1p,2wlQ2[Q12O1Q10Q1=Q1>f2O2Q1Rf2Q1]f0O1O2O2pB0139f0Q8rp,2llO1p,3EwlO6Q10Q2uQ1Rf1Q1]Q8rp,2llO1O1S9UO2O2g03?9p,2llp,4Hll'p,4workf2g03@Sp,2llp,4Hll'O2Q1=Q9Ug03AjS9Vp,2llO1O2Q32Q12Q9Vp,2llO1Q12Q1=Q9Uf0O2pB0121f0p,5codesg03C;O6Q1=Q9Up,5codesO2Q6|Q11Q12fKQ52O3S9WeQ9WQ2UQ2PQ2WQ2XQ3yQ1XfNO2Q3{Q1=Q1>fOO2Q1RQ1>Q3lQ1XfPO2O2pB1000pB1000Q3}Q3~Q40Q1XfQf1O3pB0000pB012FQ3}Q3~Q1=Q1>Q3lQ1XfQO2O2pB1000pB112FQ3zQ3|Q41Q42p-0p-0Q12Q12Q12Q12Q12Q12Q12Q12Q7?Q2[Q2ZO1Q2yQ12Q2yQ12Q6Yf2Q5lO4f1Q2yQ12Q2{Q12O1f3Q2yQ12Q6Xf8Q5eO4O4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ2iQ7BO4Q2lO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ7AQ5rO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5{Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5~Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ60Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ61Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ6rQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ6sQ5wO7Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q7BQ2iQ2|O4Q2lO7Q2qQ2bO1Q2}O8O8O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012\pB012]pB012^pB012:pB012Qp-0p-0Q12Q12Q12Q12Q12Q12Q12Q12Q1=f0f2O2Q10Q8mf9O2Q1=Q1>f6O2Q3jQ7\Q1Rf9f8O2O2Q3jQ6<Q11Q12f:f9O3O2Q3jQ1Rf9Q1>O2Q1Rf:f;O2O2Q69Q3QpB1000Q10Q6bf@O2Q1=f:f9O2Q1=f9f:O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112\pB112]pB112^pB112:pB112Qf0Q1PQ1=fSQ1CO2fSQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1p,5codesQ1bQ9Uf8fRfafefffjfof{p,3HWNOCpB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212di3<2NNpB213<pB213<f0O6i3=2HjpB213=p,2wlp,3EwlO6pB013=pB012gO4O4O4O4O4O4O4O4O4O4Q7gQ8;p,2wlp,2HWp,2HLfaO4O6Q7^p,2wlfFQ1>O3f9O6Q10Q7uQ10Q7vQ10Q7wQ10Q8CQ10Q8IQ10Q11Q12Q1>Q7xp,2wlfFQ1>O3O3Q10Q11Q12Q7MQ7yp,2wlfFQ1>O3O3Q8PO2O2O2O2O2O2O2eQ7dp,2wlfFQ1>O3f0O6Q7bp,2wlfFQ1>O3f1O6Q7`p,2wlfFQ1>O3f5O6pB012qpB012rf1f0O2n2001000010121000000pB012>pB012sf1f0O2n2001000010121000000pB212fpB212tpB012bpB012uf1f0O2n2011000010121000000pB212>Q10Q11Q12g00PdQ7PO1Q7tO3Q10Q11Q12g007dQ7PO1Q1>O3Q10Q11Q12g00IMQ7PO1Q7gO3Q10Q11Q12g00V`Q7PO1Q1lp,5tableQ7`p,2wlf7Q1>O3O2O3Q10Q11Q12g00X7Q7PO1Q7bp,2wlf7Q1>O3O3Q10Q11Q12g00YNQ7PO1Q7xp,2wlf7Q1>O3O3Q10Q11Q12g00ZeQ7PO1Q7yp,2wlf7Q1>O3O3Q10Q11Q12g00\;Q7PO1Q7dp,2wlf7Q1>O3S9XO3Q10Q11Q12Q13Q12g00H5S9YQ7PO1O2Q1;O3Q10Q12Q4tQ11Q12Q1FQ12Q9YQ7LQ1>Q1>Q3Sp,2wlO1p,5tablef9Q1>Q7MQ7qQ1>fep,3tblQ7IO<S9ZO1f1O3Q7{O3pB1000pB1120Q12Q7|Q11Q12Q1FQ12g006MQ9ZO1f1O3Q7~O3pB1000pB112gO2O2O2O2O2O2O2O2O2O2eg03Dop,2llp,2wlp,5tablef7Q1>Q7PO6eQ2YQ2ZO1Q2[Q2ZO1Q2{Q12O1Q2^Q12O1Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ7ZQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ2gQ12Q15Q1fO1S9[O2O4Q2lO7O7Q2rQ2tpB2126pB2127pB2128Q10Q7[Q1=Q1>Q9[O2O2f0pB212;Q10Q1=Q1>g00knQ7PO1S9\O2Q1=Q9\Q9[O2O2eQ1^g003?S9]Q9]Q12Q12O2S9^Q12O2S9_g00<kS9`Q9^Q12Q9`Q12Q12Q1>f7O4Q7OO4S9aQ9_Q11Q1JQ1vp,2tyg03FAS9bQ9^Q12f0O3O2Q4PO3i3>1ppB013>f3Q11Q1JQ1vp,2tyQ9bQ9^Q12Q9aO3O2Q4PO3eg03F^p,2wlf7Q1>O3g03H0p,2wlp,2HWp,2HLf7f8fRO6O6Q11Q1JQ1vp,2tyQ9XO2Q4PO3eQ12Q10Q1?Q1Rf0Q1>O2O2S9cQ6|Q11Q12f9Q52O3S9deQ9dQ2UQ2PQ2WQ2XQ3yQ1Xf<O2Q3{Q1=Q1>f=O2Q1RQ1>Q7DO2pB1000pB1000Q3}Q3~Q40Q1Xf?f1O3pB0000pB012FQ3}Q3~Q1=Q1>Q8=O2pB1000pB112FQ3zQ3|Q41Q42p-0Q12Q2YQ2ZO1Q2[Q2ZO1Q2yQ12Q2{Q12O1f1Q2yQ12Q2yQ12Q2{Q12O1f1Q2yQ12Q2]f1Q2{Q12O1O4O4f1Q2{Q12O1O4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ2jQ12Q1@Q5oO1O2S9eO4Q2lO7Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q9eQ49Q2hO4Q2lO7O7Q2qQ2bO1Q2oO8Q2rQ2tpB2126pB2127pB2128pB0129pB012:p-0Q12Q9cf2pB1000pB1129pB112:f0Q11Q1Jg03IDp,2wlfAp,2tyf9O4Q4PO3f9f8O3pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dpB013=pB012gQ1^Q12Q1~Q12Q1=Q7FQ1]p,2wlO1Q1>O2f0O2pB0121Q7RQ7QQ2UQ2PQ2WQ2XQ7SQ7TQ7UQ7WQ3zQ3|Q41Q42Q12Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q2yQ12Q2yQ12Q2{Q12O1f2Q7XO4f1Q2yQ12Q5Ff5Q2yQ12Q2{Q12O1f5Q5EO4O4O4Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4eQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4gQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4jQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ2}Q2qQ2bO1Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q9HQ12Q2kQ2hO3Q2iQ3JQ12Q2|Q3OO3O4Q2lO7O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TQ12Q12Q12Q12Q12Q3jQ4mQ4HO2Q3jQ9PQ11Q12f5f4O3O2Q3jQ1Rf4Q1>O2Q1Rf5f6O2O2Q1=f3f4O2Q1=Q7Ff4Q1>O2Q1lf5Q15Q17O1O2O2pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112Tf0Q3oQ3mQ3Zp,2wlO1p,5codesQ1]p,2wlO1fQfRfVf`O9pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dQ2NQ20O1g03J[Q1~Q7RQ7QQ2UQ2PQ2WQ2XQ7SQ7TQ7UQ7WQ3zQ3|Q41Q42p-0Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q4_Q2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4eQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4gQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4jQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ4kQ2qQ2bO1Q2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2hQ2iQ3JQ12Q2kQ3OO3O4Q2lO7O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012:p-0Q12Q12Q12Q12Q77Q79Q7;Q10Q4Df7O2Q1=Q1>Q1lf4Q15Q17O1O2O2pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112:f0Q2xQ3oQ3mQ3Zp,2wlO1p,5codesfQfRfVp,6HcodesO9pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dO2O6O@pB212vQ7NQ15Q17O1f6O2S9fg03K9S9gf6Q6~Q6}Q2UQ2PQ2WQ2XQ70Q72Q73Q75Q3zQ3|Q41Q42p-0Q12Q12Q12Q12Q12Q2YQ2ZO1Q2[Q2ZO1Q9OQ2^Q12O1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ9TQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5{Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ5~Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ60Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ61Q2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ6rQ2qQ2bO1Q2_Q2`Q12O1Q2aQ2bQ2bQ2cQ7YQ2qQ2bO1Q2dQ2`Q12O1Q2aQ2bQ2bQ2cQ2mQ2eQ2`Q12O1Q2aQ2bQ2bQ2cQ2fQ12Q2kQ49Q2gQ12Q15Q1eO1S9hO2O4Q2lO7O7O8O8O8O8O8O8O8Q2rQ2tpB2126pB2127pB2128pB0129pB012?pB012ApB012GpB012TpB012:S9ip-0Q12Q12Q12Q12Q12Q4tQ4DQ4nQ4oQ4pQ4JQ4qQ10Q4KQ1Rf7Q9hO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112?pB112ApB112GpB112TpB112:S9jf0Q1PQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1f>f=fLfPfQfUfZffO=pB212;pB212HpB212IpB212VpB212WpB212<pB212JpB212dO2S9kO6Q9bQ1MQ1Mg03LQp,4lensp,8lens_ofsp,5codesQ9`Q1MQ1Mf9p,4workO4O4O3g03Mip,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3Ewlf9p,4workf;f:O=O6Q11Q1JQ1}Q20Q7Jp,2typ,4lensp,8lens_ofsp,2wlp,5tablef6O6Q1bQ22Q1nQ23Q3Sp,2wlO1p,5tablef6fbp,3tblQ24p,4lensp,8lens_ofsp,5codesf9p,4workO5O6S9lO6Q1KO3eQ9fQ9kO6Q11Q1JQ1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tablef6Q1Np,2wlO1O6Q1bQ22Q1nQ9lO6S9mQ1KO3eQ11Q1JQ1_Q1KQ9mO2Q1KO3eQ1_Q1kQ1`Q7=Q1nO2O2f0O6pB212>pB212wpB012cn0112@01020001f0O1pB212cpB212@Q7NQ15Q17O1f1O2Q9gf1Q6|Q11Q12f1Q52O3S9neQ9nQ2UQ2PQ2WQ2XQ3zQ3|Q41Q42Q9iQ9jf0Q1PQ3oQ3mQ3Zp,2wlO1Q1Np,2wlO1f7f6fEfIfJfNfSf_O=pB212;pB212HpB212IpB212<pB212JpB212dO2O6Q11Q1JQ1JQ1JQ1vp,2tyQ1wf1O1O2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ1wf1O1O2Q1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tablef1Q1Np,2wlO1O6Q1bQ22Q1nQ23Q3Sp,2wlO1p,5tablef1f]p,3tblQ24p,4lensp,8lens_ofsp,5codesf4p,4workO5O6O6O2n0100000020001Q1KO3epB212xpB212{pB212yQ3ef0O6pB212zQ11Q1JQ1_Q1KQ1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efYp,3tblQ24p,4lensp,8lens_ofsp,5codesf0p,4workO5O6O6O2n0100000020001O2Q1KO3eQ1sp,4lensp,8lens_ofsp,5codesf0Q1bO5g03OCf0f2f1O3O6i3?1OpB213?Q11Q1JQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tfXO1Q1bO5Q1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efXp,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tfXO1p,4workO5O6O6O2n0100000020001O2Q1KO3epB012|i3@2OLpB013@f1f0O2n2001000010121000000pB212>pB212}pB012Kn0112@01020001f0O1pB212KpB212@pB212~pB012=f0O1n200212@00001021000011000pB212RpB212@pB0130pB0131f1f0O2n2001000010121000000pB012>pB0132f1f0O2n2001000010121000000pB212>Q1rfAO1g03Q8p,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3EwlfAfBO;O6Q11Q1JQ1JQ1JQ1qp,2tyQ1Np,2wlO1Q1rfAO1O3S9oQ1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tfAO1Q1bO5S9pQ1JQ1JQ3gQ1KQ1_Q3hQ1}Q20Q3iQ1bQ22Q1nQ23Q3Sp,2wlO1p,5tableQ3efAp,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tfAO1p,4workO5S9qO6O6O2n0100000020001O2n0100000020001Q1KO3eg03RXfAQ1Np,2wlO1O2g03T4p,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3EwlfAfBf0O<O6Q11Q1JQ1JQ1JQ9oQ1KQ1_Q9pQ1JQ1JQ1vp,2tyQ1wQ1xp,4bitsQ1Np,2wlO1Q1yfAQ1Np,2wlO1O2S9rO3S9sO1S9tO2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ9tO2Q1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tableQ9sQ1Np,2wlO1O6Q1bQ22Q1nQ23Q9rp,5tableQ9sfAp,3tblQ9qO6O6O2n0100000020001O2n0100000020001Q1KO3epB2133pB012Bf0O1n10212@13;01021112o11123pB212@pB213;Q11Q1JQ1_Q1KQ1JQ1JQ33Q1pQ1JQ1JQ1qp,2tyQ1Np,2wlO1Q1rf<O1O3Q1KQ1_Q1uQ1JQ1JQ1vp,2tyQ1wQ1xp,4bitsQ1Np,2wlO1Q1yf<Q1Np,2wlO1O2S9uO3S9vO1S9wO2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ9wO2Q1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tableQ9vQ1Np,2wlO1O6Q1bQ22Q1nQ23Q9up,5tableQ9vf<p,3tblQ25O6O6O2n0100000020001O2n0100000020001n0100000020001O2Q1KO3eQ1if0O6pB212>g03URf;O1g03Vnp,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3Ewlf;f<O;O6Q11Q1JQ1_Q1iQ1JQ1JQ1jg03XLS9xf;O1Q1>O2Q1pQ1JQ1JQ1qp,2tyQ9xf;O1Q1rf;O1O3Q1KQ1_Q1sp,4lensp,8lens_ofsp,5codesQ1tf;O1Q1bO5Q1JQ1JQ1vp,2tyQ1wQ1xp,4bitsQ9xf;O1Q1yf;Q9xf;O1O2S9yO3S9zO1S9{O2Q1KQ1_Q1_Q1kQ1`Q1lp,5tableQ9{O2Q1nO2O2Q1}Q20Q21p,2typ,4lensp,8lens_ofsp,5tableQ9zQ9xf;O1O6Q1bQ22Q1nQ23Q9yp,5tableQ9zf;p,3tblQ24p,4lensp,8lens_ofsp,5codesQ1tf;O1p,4workO5O6O6O2n0100000020001O2n0100000020001n0100000020001O2Q1KO3S9|eQ9|eQ1LepB2134i3A2R2pB213ApB0135pB0136f1f0O2n2001000000121000000pB012>pB0137f1f0O2n2001000000121000000pB212>i3B1CpB213BpB0138i3C2CLpB013Cf1f0O2n2001000000121000000pB212>o").
Qed.
End T1.

Theorem it_safe_intro : IT_SAFE_INTRO.
Proof.
  intros ty lens lens_ofs codes tbl table bits work Hcodes HWN HWN2 Hofs HLN Hlens Hty Hbits Htable HTN.
  exact (it_safe_main ty lens lens_ofs codes (lens_list lens lens_ofs codes) (wl_of (lens_list lens lens_ofs codes))
           table bits tbl work Hcodes Hlens eq_refl eq_refl Hty Hbits HWN HWN2 Hofs HLN Htable HTN).
Qed.
End RefInflateSafeIT.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeOK3.RefInflateSafeIT.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Strategy 100 [inflate_table lenlens_while1 lenlens_while2 ll2 codelens_while codelens_body NEEDBITS_k DECODE_k].





Lemma ll_post_ok_intro : forall tbl next lenbits work,
  arr_len tbl = 1444 -> arr_len work = 288 -> 0 <= next <= 1444 -> 0 <= lenbits < 2 ^ 32 ->
  ty32 tbl -> ty16 work -> ll_post_ok tbl next lenbits work = true.
Proof.
  intros tbl next lenbits work L1 L2 Hn Hb T1 T2. unfold ll_post_ok.
  rewrite L1, L2, !Z.eqb_refl. rewrite (proj2 (Z.leb_le 0 next)) by lia. rewrite (proj2 (Z.leb_le next 1444)) by lia.
  rewrite (proj2 (Z.leb_le 0 lenbits)) by lia. rewrite (proj2 (Z.ltb_lt lenbits (2 ^ 32))) by lia. cbn [andb].
  rewrite (proj2 (forallb_forall _ _)).
  2:{ intros k _. cbv beta. pose proof (T1 (Z.of_nat k)) as X. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
  rewrite (proj2 (forallb_forall _ _)).
  2:{ intros k _. cbv beta. pose proof (T2 (Z.of_nat k)) as X. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
  reflexivity.
Qed.

Lemma lens15b_intro : forall lens lo hi, (forall i, lo <= i < hi -> arr_get lens i <= 15) -> lens15b lens lo hi = true.
Proof.
  intros lens lo hi H. unfold lens15b. apply (proj2 (forallb_forall _ _)). intros k _. cbv beta zeta.
  destruct (Z.ltb_spec (Z.of_nat k) lo); [reflexivity|]. destruct (Z.leb_spec hi (Z.of_nat k)); [reflexivity|]. cbn [orb].
  apply Z.leb_le. apply H. lia.
Qed.


Lemma inflate_table_fail : forall ty lens lens_ofs codes tbl table bits work,
  let '(ret, tbl', toff, bits', work') := inflate_table ty lens lens_ofs codes tbl table bits work in
  ret <> 0 -> toff = table /\ bits' = bits.
Proof.
  intros ty lens lens_ofs codes tbl table bits work. unfold inflate_table. cbv zeta.
  destruct (it_find_max _ =? 0); [intros X; exfalso; exact (X eq_refl)|].
  destruct (it_left_check _) as [lft|]; [|intros _; split; reflexivity].
  destruct ((0 <? lft) && _); [intros _; split; reflexivity|].
  destruct (it_sort lens lens_ofs codes _) as [offs' work1].
  destruct (it_not_enough _ _); [intros _; split; reflexivity|].
  destruct (it_loop _ _ _) as [st'|st']; [intros X; exfalso; exact (X eq_refl) | intros _; split; reflexivity].
Qed.


Lemma decode_okb_one : forall two ty s c r p root used,
  TBLg ty (code_at s p) root used -> used <= ctab_size p -> REGS c r ->
  (forall op, two op = false) ->
  decode_okb two s c r p root = true.
Proof.
  intros two ty s c r p root used HT HU HR Htwo.
  pose proof (T_root _ _ _ _ HT) as R15. pose proof (T_used _ _ _ _ HT) as RU.
  pose proof HR as (_ & _ & _ & _ & _ & _ & [Bb Bh] & _).
  unfold decode_okb. cbv zeta.
  rewrite (proj2 (Z.leb_le 0 root)) by lia. rewrite (proj2 (Z.leb_le root 15)) by lia. cbn [andb].
  assert (I1 : forall h, 0 <= h -> 0 <= dec_idx1 root h < ctab_size p).
  { intros h Hh. unfold dec_idx1. pose proof (BITSv_range h root Hh ltac:(lia)). lia. }
  assert (N1 : forall h, 0 <= h -> 1 <= code_bits (code_at s p (dec_idx1 root h)) <= 15).
  { intros h Hh. unfold dec_idx1. pose proof (BITSv_range h root Hh ltac:(lia)).
    exact (proj1 (root_cell _ _ _ _ HT (BITSv h root) ltac:(lia))). }
  destruct (dchk_ok c 8 (dec_idx1 root) code_bits (ctab_size p) (code_at s p) r HR I1 N1 ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia))
    as (r1 & E1 & HR1). rewrite E1.
  rewrite Htwo. rewrite Bool.andb_false_r. reflexivity.
Qed.


Lemma ll2_eq : forall k s c r s2,
  lenlens_while2 k (mkW s c r) = ARun tt (mkW s2 c r) -> ll2 k s = s2.
Proof.
  intros k s c r s2 E. rewrite lenlens_while2_run in E.
  apply (f_equal (fun x => match x with ARun _ w => w_s w | _ => s end)) in E. cbn [w_s] in E. exact E.
Qed.





Section Lenlens.
  Variable s : inflate_state.
Variable c : icall.
Variable r : iregs.
  Hypothesis HW : WINV (mkW s c r).
  Hypothesis HA : ATY s.
  Hypothesis E : is_mode s = LENLENS.

  
  Lemma lenlens_facts :
    is_ncode s <= 19 /\
    match lenlens_while1 19 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) =>
        c1 = c /\
        exists lens19,
          ll2 19 s1 = iset_have (iset_lens s1 lens19) 19 /\ arr_len lens19 = 320
          /\ (forall i, 0 <= i < 19 -> 0 <= arr_get lens19 i <= 7) /\ ty16 lens19
          /\ CORE s1 /\ REGS c r1 /\ common s1 /\ ir_bits r1 < 8
          /\ 257 <= is_nlen s1 <= 286 /\ 1 <= is_ndist s1 <= 30
          /\ ir_out r1 = arr_len (ic_outbuf c) /\ (is_wbits s1 = 0 -> ir_put r1 = 0)
          /\ ATY s1
    | _ => True
    end.
  Proof.
    pose proof HW as HW0. winv_open2 HW0 E HC HR.
    destruct HMF as (HCm & Hb8 & Hnc & Hnl & Hnd & Hh & HLs).
    split; [lia|].
    assert (HLL : LL s c r) by (unfold LL; repeat (split; [first [assumption | lia]|]); exact HWB).
    pose proof (lenlens_while1_spec c 19 s r HLL ltac:(cbn; lia)) as W1.
    pose proof (lenlens_while1_aty 19 (mkW s c r) HA) as A1.
    destruct (lenlens_while1 19 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|exact I|exact I].
    unfold ATYr, wof in A1. cbn [w_s] in A1.
    destruct W1 as (-> & HLL1 & Hh1 & Enc & Enl & End & P1 & Ep1 & Q1 & Ecd & Ewk).
    pose proof HLL1 as (HC1 & HR1 & E1 & HCm1 & Hb1 & Hnc1 & Hnl1 & Hnd1 & Hh1' & HLs1 & HWF1 & HWB1).
    split; [reflexivity|].
    destruct (lenlens_while2_spec c 19 s1 r1 HC1 ltac:(lia) ltac:(cbn; lia) HLs1) as (lens19 & EQ2 & HL19 & HLs19).
    pose proof (lenlens_while2_aty 19 (mkW s1 c r1) A1) as A2. rewrite EQ2 in A2. unfold ATYr, wof in A2. cbn [w_s] in A2.
    exists lens19. split; [exact (ll2_eq _ _ _ _ _ EQ2)|]. split; [exact HL19|].
    split; [intros i Hi; destruct (order_a_onto i Hi) as [j [Hj <-]]; apply HLs19; exact Hj|].
    split; [exact (proj1 A2)|].
    repeat (split; [first [assumption | lia]|]). exact A1.
  Qed.

  Theorem WINV_lenlens_okb : lenlens_okb (mkW s c r) = true.
  Proof.
    pose proof lenlens_facts as F. unfold lenlens_okb. cbn [w_s].
    destruct F as [Hnc F]. rewrite (proj2 (Z.leb_le _ _) Hnc). cbn [andb].
    destruct (lenlens_while1 19 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|reflexivity|reflexivity].
    destruct F as (-> & lens19 & EL2 & HL19 & HLs & HT19 & HC1 & HR1 & HCm1 & Hb1 & Hnl1 & Hnd1 & HWF1 & HWB1 & HA1).
    rewrite EL2. unfold ll_call_ok. sacc.
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    
    rewrite (proj2 (forallb_forall _ _)).
    2:{ intros k Hk. cbv beta. apply in_seq in Hk. apply Z.leb_le. pose proof (HLs (Z.of_nat k) ltac:(lia)). lia. }
    
    rewrite (it_safe_intro CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)
               ltac:(lia) ltac:(rewrite CB2; lia) ltac:(rewrite CB2; lia) ltac:(lia) ltac:(rewrite HL19; lia)
               ltac:(intros i Hi; pose proof (HLs i ltac:(lia)); lia)
               ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; split; [lia|]; split; [lia|]; apply lens_list_forall; intros i Hi; pose proof (HLs i ltac:(lia)); lia)
               ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; rewrite CB3; lia)).
    cbn [andb].
    
    pose proof (inflate_table_TBLg CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; pose proof (HLs i ltac:(lia)); lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; split; [lia|]; split; [lia|]; apply lens_list_forall; intros i Hi; pose proof (HLs i ltac:(lia)); lia)
                  ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; rewrite CB3; lia)) as TC.
    pose proof (inflate_table_typed CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1) (proj2 (proj2 HA1)) (proj1 (proj2 HA1))) as TT.
    pose proof (inflate_table_fail CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)) as TF.
    destruct (inflate_table CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)) as [[[[ret tbl] nxt] lb] wk].
    destruct TC as [[TC5 TC6] TC]. destruct TT as [TT1 TT2]. cbn [it_room] in TC. cbv beta iota.
    apply ll_post_ok_intro; [rewrite TC5, CB3; reflexivity | rewrite TC6, CB2; reflexivity | | | exact TT1 | exact TT2].
    - destruct (Z.eq_dec ret 0) as [R0|R0]; [destruct (TC R0) as (_ & X & _); pose proof (pow2_pos lb ltac:(lia)); lia | destruct (TF R0) as [-> _]; lia].
    - destruct (Z.eq_dec ret 0) as [R0|R0]; [destruct (TC R0) as (X & _); lia | destruct (TF R0) as [_ ->]; lia].
  Qed.

  Theorem lenlens_next_WINV : forall w2, lenlens_next (mkW s c r) = Some w2 ->
    WINV w2 /\ ATY (w_s w2) /\ is_mode (w_s w2) = CODELENS.
  Proof.
    intros w2 HN. pose proof lenlens_facts as [Hnc F]. unfold lenlens_next in HN.
    destruct (lenlens_while1 19 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|discriminate HN|discriminate HN].
    destruct F as (-> & lens19 & EL2 & HL19 & HLs & HT19 & HC1 & HR1 & HCm1 & Hb1 & Hnl1 & Hnd1 & HWF1 & HWB1 & HA1).
    cbv zeta in HN. rewrite EL2 in HN. sacc_in HN.
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    pose proof (inflate_table_TBLg CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; pose proof (HLs i ltac:(lia)); lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; split; [lia|]; split; [lia|]; apply lens_list_forall; intros i Hi; pose proof (HLs i ltac:(lia)); lia)
                  ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; rewrite CB3; lia)) as TC.
    pose proof (inflate_table_typed CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1) (proj2 (proj2 HA1)) (proj1 (proj2 HA1))) as TT.
    destruct (inflate_table CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)) as [[[[ret tbl] nxt] lb] wk].
    destruct TC as [[TC5 TC6] TC]. destruct TT as [TT1 TT2]. cbn [it_room] in TC.
    destruct (Z.eqb_spec ret 0) as [R0|R0]; [|discriminate HN].
    specialize (TC R0). destruct TC as (TC1 & TC2 & TC3 & TC4).
    apply some_inj in HN. subst w2. unfold ll_s2, ll_tab. cbn [w_s].
    split; [|split].
    - winv_split.
      + core_keep HC1; [rewrite HL19, CB1; reflexivity | rewrite TC6; reflexivity | rewrite TC5; reflexivity | apply CORE_length; exact HC1].
      + eapply REGS_cview; [apply REGS_ret; exact HR1|reflexivity|reflexivity].
      + split; [common_keep HCm1|]. split; [left; exact Hb1|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [intros i Hi; exfalso; lia|].
        cbn [cpok]. split; [lia|]. exists (nxt - 0). split; [lia|]. exact TC3.
      + exact HWF1.
      + exact HWB1.
    - unfold ATY. sacc. split; [exact HT19|]. split; [exact TT2|exact TT1].
    - sacc. reflexivity.
  Qed.
End Lenlens.





Section Codelens.
  Variable c : icall.

  
  Lemma clw_chk_CL : forall k s r, CL s c r -> clw_chk k s c r = true.
  Proof.
    induction k as [|k IH]; intros s r HCL; [reflexivity|].
    cbn [clw_chk]. destruct (Z.ltb_spec (is_have s) (is_nlen s + is_ndist s)) as [LT|GE]; [|reflexivity].
    pose proof HCL as (HC & HR & E & HCm & Hbx & Hnl & Hnd & Hh & HLs & HT & HWF & HWB).
    destruct (cpok_TBLg CODES s (is_lencode s) (is_lenbits s) HT) as (used & HTg & HU).
    rewrite (decode_okb_one cl_two CODES s c r (is_lencode s) (is_lenbits s) used HTg).
    2:{ destruct (is_lencode s) as [ofs| |]; cbn [ctab_size]; lia. }
    2:{ exact HR. }
    2:{ intros op. reflexivity. }
    cbn [andb].
    pose proof (codelens_body_spec c s r HCL LT) as B.
    destruct (codelens_body (mkW s c r)) as [[|] [s1 c1 r1] | w1 | rc w1]; [|reflexivity|reflexivity|reflexivity].
    destruct B as (-> & HCL1 & _). apply IH. exact HCL1.
  Qed.
End Codelens.

Section Codelens2.
  Variable flush : Z.
Variable s : inflate_state.
Variable c : icall.
Variable r : iregs.
  Hypothesis HW : WINV (mkW s c r).
  Hypothesis HA : ATY s.
  Hypothesis E : is_mode s = CODELENS.

  Lemma codelens_facts :
    CL s c r /\ is_have s < is_nlen s + is_ndist s /\
    match codelens_while 321 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) =>
        is_mode s1 = BAD
        \/ (c1 = c /\ CL s1 c r1 /\ is_have s1 = is_nlen s1 + is_ndist s1 /\ ir_bits r1 < 8 /\ ATY s1)
    | _ => True
    end.
  Proof.
    pose proof HW as HW0. winv_open2 HW0 E HC HR.
    destruct HMF as (HCm & Hbx & Hnl & Hnd & Hh & HLs & HT).
    assert (HCL : CL s c r) by (unfold CL; repeat (split; [first [assumption | lia]|]); exact HWB).
    split; [exact HCL|]. split; [lia|].
    pose proof (codelens_while_spec c 321 s r HCL ltac:(cbn; lia)) as W.
    pose proof (codelens_while_aty 321 (mkW s c r) HA) as A1.
    destruct (codelens_while 321 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|exact I|exact I].
    unfold ATYr, wof in A1. cbn [w_s] in A1.
    destruct W as [(-> & HCL1 & Hh1 & En1 & Ed1 & P1 & Ep1 & Q1 & _)|(Hm1 & _)].
    - right. destruct (Q1 ltac:(lia)) as [_ Hb1]. split; [reflexivity|]. split; [exact HCL1|]. split; [exact Hh1|]. split; [exact Hb1|exact A1].
    - left. exact Hm1.
  Qed.

  Theorem WINV_codelens_okb : codelens_okb (mkW s c r) = true.
  Proof.
    pose proof codelens_facts as (HCL & Hlt & F). unfold codelens_okb. cbn [w_s w_c w_r].
    pose proof HCL as (_ & _ & _ & _ & _ & Hnl & Hnd & _).
    rewrite (proj2 (Z.leb_le _ 320)) by lia. rewrite (clw_chk_CL c 321 s r HCL). cbn [andb].
    destruct (codelens_while 321 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|reflexivity|reflexivity].
    destruct F as [Hm1 | (-> & HCL1 & Hh1 & Hb1 & HA1)]; [rewrite Hm1; reflexivity|].
    pose proof HCL1 as (HC1 & HR1 & E1 & HCm1 & Hbx1 & Hnl1 & Hnd1 & Hh1' & HLs1 & HT1 & HWF1 & HWB1).
    rewrite E1. change (CODELENS =? BAD) with false. cbv iota.
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    unfold cl_post_ok. destruct (arr_get (is_lens s1) 256 =? 0); [reflexivity|].
    rewrite (lens15b_intro (is_lens s1) 0 (is_nlen s1)) by (intros i Hi; pose proof (HLs1 i ltac:(lia)); lia).
    rewrite (it_safe_intro LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)
               ltac:(lia) ltac:(rewrite CB2; lia) ltac:(rewrite CB2; lia) ltac:(lia) ltac:(rewrite CB1; lia)
               ltac:(intros i Hi; apply HLs1; lia)
               ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia)
               ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite CB3; lia)).
    cbn [andb].
    pose proof (inflate_table_TBLg LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; apply HLs1; lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia) ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite CB3; lia)) as TL.
    pose proof (inflate_table_typed LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1) (proj2 (proj2 HA1)) (proj1 (proj2 HA1))) as TT.
    pose proof (inflate_table_fail LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)) as TF.
    destruct (inflate_table LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)) as [[[[retL tblL] nextL] lenbitsL] workL].
    destruct TL as [[TL5 TL6] TL]. destruct TT as [TT1 TT2]. cbn [it_room] in TL. unfold ENOUGH_LENS in TL. cbv beta iota.
    rewrite (ll_post_ok_intro tblL nextL lenbitsL workL ltac:(rewrite TL5, CB3; reflexivity) ltac:(rewrite TL6, CB2; reflexivity)
               ltac:(destruct (Z.eq_dec retL 0) as [R0|R0]; [destruct (TL R0) as (_ & X & _); pose proof (pow2_pos lenbitsL ltac:(lia)); lia | destruct (TF R0) as [-> _]; lia])
               ltac:(destruct (Z.eq_dec retL 0) as [R0|R0]; [destruct (TL R0) as (X & _); lia | destruct (TF R0) as [_ ->]; lia])
               TT1 TT2).
    cbn [andb].
    destruct (Z.eqb_spec retL 0) as [RL0|RL0]; [|reflexivity].
    specialize (TL RL0). destruct TL as (TL1 & TL2 & TL3 & TL4). pose proof (pow2_pos lenbitsL ltac:(lia)) as PL.
    unfold cl_tab1. sacc.
    rewrite (lens15b_intro (is_lens s1) (is_nlen s1) (is_nlen s1 + is_ndist s1)) by (intros i Hi; pose proof (HLs1 i ltac:(lia)); lia).
    rewrite (it_safe_intro DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL
               ltac:(lia) ltac:(rewrite TL6, CB2; lia) ltac:(rewrite TL6, CB2; lia) ltac:(lia) ltac:(rewrite CB1; lia)
               ltac:(intros i Hi; apply HLs1; lia)
               ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia)
               ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite TL5, CB3; lia)).
    cbn [andb].
    pose proof (inflate_table_TBLg DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL
                  ltac:(lia) ltac:(rewrite TL6, CB2; lia) ltac:(intros i Hi; apply HLs1; lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia) ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite TL5, CB3; lia)) as TD.
    pose proof (inflate_table_typed DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL TT1 TT2) as TTD.
    pose proof (inflate_table_fail DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL) as TFD.
    destruct (inflate_table DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL) as [[[[retD tblD] nextD] distbitsD] workD].
    destruct TD as [[TD5 TD6] TD]. destruct TTD as [TTD1 TTD2]. cbn [it_room] in TD. unfold ENOUGH_DISTS in TD. cbv beta iota.
    apply ll_post_ok_intro; [rewrite TD5, TL5, CB3; reflexivity | rewrite TD6, TL6, CB2; reflexivity | | | exact TTD1 | exact TTD2].
    - destruct (Z.eq_dec retD 0) as [R0|R0]; [destruct (TD R0) as (_ & X & _); pose proof (pow2_pos distbitsD ltac:(lia)); lia | destruct (TFD R0) as [-> _]; lia].
    - destruct (Z.eq_dec retD 0) as [R0|R0]; [destruct (TD R0) as (X & _); lia | destruct (TFD R0) as [_ ->]; lia].
  Qed.

  Theorem codelens_next_WINV : forall w2, codelens_next flush (mkW s c r) = Some w2 ->
    WINV w2 /\ is_mode (w_s w2) = LEN_.
  Proof.
    intros w2 HN. pose proof codelens_facts as (HCL & Hlt & F). rewrite codelens_next_eq in HN.
    destruct (codelens_while 321 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [|discriminate HN|discriminate HN].
    destruct F as [Hm1 | (-> & HCL1 & Hh1 & Hb1 & HA1)]; [rewrite Hm1 in HN; discriminate HN|].
    pose proof HCL1 as (HC1 & HR1 & E1 & HCm1 & Hbx1 & Hnl1 & Hnd1 & Hh1' & HLs1 & HT1 & HWF1 & HWB1).
    rewrite E1 in HN. change (CODELENS =? BAD) with false in HN. cbv iota in HN.
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    unfold cl_post_next in HN. destruct (arr_get (is_lens s1) 256 =? 0); [discriminate HN|].
    pose proof (inflate_table_TBLg LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; apply HLs1; lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia) ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite CB3; lia)) as TL.
    destruct (inflate_table LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)) as [[[[retL tblL] nextL] lenbitsL] workL].
    destruct TL as [[TL5 TL6] TL].
    destruct (Z.eqb_spec retL 0) as [RL0|RL0]; cbn [negb] in HN; [|discriminate HN].
    specialize (TL RL0). destruct TL as (TL1 & TL2 & TL3 & TL4). cbn [it_room] in TL2. unfold ENOUGH_LENS in TL2.
    cbv zeta in HN. unfold cl_tab1 in HN. sacc_in HN.
    pose proof (inflate_table_TBLg DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL
                  ltac:(lia) ltac:(rewrite TL6, CB2; lia) ltac:(intros i Hi; apply HLs1; lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia) ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite TL5, CB3; lia)) as TD.
    destruct (inflate_table DISTS (is_lens s1) (is_nlen s1) (is_ndist s1) tblL nextL 6 workL) as [[[[retD tblD] nextD] distbitsD] workD].
    destruct TD as [[TD5 TD6] TD].
    destruct (Z.eqb_spec retD 0) as [RD0|RD0]; cbn [negb] in HN; [|discriminate HN].
    destruct (flush =? Z_TREES); [discriminate HN|].
    specialize (TD RD0). destruct TD as (TD1 & TD2 & TD3 & TD4). cbn [it_room] in TD2. unfold ENOUGH_DISTS in TD2.
    apply some_inj in HN. subst w2. unfold cl_tab2. cbn [w_s]. split.
    - winv_split.
      + core_keep HC1; [rewrite TD6, TL6; reflexivity | rewrite TD5, TL5; reflexivity | apply CORE_length; exact HC1].
      + eapply REGS_cview; [apply REGS_ret; apply REGS_ret; exact HR1|reflexivity|reflexivity].
      + split; [common_keep HCm1|]. split; [exact Hb1|]. unfold tables. sacc. split.
        * cbn [cpok]. split; [lia|]. exists (nextL - 0). split; [lia|].
          apply (TBLg_ext LENS (fun x => arr_get tblL (0 + x))); [|exact TL3]. intros x Hx. apply TD4. lia.
        * cbn [cpok]. split; [lia|]. exists (nextD - nextL). split; [lia|]. exact TD3.
      + exact HWF1.
      + exact HWB1.
    - sacc. reflexivity.
  Qed.
End Codelens2.





Theorem WINV_codelens_chain : forall flush w, WINV w -> ATY (w_s w) -> is_mode (w_s w) = CODELENS ->
  codelens_chain flush w = true.
Proof.
  intros flush [s c r] HW HA E. cbn [w_s] in HA, E. unfold codelens_chain.
  rewrite (WINV_codelens_okb s c r HW HA E).
  destruct (codelens_next flush (mkW s c r)) as [w2|] eqn:HN; [|reflexivity].
  destruct (codelens_next_WINV flush s c r HW HA E w2 HN) as [HW2 E2]. exact (WINV_len__chain w2 HW2 E2).
Qed.

Theorem WINV_lenlens_chain : forall flush w, WINV w -> ATY (w_s w) -> is_mode (w_s w) = LENLENS ->
  lenlens_chain flush w = true.
Proof.
  intros flush [s c r] HW HA E. cbn [w_s] in HA, E. unfold lenlens_chain.
  rewrite (WINV_lenlens_okb s c r HW HA E).
  destruct (lenlens_next (mkW s c r)) as [w2|] eqn:HN; [|reflexivity].
  destruct (lenlens_next_WINV s c r HW HA E w2 HN) as (HW2 & HA2 & E2). exact (WINV_codelens_chain flush w2 HW2 HA2 E2).
Qed.

Lemma table_next_ATY : forall w w2, ATY (w_s w) -> table_next w = Some w2 -> ATY (w_s w2).
Proof.
  intros w w2 HA HN. unfold table_next in HN.
  pose proof (NEEDBITS_aty 14 w HA) as A1.
  destruct (NEEDBITS 14 w) as [u [s1 c1 r1] | w1 | rc w1]; [|discriminate HN|discriminate HN].
  unfold ATYr, wof in A1. cbn [w_s] in A1.
  destruct (_ || _); [discriminate HN|]. apply some_inj in HN. subst w2. unfold tb_s2, tb_s. cbn [w_s].
  apply (ATY_same s1 _ A1); reflexivity.
Qed.

Theorem WINV_table_chain : forall flush w, WINV w -> ATY (w_s w) -> is_mode (w_s w) = TABLE ->
  table_chain flush w = true.
Proof.
  intros flush w HW HA E. unfold table_chain.
  destruct (table_next w) as [w2|] eqn:HN; [|reflexivity].
  destruct (table_next_WINV w w2 HW E HN) as [HW2 E2].
  exact (WINV_lenlens_chain flush w2 HW2 (table_next_ATY w w2 HA HN) E2).
Qed.





Theorem okL_WINV : forall flush w, WINV w -> ATY (w_s w) -> RefInflateArms.okL flush w = true.
Proof.
  intros flush w HW HA. unfold RefInflateArms.okL. cbv zeta.
  destruct (Z.eqb_spec (is_mode (w_s w)) DICT) as [E1|N1]; [reflexivity|].
  destruct (Z.eqb_spec (is_mode (w_s w)) MEM) as [E2|N2]; [reflexivity|].
  destruct (Z.eqb_spec (is_mode (w_s w)) SYNC) as [E3|N3]; [reflexivity|]. cbn [orb].
  rewrite (WINV_leave_okb w HW N1 N2). cbn [andb].
  destruct (Z.eqb_spec (is_mode (w_s w)) DISTEXT) as [E4|N4]; [exact (WINV_distext_chain w HW E4)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) DIST) as [E5|N5]; [exact (WINV_dist_chain w HW E5)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) LENEXT) as [E6|N6]; [exact (WINV_lenext_chain w HW E6)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) MATCH) as [E7|N7]; [exact (WINV_match_okb w HW E7)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) LEN) as [E8|N8]; [exact (WINV_len_chain w HW E8)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) LEN_) as [E9|N9]; [exact (WINV_len__chain w HW E9)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) TABLE) as [E10|N10]; [exact (WINV_table_chain flush w HW HA E10)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) LENLENS) as [E11|N11]; [exact (WINV_lenlens_chain flush w HW HA E11)|].
  destruct (Z.eqb_spec (is_mode (w_s w)) CODELENS) as [E12|N12]; [exact (WINV_codelens_chain flush w HW HA E12)|].
  reflexivity.
Qed.


Theorem inflate_safe_proof : forall st zc flush,
  RefInflateRel.ireach st -> RefInflateRel.zcall_wf zc -> 0 <= flush < 16 ->
  RefInflateCtx.loop_ok RefInflateArms.okL flush (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflate_runA.W0 st zc) = true.
Proof.
  intros st zc flush HR Hz _. exact (inflate_safe_gen2 RefInflateArms.okL flush (okL_WINV flush) st zc HR Hz).
Qed.
