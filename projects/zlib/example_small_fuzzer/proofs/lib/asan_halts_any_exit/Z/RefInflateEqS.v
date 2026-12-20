(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateEqS.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 15 of its 1527 lines of code are new or changed and 15 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeR.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeS1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqA1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqA2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateEqS () := "I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast3ffs00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7code_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_distcodeI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5f_lenC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fstep00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6dodistK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes3nat01C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9code_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fdropC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7code_opI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast9fset_distC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8code_valK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6f_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fpullC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6f_distC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6f_holdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5zmaskC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5f_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5x_begC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6x_saneK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fstep02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7fset_opC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState3BADK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFastTMSG_ff_invalid_distance_too_far_backK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast5fstep01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeF1=dist_tailcopyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeF19win_placeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeF18out_copyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFastLMSG_ff_invalid_distance_codeK47Corelib4Init9Datatypes3nat02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7codeptr00K47Corelib4Init9Datatypes4bool01C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF8FastCong;dist_base_cC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF8FastCong;refill2_lenC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF=wrap32_range'K47Corelib4Init9Datatypes4bool02C46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic6eq_indC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF8FastCong<fdrop_fieldsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast4f_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast4f_opI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7fromptr00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast6f_fromC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast4f_obC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF8FastCong7fpull_cC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateSafeF18dodist_SC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqD3IEQC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_modeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_lastC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_havedictC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_flagsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_dmaxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_totalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wnextI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ZProg3blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=is_window_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_holdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:is_lencodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_saneC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_backC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_self_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_lensC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_workC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_codesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_checkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqD;LIVE_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqD;LIVE_offsetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_offsetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqD:LIVE_extraC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_extraC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqD<LIVE_lenbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:is_lenbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqD:LIVE_codesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_distbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7LENLENSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_ncodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqD9LIVE_nlenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_nlenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_ndistC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_haveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7order_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8CODELENSI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqD6tbl_eqK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8codetype01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8codetype02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8codetype03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState3LENC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast9fast_tripC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF4ffxoI47Corelib4Init5Logic5False00I47Corelib7Numbers7BinNums8positive00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeD4COREK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5shl32C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF8okT_lensI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF9okT_distsC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib9micromega;ZifyClasses5mkrelI47Corelib7Numbers7BinNums1N00C47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat3N2Z7inj_iffC46Stdlib9micromega;ZifyClasses9and_morphC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith4Znat3N2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z6shiftlC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF;fast_trip_cC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8ic_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;ic_next_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState<ic_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_lmaskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast7x_dmaskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateFast8x_windowC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateEqS=RefInflateEqF1WI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=inflate_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:RefUpdWin19updw_coreC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<wrap32_rangeC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega6VarMap1t03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_wsizeC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;iset_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC47Corelib4Init5Logic5proj2C56Stdlib6ZArith6BinInt1Z7eqb_neq".

Module RefInflateEqT.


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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItMath.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSort.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSimPre.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSim2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItCover.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItShape.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItTable.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItProof.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItRep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeR.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeA6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqA1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqA2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac fit3_l2_prune :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ?fit3A -> ?fit3B |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : exists _, _ |- _ => clear H
         end.
Local Ltac lia ::= first [ solve [ fit3_l2_prune; Zify.zify; xlia zchecker ] | Zify.zify; xlia zchecker ].

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Lemma applyw_agree : forall ws a1 a2 i,
  arr_len a2 = arr_len a1 ->
  (arr_get a2 i = arr_get a1 i \/ (In i (map fst ws) /\ 0 <= i < arr_len a1)) ->
  arr_get (applyw ws a2) i = arr_get (applyw ws a1) i.
Proof.
  induction ws as [|[j v] ws IH]; intros a1 a2 i HL H.
  - cbn in H |- *. destruct H as [H|[[] _]]. exact H.
  - rewrite !applyw_cons. apply IH; [rewrite !arr_len_set; exact HL|].
    cbn [map fst] in H. rewrite !arr_get_set. unfold arr_inb. rewrite HL, arr_len_set.
    destruct (Z.eqb_spec j i) as [->|NE]; cbn [andb].
    + destruct H as [H|[[H|H] R]].
      * destruct ((0 <=? i) && (i <? arr_len a1)); left; [reflexivity | exact H].
      * rewrite (proj2 (Z.leb_le 0 i)) by lia. rewrite (proj2 (Z.ltb_lt i _)) by lia. left; reflexivity.
      * destruct ((0 <=? i) && (i <? arr_len a1)); [left; reflexivity | right; split; [exact H | exact R]].
    + destruct H as [H|[[H|H] R]]; [left; exact H | exfalso; exact (NE H) | right; split; [exact H | exact R]].
Qed.


Lemma inflate_table_agree : forall ty lens1 lens2 lens_ofs codes tbl1 tbl2 table bits work1 work2,
  0 <= codes <= 288 -> codes <= arr_len work1 -> arr_len work2 = arr_len work1 ->
  (forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens1 i <= 15) ->
  (forall i, lens_ofs <= i < lens_ofs + codes -> arr_get lens2 i = arr_get lens1 i) ->
  (ty = CODES -> codes <= 19) -> 1 <= bits <= 15 ->
  arr_len tbl2 = arr_len tbl1 ->
  let '(ret1, tbl1', toff1, bits1, work1') := inflate_table ty lens1 lens_ofs codes tbl1 table bits work1 in
  let '(ret2, tbl2', toff2, bits2, work2') := inflate_table ty lens2 lens_ofs codes tbl2 table bits work2 in
  ret2 = ret1 /\ toff2 = toff1 /\ bits2 = bits1 /\ arr_len tbl2' = arr_len tbl1' /\ arr_len work2' = arr_len work1'
  /\ (forall i, (arr_get tbl2 i = arr_get tbl1 i \/ (table <= i < toff1 /\ 0 <= i < arr_len tbl1)) -> ret1 = 0 ->
                ty_ok ty (lens_list lens1 lens_ofs codes) bits -> arr_get tbl2' i = arr_get tbl1' i)
  /\ (forall i, ~ (table <= i < toff1) -> ret1 = 0 -> ty_ok ty (lens_list lens1 lens_ofs codes) bits ->
                arr_get tbl1' i = arr_get tbl1 i /\ arr_get tbl2' i = arr_get tbl2 i).
Proof.
  intros ty lens1 lens2 lens_ofs codes tbl1 tbl2 table bits work1 work2 Hc Hw HLw Hl15 Hleq Hty Hb HLt.
  assert (Ell : lens_list lens2 lens_ofs codes = lens_list lens1 lens_ofs codes).
  { unfold lens_list. apply map_ext_in. intros a Ha. apply in_seq in Ha. apply Hleq. lia. }
  assert (Hl15' : forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens2 i <= 15) by (intros i Hi; rewrite (Hleq i Hi); apply Hl15; exact Hi).
  rewrite (inflate_table_abs ty lens1 lens_ofs codes _ _ table bits Hc Hl15 eq_refl eq_refl Hty Hb tbl1 work1 Hw).
  rewrite (inflate_table_abs ty lens2 lens_ofs codes _ _ table bits Hc Hl15' eq_refl eq_refl Hty Hb tbl2 work2 ltac:(lia)).
  rewrite Ell.
  pose proof (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItSimPre.Hll lens1 lens_ofs codes _ _ Hc Hl15 eq_refl eq_refl) as Hll.
  destruct (it_abs (wl_of (lens_list lens1 lens_ofs codes)) (lens_list lens1 lens_ofs codes) ty table bits) as [[[[ret ws] toff] bits'] ww] eqn:EA.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [rewrite !arr_len_applyw; exact HLt|]. split; [rewrite !arr_len_applyw; exact HLw|].
  split.
  - intros i Hi Hret Hok.
    pose proof (it_abs_props (wl_of (lens_list lens1 lens_ofs codes)) (lens_list lens1 lens_ofs codes) table bits Hll eq_refl Hb ty Hok) as P.
    rewrite EA in P. specialize (P Hret). destruct P as (P1 & P2 & P3 & P4 & P5).
    apply applyw_agree; [exact HLt|]. destruct Hi as [Hi|[Hi R]]; [left; exact Hi | right]. split; [apply P4; exact Hi | exact R].
  - intros i Hi Hret Hok.
    pose proof (it_abs_props (wl_of (lens_list lens1 lens_ofs codes)) (lens_list lens1 lens_ofs codes) table bits Hll eq_refl Hb ty Hok) as P.
    rewrite EA in P. specialize (P Hret). destruct P as (P1 & P2 & P3 & P4 & P5).
    split; apply applyw_other; intros v Hin; pose proof (P3 _ _ Hin); lia.
Qed.






Definition FLL (s : inflate_state) (c : icall) (r : iregs) : Prop :=
  CORE s /\ 4 <= is_ncode s <= 19 /\ 257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30 /\ 0 <= is_have s <= is_ncode s
  /\ (forall k, 0 <= k < is_have s -> 0 <= arr_get (is_lens s) (arr_get order_a k) <= 7).

Definition FCL (s : inflate_state) (c : icall) (r : iregs) : Prop :=
  CORE s /\ 257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30 /\ 0 <= is_have s
  /\ (forall i, 0 <= i < is_have s -> 0 <= arr_get (is_lens s) i <= 15)
  /\ (forall i, 0 <= i < 19 -> 0 <= arr_get (is_lens s) i <= 15).

Lemma BITSv3 : forall h, 0 <= wrap16 (BITSv h 3) <= 7.
Proof. intros h. pose proof (BITSv_bound h 3 ltac:(lia)). rewrite wrap16_id by lia. lia. Qed.


Lemma RES2_step3 {A B} (m1 m2 : AM A) (f1 f2 : A -> AM B) w1 w2 a1 a2 w1' w2' :
  m1 w1 = ARun a1 w1' -> m2 w2 = ARun a2 w2' -> RES2 (f1 a1 w1') (f2 a2 w2') -> RES2 (abind m1 f1 w1) (abind m2 f2 w2).
Proof. intros E1 E2 H. unfold abind. rewrite E1, E2. exact H. Qed.
Ltac rstep3 lem := aflat; eapply RES2_step3; [apply lem | apply lem |]; cbv beta iota.

Section Tables.
  Variable flush : Z.
  Hypothesis fastc : FASTC.

  
  
  

  Lemma lenlens_while1_cong : forall k s1 s2 c r,
    FLL s1 c r -> is_mode s1 = LENLENS -> IEQ s1 s2 -> UW s1 c r ->
    RES2 (lenlens_while1 k (mkW s1 c r)) (lenlens_while1 k (mkW s2 c r)).
  Proof.
    induction k as [|k IH]; intros s1 s2 c r HF E HQ HU.
    - cbn [lenlens_while1]. apply RES2_ret; apply WMID_mk; assumption.
    - notHB HU E W5 F0. pose proof HQ as HQ0. pose proof HF as (HC & Hnc & Hnl & Hnd & Hh & HLs). ieq_open HQ E.
      pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CA1 & _).
      rewrite !lenlens_while1_S.
      rstep gs_eq. nrm s1 s2 W5 F0.
      destruct (Z.ltb_spec (is_have s1) (is_ncode s1)) as [LT|GE].
      + pose proof (order_a_range (is_have s1) ltac:(lia)) as OR.
        aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta.
        unfold BITS. rstep gr_eq. rstep gs_eq. nrm s1 s2 W5 F0. unfold set_lens. rstep us_eq. nrm s1 s2 W5 F0. rstep us_eq. nrm s1 s2 W5 F0.
        unfold DROPBITS. rstep ur_eq. rewrite wrap32_id by lia.
        apply IH.
        * split; [core_keep HC; apply CORE_length; exact HC|]. sacc. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
          intros j Hj. rewrite arr_get_set. unfold arr_inb. rewrite CA1.
          replace ((0 <=? arr_get order_a (is_have s1)) && (arr_get order_a (is_have s1) <? 320)) with true by (symmetry; rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt; lia).
          destruct (Z.eqb_spec (arr_get order_a (is_have s1)) (arr_get order_a j)) as [Ej|Ej]; cbn [andb]; [apply BITSv3|].
          apply HLs. destruct (Z.eq_dec j (is_have s1)) as [->|]; [congruence|lia].
        * sacc. exact E.
        * ieq_close E; try (rewrite !arr_len_set; assumption).
          intros j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite QLlens, CA1.
          replace ((0 <=? arr_get order_a (is_have s1)) && (arr_get order_a (is_have s1) <? 320)) with true by (symmetry; rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt; lia).
          destruct (Z.eqb_spec (arr_get order_a (is_have s1)) (arr_get order_a j)) as [Ej|Ej]; cbn [andb]; [reflexivity|].
          apply Qlens1. destruct (Z.eq_dec j (is_have s1)) as [->|]; [congruence|lia].
        * uw0 W5 F0.
      + apply RES2_ret; apply WMID_mk; [exact HQ0 | exact HU].
  Qed.

  
  
  

  
  Lemma lens_repeat_cong : forall copy len s1 s2 c r,
    CORE s1 -> is_mode s1 = CODELENS -> IEQ s1 s2 -> UW s1 c r ->
    0 <= copy -> 0 <= is_have s1 -> is_have s1 + copy <= arr_len (is_lens s1) ->
    RES2 (lens_repeat copy len (mkW s1 c r)) (lens_repeat copy len (mkW s2 c r)).
  Proof.
    intros copy len s1 s2 c r HC E HQ HU Hc Hh Hhl.
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CA1 & _).
    assert (Hhc : is_have s1 + copy < 2 ^ 32) by (rewrite CA1 in Hhl; lia). notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E.
    destruct (lens_repeat_eq copy len s1 c r Hc Hh Hhc) as (l1 & E1 & L1 & G1).
    destruct (lens_repeat_eq copy len s2 c r Hc ltac:(rewrite Qhave; exact Hh) ltac:(rewrite Qhave; exact Hhc)) as (l2 & E2 & L2 & G2).
    rewrite E1, E2. rewrite Qhave. cbn [RES2]. split; [reflexivity|]. apply WMID_mk; [|uw0 W5 F0].
    ieq_close E; try (rewrite ?L1, ?L2; assumption).
    intros i Hi. rewrite G1, G2, QLlens, Qhave. destruct ((is_have s1 <=? i) && (i <? is_have s1 + copy) && (i <? arr_len (is_lens s1))) eqn:C; [reflexivity|].
    apply Qlens2. destruct Hi as [Hi|Hi]; [left; exact Hi|].
    destruct (Z.lt_ge_cases i (is_have s1)); [right; lia|]. exfalso.
    rewrite (proj2 (Z.leb_le _ _)) in C by lia. rewrite (proj2 (Z.ltb_lt i (is_have s1 + copy))) in C by lia. cbn [andb] in C.
    apply Z.ltb_ge in C. lia.
  Qed.

  
  Lemma codelens_body_cong : forall s1 s2 c r,
    CL s1 c r -> is_have s1 < is_nlen s1 + is_ndist s1 -> IEQ s1 s2 -> UW s1 c r ->
    RES2 (codelens_body (mkW s1 c r)) (codelens_body (mkW s2 c r)).
  Proof.
    intros s1 s2 c r HCL Hlt HQ HU.
    pose proof HCL as (HC & HR & E & HCm & Hbx & Hnl & Hnd & Hh & HLs & HT & HWF & HWB).
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CA1 & _).
    notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E.
    unfold codelens_body.
    rstep gs_eq. nrm s1 s2 W5 F0.
    unfold DECODE1 at 1 2. aflat.
    eapply RES2_bind_lock; [apply DECODE_k_LOCK; intros h; exact (tbl_eq_DECODE1 s1 s2 CODES _ _ Qctbl h) | exact HQ0 | exact HU |].
    intros here r1 HU1 E1. cbv beta.
    destruct (code_val here <? 16) eqn:V16.
    - 
      unfold DROPBITS. rstep ur_eq. rstep gs_eq. nrm s1 s2 W5 F0. unfold set_lens. rstep us_eq. nrm s1 s2 W5 F0. rstep us_eq. nrm s1 s2 W5 F0.
      apply RES2_ret. apply WMID_mk; [|uw0 W5 F0].
      ieq_close E; try (rewrite !arr_len_set; assumption).
      intros i Hi. rewrite !arr_get_set. unfold arr_inb. rewrite QLlens.
      destruct ((is_have s1 =? i) && _) eqn:C; [reflexivity|]. apply Qlens2.
      destruct Hi as [Hi|Hi]; [left; exact Hi|]. rewrite wrap32_id in Hi by lia.
      destruct (Z.lt_ge_cases i (is_have s1)); [right; lia|]. exfalso.
      rewrite CA1 in C. rewrite (proj2 (Z.eqb_eq (is_have s1) i)) in C by lia. cbn [andb] in C.
      rewrite (proj2 (Z.leb_le 0 (is_have s1))) in C by lia. rewrite (proj2 (Z.ltb_lt (is_have s1) 320)) in C by lia. discriminate C.
    - 
      assert (KT : forall len copy rk, UW s1 c rk -> 0 <= copy ->
        RES2 ((do s <- gs (fun s0 => s0);
               if is_nlen s + is_ndist s <? is_have s + copy then go_bad MSG_invalid_bit_length_repeat;; aret false
               else lens_repeat copy len;; aret true)%am (mkW s1 c rk))
             ((do s <- gs (fun s0 => s0);
               if is_nlen s + is_ndist s <? is_have s + copy then go_bad MSG_invalid_bit_length_repeat;; aret false
               else lens_repeat copy len;; aret true)%am (mkW s2 c rk))).
      { intros len copy rk HUk Hc. rstep gs_eq. nrm s1 s2 W5 F0.
        destruct (Z.ltb_spec (is_nlen s1 + is_ndist s1) (is_have s1 + copy)) as [LT|GE].
        - unfold go_bad, set_msg, set_mode. aflat. rstep uc_eq. rstep us_eq. apply RES2_ret. wmid E W5 F0.
        - aflat. eapply RES2_bind; [apply lens_repeat_cong; [exact HC | exact E | exact HQ0 | exact HUk | exact Hc | lia | rewrite CA1; lia]|].
          intros [] sa sb c2 r2 HQ2 HU2 _. apply RES2_ret. apply WMID_mk; assumption. }
      destruct (code_val here =? 16).
      + aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU1 |]. intros [] r2 HU2 _. cbv beta. aflat.
        unfold DROPBITS at 1 2. rstep ur_eq. rstep gs_eq. nrm s1 s2 W5 F0.
        destruct (is_have s1 =? 0) eqn:H0.
        * unfold go_bad, set_msg, set_mode. aflat. rstep uc_eq. rstep us_eq. rstep aret_eq. apply RES2_ret. wmid E W5 F0.
        * rewrite (Qlens2 (is_have s1 - 1)) by (right; apply Z.eqb_neq in H0; lia).
          unfold BITS. aflat. rstep gr_eq. rstep ur_eq. rstep aret_eq.
          apply KT; [apply (UW_regs s1 c r2); [exact HU2| reflexivity | reflexivity] | pose proof (BITSv_bound (ir_hold (irset_bits (irset_hold r2 (Z.shiftr (ir_hold r2) (code_bits here))) (wrap32 (ir_bits r2 - code_bits here)))) 2 ltac:(lia)); lia].
      + destruct (code_val here =? 17).
        * aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU1 |]. intros [] r2 HU2 _. cbv beta. aflat.
          unfold DROPBITS at 1 2. rstep ur_eq. unfold BITS. rstep gr_eq. rstep ur_eq. rstep aret_eq.
          apply KT; [apply (UW_regs s1 c r2); [exact HU2| reflexivity | reflexivity] | match goal with |- 0 <= 3 + BITSv ?h ?n => pose proof (BITSv_bound h n ltac:(lia)); lia end].
        * aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU1 |]. intros [] r2 HU2 _. cbv beta. aflat.
          unfold DROPBITS at 1 2. rstep ur_eq. unfold BITS. rstep gr_eq. rstep ur_eq. rstep aret_eq.
          apply KT; [apply (UW_regs s1 c r2); [exact HU2| reflexivity | reflexivity] | match goal with |- 0 <= 11 + BITSv ?h ?n => pose proof (BITSv_bound h n ltac:(lia)); lia end].
  Qed.

  Lemma codelens_while_cong : forall k s1 s2 c r,
    CL s1 c r -> IEQ s1 s2 -> UW s1 c r ->
    RES2 (codelens_while k (mkW s1 c r)) (codelens_while k (mkW s2 c r)).
  Proof.
    induction k as [|k IH]; intros s1 s2 c r HCL HQ HU.
    - cbn [codelens_while]. apply RES2_ret; apply WMID_mk; assumption.
    - pose proof HCL as (HC & HR & E & HCm & Hbx & Hnl & Hnd & Hh & HLs & HT & HWF & HWB).
      notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E.
      rewrite !codelens_while_S. rstep gs_eq. nrm s1 s2 W5 F0.
      destruct (Z.ltb_spec (is_have s1) (is_nlen s1 + is_ndist s1)) as [LT|GE]; [|apply RES2_ret; apply WMID_mk; [exact HQ0|exact HU]].
      pose proof (codelens_body_spec c s1 r HCL LT) as B.
      eapply RES2_bind; [exact (codelens_body_cong s1 s2 c r HCL LT HQ0 HU)|].
      intros b sa sb c' r' HQ' HU' Eb. rewrite Eb in B.
      destruct b; [|apply RES2_ret; apply WMID_mk; assumption].
      destruct B as (-> & HCL' & _). apply IH; assumption.
  Qed.

  
  
  

  Lemma arm_CODELENS_cong : arm_cong CODELENS CL (arm_CODELENS ivar_ref flush).
  Proof.
    intros s1 s2 c r HCL E HQ HU.
    pose proof HCL as (HC & HR & _ & HCm & Hbx & Hnl & Hnd & Hh & HLs & HT & HWF & HWB).
    notHB HU E W5 F0. pose proof HQ as HQ0.
    unfold arm_CODELENS.
    pose proof (codelens_while_spec c 321 s1 r HCL ltac:(cbn; lia)) as W.
    aflat. eapply RES2_bind; [exact (codelens_while_cong 321 s1 s2 c r HCL HQ0 HU)|].
    intros [] t1 t2 c' r' HQ' HU' Ew. rewrite Ew in W.
    pose proof HQ' as HQ1.
    destruct W as [(-> & HCL1 & Hh1 & En1 & Ed1 & _)|(Hm1 & _)].
    2:{ ieq_open HQ' Hm1. rstep gs_eq. sacc. rewrite Qmode, Hm1. change (BAD =? BAD) with true. cbv iota.
        apply RES2_ret. apply WMID_mk; assumption. }
    pose proof HCL1 as (HC1 & HR1 & E1 & HCm1 & _ & Hnl1 & Hnd1 & Hh1' & HLs1 & HT1 & HWF1 & HWB1).
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    clear HQ0. notHB HU' E1 W5' F0'. ieq_open HQ' E1.
    rstep gs_eq. nrm t1 t2 W5' F0'. rewrite Qmode, E1. change (CODELENS =? BAD) with false. cbv iota.
    rewrite (Qlens2 256) by (right; lia).
    destruct (arr_get (is_lens t1) 256 =? 0).
    { unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. wmid E1 W5' F0'. }
    
    pose proof (inflate_table_TBLg LENS (is_lens t1) 0 (is_nlen t1) (is_codes t1) 0 9 (is_work t1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; apply HLs1; lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia) ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite CB3; lia)) as TL.
    pose proof (inflate_table_agree LENS (is_lens t1) (is_lens t2) 0 (is_nlen t1) (is_codes t1) (is_codes t2) 0 9 (is_work t1) (is_work t2)
                  ltac:(lia) ltac:(rewrite CB2; lia) QLwork ltac:(intros i Hi; apply HLs1; lia) ltac:(intros i Hi; apply Qlens2; right; lia)
                  ltac:(intros X; discriminate X) ltac:(lia) QLcodes) as AL.
    destruct (inflate_table LENS (is_lens t1) 0 (is_nlen t1) (is_codes t1) 0 9 (is_work t1)) as [[[[retL tblL] nextL] lenbitsL] workL].
    destruct (inflate_table LENS (is_lens t2) 0 (is_nlen t1) (is_codes t2) 0 9 (is_work t2)) as [[[[retL2 tblL2] nextL2] lenbitsL2] workL2].
    destruct AL as (-> & -> & -> & ALt & ALw & ALa & ALo). destruct TL as [[TL5 TL6] TL].
    cbv beta iota. aflat. rstep3 us_eq. aflat. rstep ur_eq.
    destruct (Z.eqb_spec retL 0) as [RL0|RL0]; cbn [negb].
    2:{ unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. apply WMID_mk; [|uw0 W5' F0'].
        ieq_close E1; try (rewrite ?ALt, ?ALw; first [assumption | reflexivity]). }
    specialize (TL RL0). destruct TL as (TL1 & TL2 & TL3 & TL4). cbn [it_room] in TL2. unfold ENOUGH_LENS in TL2.
    assert (TYL : ty_ok LENS (lens_list (is_lens t1) 0 (is_nlen t1)) 9) by (cbn [ty_ok]; rewrite NC_lens_list by lia; lia).
    
    rstep gs_eq. sacc. ieq_rw t1 t2.
    pose proof (inflate_table_TBLg DISTS (is_lens t1) (is_nlen t1) (is_ndist t1) tblL nextL 6 workL
                  ltac:(lia) ltac:(rewrite TL6, CB2; lia) ltac:(intros i Hi; apply HLs1; lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; lia) ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite TL5, CB3; lia)) as TD.
    pose proof (inflate_table_agree DISTS (is_lens t1) (is_lens t2) (is_nlen t1) (is_ndist t1) tblL tblL2 nextL 6 workL workL2
                  ltac:(lia) ltac:(rewrite TL6, CB2; lia) ALw ltac:(intros i Hi; apply HLs1; lia) ltac:(intros i Hi; apply Qlens2; right; lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ALt) as AD.
    destruct (inflate_table DISTS (is_lens t1) (is_nlen t1) (is_ndist t1) tblL nextL 6 workL) as [[[[retD tblD] nextD] distbitsD] workD].
    destruct (inflate_table DISTS (is_lens t2) (is_nlen t1) (is_ndist t1) tblL2 nextL 6 workL2) as [[[[retD2 tblD2] nextD2] distbitsD2] workD2].
    destruct AD as (-> & -> & -> & ADt & ADw & ADa & ADo). destruct TD as [[TD5 TD6] TD].
    cbv beta iota. aflat. rstep3 us_eq. aflat. rstep ur_eq.
    destruct (Z.eqb_spec retD 0) as [RD0|RD0]; cbn [negb].
    2:{ unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. apply WMID_mk; [|uw0 W5' F0'].
        ieq_close E1; try (rewrite ?ADt, ?ADw, ?ALt, ?ALw; first [assumption | reflexivity]). }
    specialize (TD RD0). destruct TD as (TD1 & TD2 & TD3 & TD4). cbn [it_room] in TD2. unfold ENOUGH_DISTS in TD2.
    assert (TYD : ty_ok DISTS (lens_list (is_lens t1) (is_nlen t1) (is_ndist t1)) 6) by (cbn [ty_ok]; rewrite NC_lens_list by lia; lia).
    unfold set_mode at 1 2. aflat. rstep us_eq.
    
    match goal with |- RES2 (_ (mkW ?a1 _ ?rr)) (_ (mkW ?a2 _ _)) =>
      assert (HQ3 : IEQ a1 a2); [| assert (HC3 : CORE a1); [| assert (HU3 : UW a1 c rr)]] end.
    { ieq_close E1; try (rewrite ?ADt, ?ADw, ?ALt, ?ALw; first [assumption | reflexivity]).
      all: cbn [tbl_eq].
      - exists (nextL - 0). split.
        + apply (TBLg_ext LENS (fun x => arr_get tblL (0 + x))); [|exact TL3]. intros x Hx. apply TD4. lia.
        + intros i Hi. destruct (ADo i ltac:(lia) RD0 TYD) as [-> ->]. apply ALa; [|exact RL0|exact TYL]. right. rewrite CB3. lia.
      - exists (nextD - nextL). split; [exact TD3|]. intros i Hi. apply ADa; [|exact RD0|exact TYD]. right. rewrite TL5, CB3. lia. }
    { core_keep HC1; [rewrite TD6, TL6; reflexivity | rewrite TD5, TL5; reflexivity | apply CORE_length; exact HC1]. }
    { uw0 W5' F0'. }
    destruct (iv_flush_exits ivar_ref && (flush =? Z_TREES)).
    - apply RES2_leave. apply WMID_mk; [exact HQ3 | exact HU3].
    - apply (arm_LEN__cong fastc); [exact HC3 | reflexivity | exact HQ3 | exact HU3].
  Qed.

  
  
  

  Lemma lenlens_while2_cong : forall k s1 s2 c r,
    CORE s1 -> 0 <= is_have s1 -> is_mode s1 = LENLENS -> IEQ s1 s2 -> UW s1 c r ->
    RES2 (lenlens_while2 k (mkW s1 c r)) (lenlens_while2 k (mkW s2 c r)).
  Proof.
    induction k as [|k IH]; intros s1 s2 c r HC Hh E HQ HU.
    - cbn [lenlens_while2]. apply RES2_ret; apply WMID_mk; assumption.
    - notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E.
      pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CA1 & _).
      rewrite !lenlens_while2_S. rstep gs_eq. nrm s1 s2 W5 F0.
      destruct (Z.ltb_spec (is_have s1) 19) as [LT|GE]; [|apply RES2_ret; apply WMID_mk; [exact HQ0 | exact HU]].
      pose proof (order_a_range (is_have s1) ltac:(lia)) as OR.
      unfold set_lens. rstep us_eq. nrm s1 s2 W5 F0. rstep us_eq. nrm s1 s2 W5 F0. rewrite wrap32_id by lia.
      apply IH.
      + core_keep HC; apply CORE_length; exact HC.
      + sacc. lia.
      + sacc. exact E.
      + ieq_close E; try (rewrite !arr_len_set; assumption).
        intros j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite QLlens, CA1.
        replace ((0 <=? arr_get order_a (is_have s1)) && (arr_get order_a (is_have s1) <? 320)) with true by (symmetry; rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt; lia).
        destruct (Z.eqb_spec (arr_get order_a (is_have s1)) (arr_get order_a j)) as [Ej|Ej]; cbn [andb]; [reflexivity|].
        apply Qlens1. destruct (Z.eq_dec j (is_have s1)) as [->|]; [congruence|lia].
      + uw0 W5 F0.
  Qed.

  Lemma arm_LENLENS_cong : arm_cong LENLENS LL (arm_LENLENS ivar_ref flush).
  Proof.
    intros s1 s2 c r HLL E HQ HU.
    pose proof HLL as (HC & HR & _ & HCm & Hb8 & Hnc & Hnl & Hnd & Hh & HLs & HWF & HWB).
    notHB HU E W5 F0. pose proof HQ as HQ0.
    unfold arm_LENLENS.
    pose proof (lenlens_while1_spec c 19 s1 r HLL ltac:(cbn; lia)) as W1.
    aflat. eapply RES2_bind.
    { apply lenlens_while1_cong; [|exact E|exact HQ0|exact HU]. split; [exact HC|]. repeat (split; [lia|]). exact HLs. }
    intros [] t1 t2 c' r1 HQ1 HU1 Ew. rewrite Ew in W1.
    destruct W1 as (-> & HLL1 & Hh1 & Enc & Enl & End & _ & _ & _ & Ecd & Ewk).
    pose proof HLL1 as (HC1 & HR1 & E1 & HCm1 & Hb1 & Hnc1 & Hnl1 & Hnd1 & Hh1' & HLs1 & HWF1 & HWB1).
    pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CB1 & CB2 & CB3 & _ & _).
    notHB HU1 E1 W5' F0'.
    destruct (lenlens_while2_spec c 19 t1 r1 HC1 ltac:(lia) ltac:(cbn; lia) HLs1) as (lens19 & EQ2 & HL19 & HLs19).
    aflat. eapply RES2_bind; [apply lenlens_while2_cong; [exact HC1|lia|exact E1|exact HQ1|exact HU1]|].
    intros [] u1 u2 c'' r2 HQ2 HU2 Ew2. rewrite EQ2 in Ew2. injection Ew2; intros <- <- <-.
    assert (HLs' : forall i, 0 <= i < 0 + 19 -> 0 <= arr_get lens19 i <= 7).
    { intros i Hi. destruct (order_a_onto i ltac:(lia)) as [j [Hj <-]]. apply HLs19. exact Hj. }
    clear HQ0. pose proof HQ2 as HQ0. 
    assert (E2 : is_mode (iset_have (iset_lens t1 lens19) 19) = LENLENS) by (sacc; exact E1).
    ieq_open HQ2 E2. revert Qlens1 QLlens QLwork QLcodes Qhave. sacc. intros Qlens1 QLlens QLwork QLcodes Qhave.
    assert (HLeq : forall i, 0 <= i < 0 + 19 -> arr_get (is_lens u2) i = arr_get lens19 i).
    { intros i Hi. destruct (order_a_onto i ltac:(lia)) as [j [Hj <-]]. apply Qlens1. exact Hj. }
    rstep gs_eq. sacc. ieq_rw (iset_have (iset_lens t1 lens19) 19) u2.
    revert Qnlen Qndist. sacc. intros Qnlen Qndist. rewrite ?Qnlen, ?Qndist.
    pose proof (inflate_table_TBLg CODES lens19 0 19 (is_codes t1) 0 7 (is_work t1)
                  ltac:(lia) ltac:(rewrite CB2; lia) ltac:(intros i Hi; pose proof (HLs' i Hi); lia)
                  ltac:(cbn [ty_ok]; rewrite NC_lens_list by lia; split; [lia|]; split; [lia|]; apply lens_list_forall; intros i Hi; pose proof (HLs' i Hi); lia)
                  ltac:(lia) ltac:(lia) ltac:(cbn [it_room]; rewrite CB3; lia)) as TC.
    pose proof (inflate_table_agree CODES lens19 (is_lens u2) 0 19 (is_codes t1) (is_codes u2) 0 7 (is_work t1) (is_work u2)
                  ltac:(lia) ltac:(rewrite CB2; lia) QLwork ltac:(intros i Hi; pose proof (HLs' i Hi); lia) HLeq
                  ltac:(intros _; lia) ltac:(lia) QLcodes) as AC.
    destruct (inflate_table CODES lens19 0 19 (is_codes t1) 0 7 (is_work t1)) as [[[[retC tblC] nextC] lenbitsC] workC].
    destruct (inflate_table CODES (is_lens u2) 0 19 (is_codes u2) 0 7 (is_work u2)) as [[[[retC2 tblC2] nextC2] lenbitsC2] workC2].
    destruct AC as (-> & -> & -> & ACt & ACw & ACa & ACo). destruct TC as [[TC5 TC6] TC].
    cbv beta iota. aflat. rstep3 us_eq. aflat. rstep ur_eq.
    destruct (Z.eqb_spec retC 0) as [RC0|RC0]; cbn [negb].
    2:{ unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. apply WMID_mk; [|uw0 W5' F0'].
        ieq_close E1; try (rewrite ?ACt, ?ACw; first [assumption | reflexivity]). }
    specialize (TC RC0). destruct TC as (TC1 & TC2 & TC3 & TC4). cbn [it_room] in TC2.
    assert (TYC : ty_ok CODES (lens_list lens19 0 19) 7).
    { cbn [ty_ok]. rewrite NC_lens_list by lia. split; [lia|]. split; [lia|]. apply lens_list_forall. intros i Hi. pose proof (HLs' i Hi). lia. }
    aflat. rstep us_eq. unfold set_mode at 1 2. aflat. rstep us_eq.
    apply arm_CODELENS_cong.
    - 
      unfold CL. sacc. split; [core_keep HC1; [rewrite HL19, CB1; reflexivity | rewrite TC6; reflexivity | rewrite TC5; reflexivity | apply CORE_length; exact HC1]|].
      split; [eapply REGS_cview; [apply REGS_ret; exact HR1|reflexivity|reflexivity]|].
      split; [reflexivity|]. split; [common_keep HCm1|]. split; [left; exact Hb1|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [intros i Hi; exfalso; lia|].
      split; [cbn [cpok]; split; [lia|]; exists (nextC - 0); split; [lia|]; exact TC3|].
      split; [exact HWF1|exact HWB1].
    - reflexivity.
    - ieq_close E1; try (rewrite ?ACt, ?ACw; first [assumption | reflexivity]).
      + intros i [Hi|Hi]; [apply HLeq; lia|exfalso; lia].
      + cbn [tbl_eq]. exists (nextC - 0). split; [exact TC3|]. intros i Hi. apply ACa; [|exact RC0|exact TYC]. right. rewrite CB3. lia.
    - uw0 W5' F0'.
  Qed.

  
  
  

  Definition FW (s : inflate_state) (c : icall) (r : iregs) : Prop := WINV (mkW s c r).

  Lemma arm_TABLE_cong : arm_cong TABLE FW (arm_TABLE ivar_ref flush).
  Proof.
    intros s1 s2 c r HW E HQ HU. unfold FW in HW. pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb14].
    pose proof (CORE_length s1 HC) as HL0.
    notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E. unfold arm_TABLE.
    aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 E1.
    destruct (NEEDBITS_spec c 14 s1 r HR ltac:(lia)) as [(r1' & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1' & EQ & _)]; rewrite EQ in E1; [|discriminate E1].
    injection E1; intros ->. cbv beta.
    pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _).
    pose proof HR1 as (_ & _ & _ & _ & _ & _ & [RB1 RHO1] & _).
    unfold BITS, DROPBITS.
    aflat. rstep gr_eq. aflat. rstep us_eq. aflat. rstep ur_eq.
    aflat. rstep gr_eq. aflat. rstep us_eq. aflat. rstep ur_eq.
    aflat. rstep gr_eq. aflat. rstep us_eq. aflat. rstep ur_eq.
    aflat. rstep gs_eq. nrm s1 s2 W5 F0.
    rewrite (wrap32_id (ir_bits r1 - 5)) by lia. rewrite (wrap32_id (ir_bits r1 - 5 - 5)) by lia. rewrite (wrap32_id (ir_bits r1 - 5 - 5 - 4)) by lia.
    rewrite !BITSv_mod by (repeat (try apply Z.shiftr_nonneg); lia).
    pose proof (mod_pow2_range (ir_hold r1) 5 ltac:(lia)) as M1.
    pose proof (mod_pow2_range (Z.shiftr (ir_hold r1) 5) 5 ltac:(lia)) as M2.
    pose proof (mod_pow2_range (Z.shiftr (Z.shiftr (ir_hold r1) 5) 5) 4 ltac:(lia)) as M3.
    match goal with |- RES2 (_ (mkW _ _ ?r4)) _ => set (r' := r4) in *; assert (HR' : REGS c r') end.
    { subst r'. apply REGS_holdbits; [apply REGS_holdbits; [apply REGS_holdbits; [exact HR1|]|]|].
      all: repeat (apply HB_drop); try (split; [exact RB1|exact RHO1]); lia. }
    destruct ((286 <? _) || (30 <? _)) eqn:Cbad.
    - unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. wmid E W5 F0.
    - apply Bool.orb_false_iff in Cbad as [C1 C2]. apply Z.ltb_ge in C1. apply Z.ltb_ge in C2.
      aflat. rstep us_eq. unfold set_mode at 1 2. aflat. rstep us_eq.
      apply arm_LENLENS_cong.
      + unfold LL. sacc. split; [core_keep HC; exact HL0|]. split; [exact HR'|]. split; [reflexivity|]. split; [common_keep HCm|].
        subst r'. sacc. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [intros k Hk; exfalso; lia|]. split; [rewrite Eo1; exact HWF|rewrite Ep1; exact HWB].
      + reflexivity.
      + ieq_close E. intros k Hk. exfalso. lia.
      + uw0 W5 F0.
  Qed.
End Tables.
End RefInflateEqT.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqS.RefInflateEqT.

Module RefInflateEqF.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import FunctionalExtensionality.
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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeF1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeF2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqA1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateEqA2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Lemma land_zmask_any : forall h n, 0 <= n < 32 -> Z.land h (zmask n) = h mod 2 ^ n.
Proof.
  intros h n Hn. rewrite zmask_pow2 by lia.
  replace (2 ^ n - 1) with (Z.ones n) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  apply Z.land_ones. lia.
Qed.

Lemma land_zmask_range : forall h n, 0 <= n < 32 -> 0 <= Z.land h (zmask n) < 2 ^ n.
Proof. intros h n Hn. rewrite land_zmask_any by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.

Lemma code_val_range : forall e, 0 <= code_val e <= 65535.
Proof.
  intros e. unfold code_val. split; [apply Z.land_nonneg; right; lia|].
  replace 65535 with (Z.ones 16) by reflexivity. rewrite Z.land_ones by lia.
  change (Z.ones 16) with (2 ^ 16 - 1). pose proof (Z.mod_pos_bound (Z.shiftr e 16) (2 ^ 16) ltac:(lia)). lia.
Qed.

Lemma wrap32_range' : forall z, 0 <= wrap32 z < 2 ^ 32.
Proof. intros z. apply wrap32_range. Qed.





Section FastCong.
  Variable x1 : ffx.
Variable x2 : ffx.
Variable s1 : inflate_state.
Variable s2 : inflate_state.

  
  Hypothesis EXin : x_input x2 = x_input x1.
  Hypothesis EXlast : x_last x2 = x_last x1.
  Hypothesis EXbeg : x_beg x2 = x_beg x1.
  Hypothesis EXend : x_end x2 = x_end x1.
  Hypothesis EXws : x_wsize x2 = x_wsize x1.
  Hypothesis EXwh : x_whave x2 = x_whave x1.
  Hypothesis EXwn : x_wnext x2 = x_wnext x1.
  Hypothesis EXlm : x_lmask x2 = x_lmask x1.
  Hypothesis EXdm : x_dmask x2 = x_dmask x1.
  Hypothesis EXsane : x_sane x2 = x_sane x1.
  Definition W (j : Z) : Prop := arr_get (x_window x2) j = arr_get (x_window x1) j.
  Hypothesis EW : forall j, 0 <= j < x_whave x1 -> W j.

  
  Hypothesis Xwh : 0 <= x_whave x1.
  Hypothesis Xwn : 0 <= x_wnext x1.
  Hypothesis Xws : 0 <= x_wsize x1 < 2 ^ 32.
  Hypothesis Xz : x_wsize x1 = 0 -> x_whave x1 = 0 /\ x_wnext x1 = 0.
  Hypothesis Xnz : x_wsize x1 <> 0 -> x_wnext x1 < x_wsize x1 /\ x_whave x1 <= x_wsize x1.
  Hypothesis Xfill : x_wsize x1 <> 0 -> x_whave x1 < x_wsize x1 -> x_wnext x1 = x_whave x1.
  Hypothesis Xsane : x_sane x1 = 1.

  
  Hypothesis EL : is_lencode s2 = is_lencode s1.
  Hypothesis ED : is_distcode s2 = is_distcode s1.
  Variable okL : Z -> Prop.
Variable okD : Z -> Prop.
  Hypothesis HL0 : forall i, okL i -> code_at s2 (is_lencode s1) i = code_at s1 (is_lencode s1) i.
  Hypothesis HL1 : forall h, okL (Z.land h (x_lmask x1)).
  Hypothesis HL2 : forall i h, okL i ->
    let e := code_at s1 (is_lencode s1) i in
    code_op e <> 0 -> Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
    okL (code_val e + Z.land h (zmask (code_op e))).
  Hypothesis HD0 : forall i, okD i -> code_at s2 (is_distcode s1) i = code_at s1 (is_distcode s1) i.
  Hypothesis HD1 : forall h, okD (Z.land h (x_dmask x1)).
  Hypothesis HD2 : forall i h, okD i ->
    let e := code_at s1 (is_distcode s1) i in
    Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
    okD (code_val e + Z.land h (zmask (code_op e))).

  
  
  

  Lemma fpull_c : forall f, fpull x2 f = fpull x1 f.
  Proof. intros f. unfold fpull. rewrite EXin. reflexivity. Qed.

  Lemma fpull2_if_c : forall f, fpull2_if x2 f = fpull2_if x1 f.
  Proof. intros f. unfold fpull2_if. rewrite !fpull_c. reflexivity. Qed.

  Lemma cp1_c : forall f, (forall i, f_from f = FWin i -> W i) -> cp1 x2 f = cp1 x1 f.
  Proof.
    intros f Hw. unfold cp1. destruct (f_from f) as [i|i] eqn:Ef; [| reflexivity].
    rewrite (Hw i eq_refl). reflexivity.
  Qed.

  Lemma cp1_fields : forall x f,
    f_in (cp1 x f) = f_in f /\ f_out (cp1 x f) = f_out f + 1 /\ f_hold (cp1 x f) = f_hold f /\ f_bits (cp1 x f) = f_bits f
    /\ f_len (cp1 x f) = f_len f /\ f_dist (cp1 x f) = f_dist f /\ f_op (cp1 x f) = f_op f /\ f_from (cp1 x f) = from_succ (f_from f).
  Proof. intros x f. unfold cp1. destruct f; cbn. repeat split; reflexivity. Qed.

  
  Definition SRC (n : Z) (f : ffs) : Prop :=
    match f_from f with
    | FOut _ => True
    | FWin i => forall j, i <= j < i + n -> W j
    end.

  Lemma SRC_le : forall n m f, SRC n f -> m <= n -> SRC m f.
  Proof. intros n m f H Hm. unfold SRC in *. destruct (f_from f); [| exact I]. intros j Hj. apply H. lia. Qed.

  Lemma SRC_cp1 : forall n f, SRC n f -> 1 <= n -> cp1 x2 f = cp1 x1 f /\ SRC (n - 1) (cp1 x1 f).
  Proof.
    intros n f H Hn. pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & _ & _ & _ & Efr).
    unfold SRC in *. rewrite Efr. destruct (f_from f) as [i|i] eqn:Ef; cbn [from_succ].
    - split; [apply cp1_c; intros i' E; rewrite Ef in E; injection E as <-; apply H; lia|]. intros j Hj. apply H. lia.
    - split; [apply cp1_c; intros i' E; rewrite Ef in E; discriminate E | exact I].
  Qed.

  
  Lemma SRC_set_op : forall n f v, SRC n f -> SRC n (fset_op f v). Proof. intros n f v H. exact H. Qed.
  Lemma SRC_set_len : forall n f v, SRC n f -> SRC n (fset_len f v). Proof. intros n f v H. exact H. Qed.

  
  
  

  
  Lemma loopZ_cong_inv : forall {A} (P : A -> Prop) (b1 b2 : A -> bool * A),
    (forall a, P a -> b2 a = b1 a /\ (fst (b1 a) = true -> P (snd (b1 a)))) ->
    forall n a, P a -> loopZ n b2 a = loopZ n b1 a.
  Proof.
    intros A P b1 b2 H n. remember (Z.to_nat n) as m eqn:Em. revert n Em.
    induction m as [|m IH]; intros n Em a Pa.
    - rewrite !loopZ_le0 by lia. reflexivity.
    - rewrite !(loopZ_step n) by lia. destruct (H a Pa) as [E HP]. rewrite E.
      destruct (b1 a) as [c a']. cbn [fst snd] in HP. destruct c; [| reflexivity]. apply IH; [lia | exact (HP eq_refl)].
  Qed.
  Lemma loopZ_inv : forall {A} (P : A -> Prop) (b : A -> bool * A),
    (forall a, P a -> P (snd (b a))) -> forall n a, P a -> P (loopZ n b a).
  Proof.
    intros A P b H n. remember (Z.to_nat n) as m eqn:Em. revert n Em.
    induction m as [|m IH]; intros n Em a Pa.
    - rewrite loopZ_le0 by lia. exact Pa.
    - rewrite (loopZ_step n) by lia. pose proof (H a Pa) as HP. destruct (b a) as [c a']. cbn [snd] in HP.
      destruct c; [apply IH; [lia | exact HP] | exact HP].
  Qed.

  
  Lemma copy_op_c : forall f, 1 <= f_op f <= 2 ^ 32 -> SRC (f_op f) f -> copy_op x2 f = copy_op x1 f.
  Proof.
    intros f Hop HS. unfold copy_op.
    apply (loopZ_cong_inv (fun g => 1 <= f_op g <= 2 ^ 32 /\ SRC (f_op g) g)); [| exact (conj Hop HS)].
    intros a [Ha Sa]. destruct (SRC_cp1 _ a Sa ltac:(lia)) as [E1 S1].
    pose proof (cp1_fields x1 a) as (_ & _ & _ & _ & _ & _ & Eop & _).
    cbv beta zeta. rewrite E1. facc. rewrite Eop. rewrite wrap32_id by lia.
    split; [reflexivity|]. cbn [fst snd]. intros Hc.
    destruct (Z.eqb_spec (f_op a - 1) 0) as [Z0|Z0]; [discriminate Hc|].
    split; [facc; lia | apply SRC_set_op; facc; exact S1].
  Qed.

  
  Definition W3 (g : ffs) : Prop := 0 <= f_len g < 2 ^ 32 /\ SRC (f_len g) g.
  Lemma copy_while3_c : forall f, W3 f -> copy_while3 x2 f = copy_while3 x1 f /\ W3 (copy_while3 x1 f).
  Proof.
    intros f Hf. unfold copy_while3.
    assert (STEP : forall a, W3 a ->
      (if 2 <? f_len a then let a' := cp1 x2 (cp1 x2 (cp1 x2 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a))
      = (if 2 <? f_len a then let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a))
      /\ W3 (snd (if 2 <? f_len a then let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a)))).
    { intros a [Ha Sa]. destruct (Z.ltb_spec 2 (f_len a)) as [L|L]; [| split; [reflexivity | exact (conj Ha Sa)]].
      destruct (SRC_cp1 _ a Sa ltac:(lia)) as [E1 S1]. pose proof (cp1_fields x1 a) as (_ & _ & _ & _ & El1 & _).
      destruct (SRC_cp1 _ (cp1 x1 a) S1 ltac:(lia)) as [E2 S2]. pose proof (cp1_fields x1 (cp1 x1 a)) as (_ & _ & _ & _ & El2 & _).
      destruct (SRC_cp1 _ (cp1 x1 (cp1 x1 a)) S2 ltac:(lia)) as [E3 S3]. pose proof (cp1_fields x1 (cp1 x1 (cp1 x1 a))) as (_ & _ & _ & _ & El3 & _).
      cbv beta zeta. rewrite E1, E2, E3. rewrite El3, El2, El1. rewrite wrap32_id by lia.
      split; [reflexivity|]. cbn [snd]. split; [facc; lia | apply SRC_set_len; facc; eapply SRC_le; [exact S3 | lia]]. }
    split.
    - apply (loopZ_cong_inv W3); [| exact Hf]. intros a Ha. destruct (STEP a Ha) as [E P]. split; [exact E | intros _; exact P].
    - apply (loopZ_inv W3); [| exact Hf]. intros a Ha. exact (proj2 (STEP a Ha)).
  Qed.

  
  Lemma copy_tail_c : forall f, 0 <= f_len f -> SRC (f_len f) f -> copy_tail x2 f = copy_tail x1 f.
  Proof.
    intros f Hlen HS. unfold copy_tail.
    destruct (Z.eqb_spec (f_len f) 0) as [Z0|Z0]; cbn [negb]; [reflexivity|].
    destruct (SRC_cp1 _ f HS ltac:(lia)) as [E1 HS1]. rewrite E1.
    pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & El1 & _). rewrite El1.
    destruct (Z.ltb_spec 1 (f_len f)) as [L|L]; [| reflexivity].
    destruct (SRC_cp1 _ (cp1 x1 f) HS1 ltac:(lia)) as [E2 _]. exact E2.
  Qed.

  
  Definition OUTSRC (g : ffs) : Prop := exists i, f_from g = FOut i.
  Lemma f_from_set_len : forall g v, f_from (fset_len g v) = f_from g. Proof. intros g v; destruct g; reflexivity. Qed.
  Lemma cp1_out_c : forall g, OUTSRC g -> cp1 x2 g = cp1 x1 g /\ OUTSRC (cp1 x1 g).
  Proof.
    intros g [i Hg]. split; [apply cp1_c; intros i' E; rewrite Hg in E; discriminate E|].
    pose proof (cp1_fields x1 g) as (_ & _ & _ & _ & _ & _ & _ & Efr). exists (i + 1). rewrite Efr, Hg. reflexivity.
  Qed.
  Lemma copy_do3_c : forall f, OUTSRC f -> copy_do3 x2 f = copy_do3 x1 f /\ OUTSRC (copy_do3 x1 f).
  Proof.
    intros f Hf. unfold copy_do3.
    assert (STEP : forall a, OUTSRC a ->
      (let a' := cp1 x2 (cp1 x2 (cp1 x2 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a'))
      = (let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a'))
      /\ OUTSRC (snd (let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a')))).
    { intros a Ha. destruct (cp1_out_c a Ha) as [E1 O1]. destruct (cp1_out_c _ O1) as [E2 O2]. destruct (cp1_out_c _ O2) as [E3 O3].
      cbv beta zeta. rewrite E1, E2, E3. split; [reflexivity|]. cbn [snd]. destruct O3 as [i Hi]. exists i. rewrite f_from_set_len. exact Hi. }
    split.
    - apply (loopZ_cong_inv OUTSRC); [| exact Hf]. intros a Ha. destruct (STEP a Ha) as [E P]. split; [exact E | intros _; exact P].
    - apply (loopZ_inv OUTSRC); [| exact Hf]. intros a Ha. exact (proj2 (STEP a Ha)).
  Qed.

  
  
  

  
  Lemma copy_tail_out_c : forall f, OUTSRC f -> copy_tail x2 f = copy_tail x1 f.
  Proof.
    intros f [i Hi]. unfold copy_tail.
    destruct (negb (f_len f =? 0)); [| reflexivity].
    assert (E1 : cp1 x2 f = cp1 x1 f) by (apply cp1_c; intros i' E; rewrite Hi in E; discriminate E). rewrite E1.
    pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & El1 & _ & _ & Efr). rewrite El1.
    destruct (1 <? f_len f); [| reflexivity].
    apply cp1_c. intros i' E. rewrite Efr, Hi in E. discriminate E.
  Qed.

  Lemma out_copy_c : forall f, out_copy x2 f = out_copy x1 f.
  Proof.
    intros f. unfold out_copy.
    destruct (copy_do3_c (fset_from f (FOut (f_out f - f_dist f))) ltac:(eexists; reflexivity)) as [E O].
    rewrite E. apply copy_tail_out_c. exact O.
  Qed.

  Lemma dist_tailcopy_c : forall f, 0 <= f_len f < 2 ^ 32 -> SRC (f_len f) f -> dist_tailcopy x2 f = dist_tailcopy x1 f.
  Proof.
    intros f Hlen HS. unfold dist_tailcopy.
    destruct (copy_while3_c f (conj Hlen HS)) as [E [Hl HS']]. rewrite E. apply copy_tail_c; [lia | exact HS'].
  Qed.

  
  Lemma win_place_c : forall f, 1 <= f_op f <= x_whave x1 -> 0 <= f_len f < 2 ^ 32 ->
    win_place x2 f = win_place x1 f
    /\ 0 <= f_len (win_place x1 f) <= f_len f /\ SRC (f_len (win_place x1 f)) (win_place x1 f).
  Proof.
    intros f Hop Hlen.
    assert (Hnz : x_wsize x1 <> 0) by (intros Z0; destruct (Xz Z0); lia).
    destruct (Xnz Hnz) as [Hwn Hwh].
    assert (CPW : forall g i, f_from g = FWin i -> 1 <= f_op g <= 2 ^ 32 -> 0 <= i -> i + f_op g <= x_whave x1 ->
              copy_op x2 g = copy_op x1 g).
    { intros g i Hg Hog Hi Hiw. apply copy_op_c; [exact Hog|]. unfold SRC. rewrite Hg. intros j Hj. apply EW. lia. }
    assert (KL : forall g, 1 <= f_op g < 2 ^ 32 -> f_len (copy_op x1 g) = f_len g /\ f_dist (copy_op x1 g) = f_dist g).
    { intros g Hg. rewrite copy_op_cpn by exact Hg. facc.
      destruct (cpn_keep x1 (Z.to_nat (f_op g)) g) as (_ & _ & _ & K4 & K5 & _). rewrite K4, K5. split; reflexivity. }
    unfold win_place. rewrite EXwn, EXws.
    destruct (Z.eqb_spec (x_wnext x1) 0) as [W0|W0].
    - 
      assert (Hfull : x_whave x1 = x_wsize x1)
        by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
      facc. destruct (Z.ltb_spec (f_op f) (f_len f)) as [C|C].
      + rewrite (wrap32_id (f_len f - f_op f)) by lia.
        set (f1 := fset_len (fset_from f (FWin (x_wsize x1 - f_op f))) (f_len f - f_op f)).
        rewrite (CPW f1 (x_wsize x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
        split; [reflexivity|]. facc.
        destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5]. rewrite K4. subst f1. facc.
        split; [lia|]. unfold SRC. facc. exact I.
      + split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
    - destruct (Z.ltb_spec (x_wnext x1) (f_op f)) as [C1|C1].
      + 
        assert (Hfull : x_whave x1 = x_wsize x1)
          by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
        facc. rewrite (wrap32_id (f_op f - x_wnext x1)) by lia.
        destruct (Z.ltb_spec (f_op f - x_wnext x1) (f_len f)) as [C2|C2].
        * rewrite (wrap32_id (f_len f - (f_op f - x_wnext x1))) by lia.
          set (f1 := fset_len (fset_op (fset_from f (FWin (x_wsize x1 + x_wnext x1 - f_op f))) (f_op f - x_wnext x1)) (f_len f - (f_op f - x_wnext x1))).
          rewrite (CPW f1 (x_wsize x1 + x_wnext x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
          destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5].
          set (f2 := copy_op x1 f1) in *. facc. rewrite ?K4, ?K5.
          replace (f_len f1) with (f_len f - (f_op f - x_wnext x1)) by reflexivity.
          destruct (Z.ltb_spec (x_wnext x1) (f_len f - (f_op f - x_wnext x1))) as [C3|C3].
          -- rewrite (wrap32_id (f_len f - (f_op f - x_wnext x1) - x_wnext x1)) by lia.
             set (f3 := fset_len (fset_op (fset_from f2 (FWin 0)) (x_wnext x1)) (f_len f - (f_op f - x_wnext x1) - x_wnext x1)).
             rewrite (CPW f3 0) by (subst f3; facc; first [reflexivity | lia]).
             split; [reflexivity|]. facc.
             destruct (KL f3 ltac:(subst f3; facc; lia)) as [K4' K5']. rewrite K4'. subst f3. facc.
             split; [lia|]. unfold SRC. facc. exact I.
          -- split; [reflexivity|]. facc. rewrite K4. subst f1. facc. split; [lia|].
             unfold SRC. facc. intros j Hj. apply EW. lia.
        * split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
      + 
        assert (Hwnh : x_wnext x1 <= x_whave x1)
          by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
        facc. destruct (Z.ltb_spec (f_op f) (f_len f)) as [C|C].
        * rewrite (wrap32_id (f_len f - f_op f)) by lia.
          set (f1 := fset_len (fset_from f (FWin (x_wnext x1 - f_op f))) (f_len f - f_op f)).
          rewrite (CPW f1 (x_wnext x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
          split; [reflexivity|]. facc.
          destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5]. rewrite K4. subst f1. facc.
          split; [lia|]. unfold SRC. facc. exact I.
        * split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
  Qed.

  
  
  

  Lemma fdrop_fields : forall f c,
    f_in (fdrop f c) = f_in f /\ f_out (fdrop f c) = f_out f /\ f_len (fdrop f c) = f_len f /\ f_dist (fdrop f c) = f_dist f
    /\ f_op (fdrop f c) = f_op f /\ f_from (fdrop f c) = f_from f /\ f_ob (fdrop f c) = f_ob f.
  Proof. intros f c. unfold fdrop. destruct f; cbn. repeat split; reflexivity. Qed.
  Lemma fpull_fields : forall x f,
    f_out (fpull x f) = f_out f /\ f_len (fpull x f) = f_len f /\ f_dist (fpull x f) = f_dist f
    /\ f_op (fpull x f) = f_op f /\ f_from (fpull x f) = f_from f /\ f_ob (fpull x f) = f_ob f.
  Proof. intros x f. unfold fpull. destruct f; cbn. repeat split; reflexivity. Qed.

  
  Lemma dist_refill_len : forall f op,
    f_len (if f_bits f <? op then let f1 := fpull x1 f in if f_bits f1 <? op then fpull x1 f1 else f1 else f) = f_len f.
  Proof.
    intros f op. destruct (f_bits f <? op); [| reflexivity]. cbv zeta.
    pose proof (fpull_fields x1 f) as (_ & L1 & _). destruct (f_bits (fpull x1 f) <? op); [| exact L1].
    pose proof (fpull_fields x1 (fpull x1 f)) as (_ & L2 & _). rewrite L2. exact L1.
  Qed.

  Lemma len_extra_c : forall op f, len_extra x2 op f = len_extra x1 op f.
  Proof. intros op f. unfold len_extra. rewrite !fpull_c. reflexivity. Qed.

  Lemma len_extra_len : forall op f, 0 <= f_len f < 2 ^ 32 -> 0 <= f_len (len_extra x1 op f) < 2 ^ 32.
  Proof.
    intros op f H. unfold len_extra. destruct (negb (op =? 0)); [| exact H]. cbv zeta.
    pose proof (fdrop_fields (fset_len (if f_bits f <? op then fpull x1 f else f)
                 (wrap32 (f_len (if f_bits f <? op then fpull x1 f else f) + Z.land (wrap32 (f_hold (if f_bits f <? op then fpull x1 f else f))) (zmask op)))) op) as (_ & _ & L & _).
    rewrite L. facc. apply wrap32_range'.
  Qed.

  Lemma fpull2_if_len : forall f, f_len (fpull2_if x1 f) = f_len f.
  Proof.
    intros f. unfold fpull2_if. destruct (f_bits f <? 15); [| reflexivity].
    pose proof (fpull_fields x1 f) as (_ & L1 & _). pose proof (fpull_fields x1 (fpull x1 f)) as (_ & L2 & _). rewrite L2. exact L1.
  Qed.

  
  Lemma refill2_len : forall (c1 c2 : bool) fd,
    f_len (if c1 then if c2 then fpull x1 (fpull x1 fd) else fpull x1 fd else fd) = f_len fd.
  Proof.
    intros c1 c2 fd. destruct c1; [| reflexivity].
    pose proof (fpull_fields x1 fd) as (_ & L1 & _). pose proof (fpull_fields x1 (fpull x1 fd)) as (_ & L2 & _).
    destruct c2; [rewrite L2|]; exact L1.
  Qed.

  
  Lemma dist_base_c : forall F, 0 <= f_len F < 2 ^ 32 -> 0 <= f_dist F < 2 ^ 32 ->
    (if wrap32 (f_out F - x_beg x1) <? f_dist F
     then if (x_whave x1 <? wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))) && negb (x_sane x1 =? 0)
          then FBreak (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1)))) BAD (Some MSG_ff_invalid_distance_too_far_back)
          else FCont (dist_tailcopy x2 (win_place x2 (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))))))
     else FCont (out_copy x2 F))
    = (if wrap32 (f_out F - x_beg x1) <? f_dist F
       then if (x_whave x1 <? wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))) && negb (x_sane x1 =? 0)
            then FBreak (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1)))) BAD (Some MSG_ff_invalid_distance_too_far_back)
            else FCont (dist_tailcopy x1 (win_place x1 (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))))))
       else FCont (out_copy x1 F)).
  Proof.
    intros F Hlen Hdist.
    pose proof (wrap32_range' (f_out F - x_beg x1)) as Rz. set (z := wrap32 (f_out F - x_beg x1)) in *. clearbody z.
    destruct (Z.ltb_spec z (f_dist F)) as [C|C]; [| rewrite out_copy_c; reflexivity].
    rewrite (wrap32_id (f_dist F - z)) by lia.
    rewrite Xsane. change (negb (1 =? 0)) with true. rewrite andb_true_r.
    destruct (Z.ltb_spec (x_whave x1) (f_dist F - z)) as [D|D]; [reflexivity|]. f_equal.
    set (G := fset_op F (f_dist F - z)).
    destruct (win_place_c G ltac:(subst G; facc; lia) ltac:(subst G; facc; exact Hlen)) as [E [L S]].
    rewrite E. apply dist_tailcopy_c; [| exact S]. subst G. facc. cbn [f_len fset_op] in L. lia.
  Qed.

  Lemma dodist_c : forall k here i f,
    okD i -> here = code_at s1 (is_distcode s1) i -> 0 <= f_len f < 2 ^ 32 ->
    dodist k x2 s2 here f = dodist k x1 s1 here f.
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefInflateEqS ()) [] "p%1p%2p%3p'2g0000S10g000OQ10g0010S11Q11g001NS12p,3okDf1O1g002gS13Q11f3g003AS14p,2s1g004]S15p,2s1O1f2O3O3S16g006=S17g006XS18g0074S19g007RS1:f2O1O2g008kS1;Q1:f2O1g009Gg009dS1<g00:BS1=g00:gS1>O1O1Q1<Q1=Q1=Q1=Q1=Q1=Q1>O1O1O1O1S1?O1S1@O1O2S1AO2O2S1BQ13g00;LS1Cg00<gS1Df6p,2x2p,2s2f5f3O5Q1Df6p,2x1p,2s1f5f3O5O3pB1000pB1000pB1000i201fpB1120i211ipB1121i224herepB1122S1Ei231kpB0123Q11Q11Q12p,3okDf1O1Q16Q1Bg00>AS1FQ1CQ1Dg00>[p,2x1p,2s1f5f3O5O2i244HlenpB0124i252EhpB0125i262HipB0126pB0120pB0121pB0122Q10Q1EQ11Q11Q12p,3okDf1O1Q16Q1Bg00?:S1GQ1Cg00?XS1Hf5O1Q11g00A6S1If4f0O2S1JQ12g00BOS1Kf7O1Q11g00CkS1LQ1Cg00DKS1Mg00DiS1Ng00EFS1Of0Q1<Q1?O1S1PO2Q19O2O1S1Qg00EdS1Rf1g00GAS1Sf8O1O2S1TQ12Q1Of1Q1<g00H^S1UQ1UQ1UQ1>O1O1O1O1S1VO2S1WQ11Q1LQ12g00ICS1Xg00I`S1Yf1O1f0O2S1Zg00K:S1[p,2x2f1O2Q12Q1LQ12Q1XQ1Yf0O1f1O2S1\Q1[p,2x2f0O2S1]f0n0100000020000pB2120f1n0100000020000Q12Q1Rf0g00LSS1^g00MhS1_g00NES1`f0O1Q1OQ1^g00O_S1af0O1O1g00Q9S1bf1O1O2O2O1O2S1cQ12Q1If0f2O2S1dQ12Q1^g00RRS1eg00RoS1ff0O1g00THS1gp,2x2O1O2O1Q11Q1LQ1CQ1Xf0Q1`f1O1O2S1hQ1^Q1eQ1`f1O1f0O2O1S1iQ11Q1LQ1Cg00UaS1jQ1Xg00V?S1kp,2x2O1f0O2Q1MQ1Ng00WZS1lp,2x2O1Q19O2O1S1mO2g00Y4S1ng00ZOS1of2f0O2S1pg00[jS1qg00]BS1rQ11g00]dO2S1sO3S1tg00_\S1ug00a7S1vp,2x2g00b]S1wp,2x2Q1pO2O2O1n0100000020000i272oppB2127Q1ug00d?S1xp,2x2f1O2O1n0100000020000pB2127pB2120pB2120pB2120pB2127S1ypB2120Q1LQ1CQ1NQ1Of0Q1<Q1=Q1@O1O1S1zO2Q19O2S1{Q1Df:p,2x2p,2s2Q14p,2s2Q15p,2s2O1Q1_Q1Sf8O1Q1OQ1af1O1Q1bf0O1O2S1|O2S1}O3f1O5Q1nf1Q1qQ1rQ11g00e`O2S1~O3S20n0100000020000n0100000020100pB2127pB2120pB2127S21Q1CQ13Q1Cf0Q1Dg00gPS22f8O1p,2x1p,2s1f6f4O5O3pB0120Q1GQ1CQ1Hf5O1Q11Q1JQ12Q1Kf7O1Q11Q1LQ1CQ1QQ1TQ12Q1WQ11Q1LQ12Q1ZQ1[p,2x1f1O2Q12Q1LQ12Q1\Q1[p,2x1f0O2f0n0100000020000pB2120f1n0100000020000Q12Q1cQ12Q1dQ12Q1^Q1eQ1ff0O1Q1gp,2x1O1O2O1Q11Q1LQ1CQ1hQ1iQ11Q1LQ1CQ1jQ1XQ1kp,2x1O1f0O2Q1MQ1NQ1lp,2x1O1Q19O2O1S23O2Q1tQ1uQ1vp,2x1Q1wp,2x1Q1pO2O2O1n0100000020000pB2127Q1uQ1xp,2x1f1O2O1n0100000020000pB2127pB2120pB2120pB2120pB2127pB2120Q1LQ1CQ1{Q1Df:p,2x1p,2s1Q14p,2s1Q15p,2s1O1Q1}O3f1O5Q20n0100000020000n0100000020100pB2127pB2120pB2127S24Q1CQ13Q1CQ1Hf6O1Q11Q1If5f0O2Q12Q1Kf8O1Q11Q1LQ1CQ1QQ1Rf1Q1Sf9O1O2Q12Q1ypB2120Q1LQ1CQ1{Q1Df;p,2x2p,2s2Q14p,2s2Q15p,2s2O1Q1_Q1Sf9O1Q1|O2O3f1O5Q20n0100000020000n0100000020100pB2127pB2120pB2127f0O3pB0120Q1Gg00goS25Q15p,2s1O1Q25Q13Q1CQ1LQ1CQ1MQ1NQ1OQ1Kf6O1Q1PO2Q19O2O1S26Q1LQ1CQ1XQ1^Q1eQ1fQ1IQ1RQ1LQ12Q1XQ1YQ1RQ1If4Q1Hf6O1O2S27Q1Sf6O1O2S28O1Q1OQ1Kf6O1Q1VO2S29O2S2:Q1LQ12Q1XQ1YQ1[p,2x2Q28O2S2;O1Q29O2Q1[p,2x2Q2;O2Q2;n0100000020000Q28n0100000020100S2<Q1^Q1_Q1`Q2<O1Q1OQ1^Q1aQ2<O1O1Q1bQ29O1S2=O2O2O1O2Q29O2S2>O1S2?Q1gp,2x2O1O2O1S2@Q1`Q2>O1S2AO2Q1LQ1CQ1jQ1XQ1kp,2x2O1Q1^Q1eQ2AQ2@O2O1S2BO2Q1mO2Q1nQ1oQ2>Q2BO2S2CQ1qQ1sO3Q1uQ1vp,2x2Q1wp,2x2Q2CO2O2O1n0100000020101Q1uQ1xp,2x2Q2>O2O1S2Dn0100000020101Q1LQ1CQ1NQ1OQ1Kf6O1Q1zO2Q19O2S2EQ1Df8p,2x2p,2s2Q14p,2s2f0Q1_Q1Sf6O1Q1OQ1aQ27O1Q1bQ1Kf6O1O1O2O2S2FO3Q27O5Q1nQ27Q1qQ1~O3S2Gn0100000020000n0100000020101Q1LQ1CQ26Q1LQ1CQ1XQ1^Q1eQ1fQ1IQ1RQ1LQ12Q2:Q1LQ12Q1XQ1YQ1[p,2x1Q28O2S2HO1Q29O2S2IQ1[p,2x1Q2HO2Q2Hn0100000020000Q28n0100000020100S2JQ1^Q1_Q1`Q2JO1Q1OQ1^Q1aQ2JO1O1Q2=O2O2O1O2Q29O2S2KO1Q1gp,2x1O1O2O1S2LQ1`Q2KO1S2MO2Q1LQ1CQ1jQ1XQ1kp,2x1O1Q1^Q1eQ2MQ2LO2O1S2NO2Q23O2Q1nQ1oQ2KQ2NO2S2OQ1qQ1sO3Q1uQ1vp,2x1Q1wp,2x1Q2OO2O2O1n0100000020101Q1uQ1xp,2x1Q2KO2O1n0100000020101Q1LQ1CQ2EQ1Df8p,2x1p,2s1Q14p,2s1Q15p,2s1O1Q2FO3Q27O5Q2Gn0100000020000n0100000020101S2PO3i281cpB0128Q1GQ11Q1gp,2x1O1Q11Q13Q1CQ1LQ1CQ26Q1LQ1CQ1XQ1^Q1eQ2?f0O2O1S2QQ2AO2Q1LQ1CQ1jQ1XQ1kp,2x2O1Q1^Q1eQ2AQ2QO2O1S2RO2Q1mO2Q1nQ1oQ2>Q2RO2S2SQ1qQ1sO3Q1uQ1vp,2x2Q1wp,2x2Q2SO2O2O1n0100000020101Q2Dn0100000020101Q1LQ1CQ2EQ1Df8p,2x2p,2s2Q14p,2s2Q15p,2s1O1Q2FO3Q27O5Q2Gn0100000020000S2Tn0100000020101Q2PO3i291zpB0129Q1GQ11Q1kp,2x1O1Q11Q13Q1CQ1LQ1CQ26Q1LQ1CQ1XQ1^Q1eQ2?Q1gp,2x1O1O2O1S2UQ2AO2S2VQ1LQ1CQ1jQ1Xf0Q1^Q1eQ2AQ2UO2O1S2WO2Q1mO2Q1nQ1oQ2>Q2WO2S2XQ1qQ1sO3S2YQ1uQ1vp,2x2Q1wp,2x2Q2XO2O2O1S2Zn0100000020101Q2Dn0100000020101Q2Tn0100000020101Q2PO3pB0129Q1GQ11Q1lp,2x1O1Q11Q13Q1CQ1LQ1CQ26Q1LQ1CQ2VQ1LQ1CQ1jQ1XQ1kp,2x1O1Q2WO2Q1MQ1Nf0Q19O2O1O2Q2YQ2Zn0100000020101Q2Dn0100000020101Q2Tn0100000020101Q2PO3pB0129Q1GQ12Q1[p,2x1Q1RQ1If3Q1Hf5O1O2Q1Sf5O1O2S2[O2S2\Q12Q13Q1CQ1LQ1CQ26Q1LQ1CQ1XQ1^Q1eQ1fQ1IQ1RQ1LQ12Q2:Q1LQ12Q1XQ1Yf0O1Q29O2Q1]f0n0100000020000Q28n0100000020000S2]Q1^Q1_Q1`Q2]O1Q1OQ1^Q1aQ2]O1O1Q2=O2O2O1O2Q29O2S2^O1Q1gp,2x1O1O2O1S2_Q1`Q2^O1S2`O2Q1LQ1CQ1jQ1XQ1kp,2x1O1Q1^Q1eQ2`Q2_O2O1S2aO2Q23O2Q1nQ1oQ2^Q2aO2S2bQ1qQ1sO3Q1uQ1vp,2x2Q1wp,2x2Q2bO2O2O1n0100000020101Q1uQ1xp,2x2Q2^O2O1n0100000020101Q2Tn0100000020101Q2PO3pB0120Q1GQ12Q1[p,2x1Q2\O2Q12Q13Q1CQ1LQ1CQ26Q1LQ1CQ1XQ1^Q1eQ1fQ1IQ1RQ1LQ12Q2:Q1LQ12Q2If0Q2Hn0100000020000Q28n0100000020000S2cQ1^Q1_Q1`Q2cO1Q1OQ1^Q1aQ2cO1O1Q2=O2O2O1O2Q29O2S2dO1Q1gp,2x1O1O2O1S2eQ1`Q2dO1S2fO2Q1LQ1CQ1jQ1XQ1kp,2x1O1Q1^Q1eQ2fQ2eO2O1S2gO2Q23O2Q1nQ1oQ2dQ2gO2S2hQ1qQ1sO3Q1uQ1vp,2x2Q1wp,2x2Q2hO2O2O1n0100000020101Q1uQ1xp,2x2Q2dO2O1n0100000020101Q2Tn0100000020101Q2PO3pB0120Q1MQ1NQ1OQ1Kf5O1Q1PO2Q19O2O1Q1LQ1FQ1Lf0O2S2iQ13Q1LQ26f0O3Q1LQ13Q1LQ1MQ1NQ1OQ1Kf8O1Q1PO2Q19O2O1f0O3Q13Q1CQ1LQ1Cf1Q1LQ1CQ1XQ1^Q1eQ1fQ1IQ1RQ1LQ12Q1XQ1YQ1RQ1If7Q1Hf9O1O2S2jQ1Sf9O1O2S2kO1Q1OQ1Kf9O1Q1VO2S2lO2Q1LQ12Q1XQ1YQ1[p,2x1Q2kO2S2mO1Q2lO2Q1[p,2x1Q2mO2Q2mn0100000020000Q2kn0100000020100S2nQ1^Q1_Q1`Q2nO1Q1OQ1^Q1aQ2nO1O1Q1bQ2lO1O2O2O1O2Q2lO2S2oO1Q1gp,2x1O1O2O1S2pQ1`Q2oO1S2qO2S2rQ1LQ1CQ1jQ1XQ1kp,2x1O1Q1^Q1eQ2qQ2pO2O1S2sO2Q23O2S2tQ1nQ1oQ2oQ2sO2S2uQ1qQ1sO3S2vQ1uQ1vp,2x2Q1wp,2x2Q2uO2O2O1n0100000020101Q1uQ1xp,2x2Q2oO2O1n0100000020101Q1LQ1CQ1NQ1OQ1Kf9O1Q1zO2Q19O2S2wQ1Df;p,2x2p,2s2Q14p,2s2Q15p,2s1O1Q1_Q1Sf9O1Q1OQ1aQ2jO1Q1bQ1Kf9O1O1O2O2S2xO3Q2jO5Q1nQ2jQ1qQ1~O3S2yn0100000020000n0100000020101Q1LQ1Cf1Q1LQ1CQ2rQ1LQ1CQ2tQ2vQ1uQ1vp,2x1Q1wp,2x1Q2uO2O2O1n0100000020101Q1uQ1xp,2x1Q2oO2O1n0100000020101Q1LQ1CQ2wQ1Df;p,2x1p,2s1Q14p,2s1Q15p,2s1O1Q2xO3Q2jO5Q2yn0100000020000n0100000020101O3i2:3B16pB112:f1Q13Q1LQ1MQ1NQ1OQ1Kf7O1Q1PO2Q19O2O1S2zg00iMS2{O3g00imQ1IQ1RQ1LQ12Q1XQ1YQ1RQ1If6Q1Hf8O1O2Q1Sf8O1O2S2|O1Q1OQ1Kf8O1Q1VO2S2}O2S2~Q1LQ12Q1XQ1YQ1[p,2x1Q2|O2S30O1Q2}O2S31Q1[p,2x1Q30O2S32Q30n0100000020000Q2|n0100000020100S33Q1^Q1_Q1`Q33O1Q1OQ1^Q1aQ33O1O1Q1bQ2}O1O2O2S34O1O2Q2}O2S35Q1GQ11Q1:Q2|O1S36Q11Q17Q18Q19f0O2Q1;f0Q1AO2O2pB0129S37f3Q17Q18Q19Q36O2Q1;Q36Q1AO2O2eQ1:Q1LQ12Q2~Q1LQ12Q31Q32Q30i2;2c2n0112;00020000Q2|i2<2c1n0112<00020100O1g00keQ2~Q31Q2|O3O6Q17Q18Q19Q1:Q35O1S38O2Q1;Q38Q1AO2O2eg00m]Q34O1Q17Q18Q19Q1`Q35O1S39O2Q1;Q39Q1AO2O2eO3pB012:Q13Q1LQ2zg00oNS3:O3Q1NQ1OQ1Kf8O1Q1zO2Q19O2Q1LQ2iQ13Q1LQ2wf0O3Q1LQ13Q1LQ1NQ1OQ1Kf;O1Q1zO2Q19O2f0O3Q13Q1CQ1LQ1Cf1Q1Df>p,2x2p,2s2Q14p,2s2Q15p,2s1O1Q1_Q1Sf<O1Q1OQ1aQ1If:Q1Hf<O1O2S3;O1Q1bQ1Kf<O1O1O2O2S3<O3Q3;O5Q1nQ3;Q1qQ1~O3S3=n0100000020000Q1LQ1Cf1Q1Df>p,2x1p,2s1Q14p,2s1Q15p,2s1O1Q3<O3Q3;O5Q3=n0100000020000O3i2=3B64pB112=f1Q13Q1LQ1NQ1OQ1Kf:O1Q1zO2Q19O2S3>Q2{O3Q1LQ17Q13Q1LQ1Mf0O1Q3:O3Q13Q1Lf1Q2{O3pB1000S3?Q13Q1Lf0Q2{O3Q13Q1LQ1Mf1O1Q3:O3S3@pB1000Q3@Q13Q1Lf2Q2{O3pB1000g00onf0O1f1n2001000000120000000i2>1bpB012>Q1LQ3?pB112>f0Q1NQ1OQ1Kf<O1Q1PO2Q19O2S3Af4O2Q13Q1LQ3AQ2{O3Q11Q11Q17Q13Q1LQ1Nf1f0O2Q2{O3Q13Q11f2f1O3pB1000S3BQ13Q11f1f0O3Q13Q1LQ1Nf2f1O2Q2{O3S3CpB1000Q3CQ13Q11f3f2O3pB1000g010Pf1f0O2f1n2001000000120000000i2?1mpB012?i2@1npB012@S3DQ11Q11Q3BpB112?pB112@S3Ef0Q1OQ1Kf>O1Q1PO2S3FQ19f1O3Q13Q11Q3FQ19O3Q3DQ3Ef0Q1OQ1Kf@O1Q1zO2S3GQ19f5O3Q13Q11Q3GQ19O3Q1GQ11Q14p,2s1Q15p,2s1O1f@O3S3HQ11p,3okDQ1_Q1Sf0O1Q1OQ1aQ1If@Q1Hf0O1O2O1Q1bQ1Kf0O1O1O2O2O1pB0122p,3HD2f@Q1aQ1If?Q1HQ3HO1O2O1f>g0110S3IQ11fAQ11Q13Q11Q1OQ1Kf0O1Q1PO2Q19O3pB0129f2Q3Hf=O6Q3IQ11fAQ11Q13Q11Q1OQ1Kf0O1Q1zO2Q19O3pB0129f0Q3Hf=O6O5fAf=O6p,3okDQ1_Q1SfAO1Q1OQ1aQ1If?Q1HfAO1O2O1Q1bQ1KfAO1O1O2O2O1Q1GQ11Q14p,2s1Q15p,2s1O1Q1_Q1SfBO1Q1OQ1aQ1If@Q1HfBO1O2S3JO1Q1bQ1KfBO1O1O2O2S3KO3S3LQ11Q13Q1CQ1DfEp,2x2p,2s2f0Q1IfAQ1HfCO1O2S3MO5Q1DfEp,2x1p,2s1Q14p,2s1Q15p,2s1O1Q1_Q1SfCO1Q1OQ1aQ3MO1Q1bQ1KfCO1O1O2O2O3Q3MO5O3pB0129fCQ3LQ3KQ3Jf0Q1FQ11Q3LO2g011Lf@Q1HfBO1O2Q17Q13Q11g013ES3NQ3JO1Q3Nf@O1O3Q17Q13Q11Q1fQ3JO1Q1ff@O1O3Q17Q13Q11Q1:Q3JO1Q1:f@O1O3Q17Q13Q11Q1`Q3JO1Q1`f@O1O3Q17Q13Q11g014]S3OQ3JO1Q3Of@O1O3Q17Q13g0165S3Pg017RS3QQ3JO1Q3Qf@O1O3Q13g018lS3Rg01:>S3SQ3JO1Q3Sf@O1O3O2O2O2O2O2O2Q17Q13Q11Q3NQ3MO1Q3NfAO1O3Q17Q13Q11Q1fQ3MO1Q1ffAO1O3Q17Q13Q11Q1:Q3MO1Q1:fAO1O3Q17Q13Q11Q1`Q3MO1Q1`fAO1O3Q17Q13Q11Q3OQ3MO1Q3OfAO1O3Q17Q13Q3PQ3QQ3MO1Q3QfAO1O3Q13Q3RQ3SQ3MO1Q3SfAO1O3O2O2O2O2O2Q17Q18Q19Q1:Q1IfBQ1HfDO1O2O1S3TO2Q1;Q3TQ1AO2O2f0Q13Q11Q3NQ1IfCQ1HfEO1O2O1Q3NfCO1O3Q17Q13Q11Q1fQ1IfDQ1HfFO1O2S3UO1Q1ffDO1O3Q17Q13Q11Q1:Q3UO1Q1:fDO1O3Q17Q13Q11Q1`Q3UO1Q1`fDO1O3Q17Q13Q11Q3OQ3UO1Q3OfDO1O3Q17Q13Q3PQ3QQ3UO1Q3QfDO1O3Q13Q3RQ3SQ3UO1Q3SfDO1O3O2O2O2O2O2Q17Q13Q11Q1fQ1IfEQ1HfGO1O2S3VO1Q1ffEO1O3Q17Q13Q11Q1:Q3VO1Q1:fEO1O3Q17Q13Q11Q1`Q3VO1Q1`fEO1O3Q17Q13Q11Q3OQ3VO1Q3OfEO1O3Q17Q13Q3PQ3QQ3VO1Q3QfEO1O3Q13Q3RQ3SQ3VO1Q3SfEO1O3O2O2O2O2Q17Q18Q19Q1:Q1IfFQ1HfHO1O2O1S3WO2Q1;Q3WQ1AO2O2f0Q13Q11Q1fQ1IfGQ1HfIO1O2O1Q1ffGO1O3Q17Q13Q11Q1:Q1IfHQ1HfJO1O2S3XO1Q1:fHO1O3Q17Q13Q11Q1`Q3XO1Q1`fHO1O3Q17Q13Q11Q3OQ3XO1Q3OfHO1O3Q17Q13Q3PQ3QQ3XO1Q3QfHO1O3Q13Q3RQ3SQ3XO1Q3SfHO1O3O2O2O2O2Q17Q13Q11Q1:Q1IfIQ1HfKO1O2S3YO1Q1:fIO1O3Q17Q13Q11Q1`Q3YO1Q1`fIO1O3Q17Q13Q11Q3OQ3YO1Q3OfIO1O3Q17Q13Q3PQ3QQ3YO1Q3QfIO1O3Q13Q3RQ3SQ3YO1Q3SfIO1O3O2O2O2Q17Q18Q19Q1:Q1IfJQ1HfLO1O2O1S3ZO2Q1;Q3ZQ1AO2O2f0Q13Q11Q1:Q1IfKQ1HfMO1O2O1Q1:fKO1O3Q17Q13Q11Q1`Q1IfLQ1HfNO1O2S3[O1Q1`fLO1O3Q17Q13Q11Q3OQ3[O1Q3OfLO1O3Q17Q13Q3PQ3QQ3[O1Q3QfLO1O3Q13Q3RQ3SQ3[O1Q3SfLO1O3O2O2O2Q1GQ11Q1:fMO1Q37fJQ1:Q1IfMQ1HfOO1O2O1f1O6i2A3_H1pB012Ai2B1LpB012Bf1f0O2n2001000000121000000i2C1HpB012Ci2D3_H0pB012Df1f0O2n2011000000121000000pB012Ci2E2_HpB012Ef1f0O2n2011000000121000000pB212CO6Q14p,2s2Q15p,2s1O1Q3KO3p,3HD0Q3Kf0O2O6i2F3Hi'pB212FpB212=pB212CpB212:pB212CpB212:pB212CpB012=Q13Q1LQ3>Q3:O3Q1FQ1CQ1nQ1If9Q1Hf;O1O2Q1qQ1~O3O2pB012=n0112>01020100f0O1pB212=pB212>pB012:n0112>01020101f0O1pB212:pB212>Q1[p,2x2Q2\O2g01;VS3\Q2\O1O6Q1[p,2x2Q2[O2Q3\Q2[O1O6Q1lp,2x2O1p,6EXsaneO6Q1kp,2x2O1p,4EXwhO6Q1gp,2x2O1p,5EXbegO6Q15p,2s2O1p,2EDO6Q13Q1CQ21Q24O3eQ1DQ22f7O1p,2x1p,2s1f5f3O5g01=JS3]f7p,2x1p,2s1f5f3O5O6Q1DQ22f7O1p,2x2p,2s2f5f3O5Q3]f7p,2x2p,2s2f5f3O5O6pB0124pB0125pB0126pB0120pB0121pB0122i2G2IHpB012GpB0123f0O4pB0123o").
Qed.

  
  Lemma len_base_c : forall F, 0 <= f_len F < 2 ^ 32 ->
    dodist 4 x2 s2 (code_at s2 (is_distcode s1) (Z.land (f_hold F) (x_dmask x1))) F
    = dodist 4 x1 s1 (code_at s1 (is_distcode s1) (Z.land (f_hold F) (x_dmask x1))) F.
  Proof.
    intros F Hlen. rewrite (HD0 _ (HD1 (f_hold F))). apply (dodist_c 4 _ (Z.land (f_hold F) (x_dmask x1))); [apply HD1 | reflexivity | exact Hlen].
  Qed.

  Lemma dolen_c : forall k here i f,
    okL i -> here = code_at s1 (is_lencode s1) i ->
    dolen k x2 s2 here f = dolen k x1 s1 here f.
  Proof.
    induction k as [|k IH]; intros here i f Hi Eh; [reflexivity|].
    rewrite !dolen_S. cbv zeta. rewrite EL, ED, EXdm, !len_extra_c, !fpull2_if_c.
    destruct (code_op here =? 0) eqn:B0; [reflexivity|].
    destruct (negb (Z.land (code_op here) 16 =? 0)) eqn:B16.
    - apply len_base_c. rewrite fpull2_if_len. apply len_extra_len. facc. apply (conj (proj1 (code_val_range here))). pose proof (code_val_range here). lia.
    - destruct (Z.land (code_op here) 64 =? 0) eqn:B64; [| reflexivity].
      apply Z.eqb_neq in B0. apply Bool.negb_false_iff in B16. apply Z.eqb_eq in B16. apply Z.eqb_eq in B64.
      assert (Hi' : okL (code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here)))).
      { rewrite Eh. apply (HL2 i); [exact Hi | rewrite <- Eh; exact B0 | rewrite <- Eh; exact B16 | rewrite <- Eh; exact B64]. }
      rewrite (HL0 _ Hi'). exact (IH _ _ _ Hi' eq_refl).
  Qed.

  Theorem fast_trip_c : forall f, fast_trip x2 s2 f = fast_trip x1 s1 f.
  Proof.
    intros f. unfold fast_trip. rewrite fpull2_if_c, EL, EXlm.
    rewrite (HL0 _ (HL1 _)). exact (dolen_c 4 _ _ _ (HL1 _) eq_refl).
  Qed.
End FastCong.





Definition ffxo (s : inflate_state) (c : icall) (r : iregs) : ffx :=
  mkFX (ic_input c) (ic_next_in c + wrap32 (ic_avail_in c - 5))
       (ic_next_out c - wrap32 (ir_out r - ic_avail_out c))
       (ic_next_out c + wrap32 (ic_avail_out c - 257))
       (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
       (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s).
Definition ff0o (s : inflate_state) (c : icall) : ffs :=
  mkF (ic_next_in c) (ic_next_out c) (is_hold s) (is_bits s) 0 0 0 (FOut 0) (ic_outbuf c).
Definition ff_stepo (x : ffx) (s : inflate_state) (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
  match fast_trip x s f with
  | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
  | FBreak f' mode msg => inr (f', Some (mode, msg))
  end.
Definition ff_loopo (s : inflate_state) (c : icall) (r : iregs) : ffs * option (Z * option Z) :=
  iterZ (8 * ic_avail_in c + ic_avail_out c + 80) (ff_stepo (ffxo s c r) s) (fun f => (f, None)) (ff0o s c).
Definition ff_fino (f : ffs) : ffs :=
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  fset_hold f (Z.land (f_hold f) (zmask (f_bits f))).
Definition ff_posto (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (f : ffs) (mm : option (Z * option Z)) : iw :=
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.

Lemma inflate_fast_eqo : forall s c r,
  inflate_fast (mkW s c r) = let '(f, mm) := ff_loopo s c r in ff_posto s c r (ffxo s c r) (ff_fino f) mm.
Proof. intros. reflexivity. Qed.





Lemma land64_96 : Z.land 96 64 <> 0. Proof. discriminate. Qed.
Lemma land64_203 : Z.land 203 64 <> 0. Proof. discriminate. Qed.
Lemma land64_77 : Z.land 77 64 <> 0. Proof. discriminate. Qed.

Lemma okT_lens : forall s1 s2,
  tbl_eq (is_codes s1) (is_codes s2) LENS (is_lencode s1) (is_lenbits s1) ->
  exists okL : Z -> Prop,
    (forall i, okL i -> code_at s2 (is_lencode s1) i = code_at s1 (is_lencode s1) i)
    /\ (forall h, okL (Z.land h (zmask (is_lenbits s1))))
    /\ (forall i h, okL i -> let e := code_at s1 (is_lencode s1) i in
          code_op e <> 0 -> Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
          okL (code_val e + Z.land h (zmask (code_op e)))).
Proof.
  intros s1 s2. destruct (is_lencode s1) as [o| |]; cbn [tbl_eq code_at]; intros T.
  - destruct T as [used [HT HA]]. exists (fun i => 0 <= i < used).
    pose proof (T_root _ _ _ _ HT) as HR. pose proof (T_used _ _ _ _ HT) as HU.
    split; [intros i Hi; apply HA; lia|]. split.
    + intros h. pose proof (land_zmask_range h (is_lenbits s1) ltac:(lia)). lia.
    + intros i h Hi. cbv zeta. intros B0 B16 B64.
      destruct (T_shape _ _ _ _ HT i Hi) as [[(sy & len & Hsy & Hlen & Hop & Hval & _)|[(Hx & Hb & Hop & Hv1 & Hv2)|(Hop & _)]]|[Hop _]].
      * exfalso. pose proof (lens_sym_cases sy Hsy) as SC. destruct (sym_entry LENS sy) as [op v]. cbn [fst snd] in Hop, Hval.
        rewrite Hop in B0, B16, B64. clear Hop Hval.
        destruct SC as [[O1 _]|[[O1 _]|[(O1 & _)|[O1|O1]]]].
        -- exact (B0 O1).
        -- rewrite O1 in B64. exact (land64_96 B64).
        -- destruct (len_op_facts _ O1) as (_ & _ & _ & F4 & _). exact (F4 B16).
        -- rewrite O1 in B64. exact (land64_203 B64).
        -- rewrite O1 in B64. exact (land64_77 B64).
      * pose proof (land_zmask_range h (code_op (arr_get (is_codes s1) (o + i))) ltac:(lia)). lia.
      * exfalso. rewrite Hop in B64. discriminate B64.
      * exfalso. rewrite Hop in B64. discriminate B64.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
Qed.

Lemma okT_dists : forall s1 s2,
  tbl_eq (is_codes s1) (is_codes s2) DISTS (is_distcode s1) (is_distbits s1) ->
  exists okD : Z -> Prop,
    (forall i, okD i -> code_at s2 (is_distcode s1) i = code_at s1 (is_distcode s1) i)
    /\ (forall h, okD (Z.land h (zmask (is_distbits s1))))
    /\ (forall i h, okD i -> let e := code_at s1 (is_distcode s1) i in
          Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
          okD (code_val e + Z.land h (zmask (code_op e)))).
Proof.
  intros s1 s2. destruct (is_distcode s1) as [o| |]; cbn [tbl_eq code_at]; intros T.
  - destruct T as [used [HT HA]]. exists (fun i => 0 <= i < used).
    pose proof (T_root _ _ _ _ HT) as HR. pose proof (T_used _ _ _ _ HT) as HU.
    split; [intros i Hi; apply HA; lia|]. split.
    + intros h. pose proof (land_zmask_range h (is_distbits s1) ltac:(lia)). lia.
    + intros i h Hi. cbv zeta. intros B16 B64.
      destruct (T_shape _ _ _ _ HT i Hi) as [[(sy & len & Hsy & Hlen & Hop & Hval & _)|[(Hx & Hb & Hop & Hv1 & Hv2)|(Hop & _)]]|[Hop _]].
      * exfalso. pose proof (dists_sym_cases sy Hsy) as SC. destruct (sym_entry DISTS sy) as [op v]. cbn [fst snd] in Hop, Hval.
        rewrite Hop in B16, B64. clear Hop Hval.
        destruct SC as [(O1 & _)|[O1 _]]; [destruct (dist_op_facts _ O1) as (_ & _ & _ & F4); exact (F4 B16) | rewrite O1 in B64; discriminate B64].
      * pose proof (land_zmask_range h (code_op (arr_get (is_codes s1) (o + i))) ltac:(lia)). lia.
      * exfalso. rewrite Hop in B64. discriminate B64.
      * exfalso. rewrite Hop in B64. discriminate B64.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
Qed.





Section Inst.
  Variable s1 : inflate_state.
Variable s2 : inflate_state.
Variable c : icall.
Variable r : iregs.
  Hypothesis HC : CORE s1.
  Hypothesis E : is_mode s1 = LEN.
  Hypothesis HQ : IEQ s1 s2.

  Lemma fast_trip_inst : forall f, fast_trip (ffxo s2 c r) s2 f = fast_trip (ffxo s1 c r) s1 f.
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefInflateEqS ()) [] "p%1p%2p%3p%4p%5p'2p'3g001Np,2HQg01>kp,2s1p,2s2O2g0110S10g0010S11g01@DS12p,2s1O1Q11g006=S13Q13g002gS14Q11Q12p,2s2O1f0O3Q13Q14Q11g01A`S15p,2s2O1Q15p,2s1O1O3S16Q13Q14Q11g01C<S17p,2s2O1Q17p,2s1O1O3S18Q13Q14Q11g01DXS19p,2s2O1Q19p,2s1O1O3S1:Q13Q14Q11g01F8S1;p,2s2O1Q1;p,2s1O1O3S1<Q13Q14Q11g01GUS1=p,2s2O1Q1=p,2s1O1O3S1>Q13Q14Q11g01I1S1?p,2s2O1Q1?p,2s1O1O3S1@Q13Q14Q11g01JNS1Ap,2s2O1Q1Ap,2s1O1O3S1BQ13Q14Q11g01KjS1Cp,2s2O1Q1Cp,2s1O1O3S1DQ13Q14Q11g01MGS1Ep,2s2O1Q1Ep,2s1O1O3S1FQ13Q14Q11g01NdS1Gp,2s2O1Q1Gp,2s1O1O3S1HQ13Q14Q11g01PAS1Ip,2s2O1Q1Ip,2s1O1O3S1JQ13Q14g01Q^S1Kg01R@S1LO1g01SQS1Mp,2s2O1Q1Mp,2s1O1O3S1NQ13Q14Q11g01U3S1Op,2s2O1Q1Op,2s1O1O3S1PQ13Q14Q11g01VOS1Qp,2s2O1Q1Qp,2s1O1O3S1RQ13Q14g00goS1Sg01WkS1Tp,2s2O1Q1Tp,2s1O1O3S1UQ13Q14Q1Sg004]S1Vp,2s2O1Q1Vp,2s1O1O3S1WQ13Q14Q11g01YJS1Xp,2s2O1Q1Xp,2s1O1O3S1YQ13Q14Q11g01ZfS1Zp,2s2O1Q1Zp,2s1O1O3S1[Q13Q14Q11g01\BS1\p,2s2O1Q1\p,2s1O1O3S1]Q13Q14Q1Lg01]^S1^p,2s2O1Q1^p,2s1O1O3S1_Q13Q14Q11g01_>S1`Q11g01`TS1ap,2s2O1O2Q1`Q11Q1ap,2s1O1O2S1bO3S1cQ13Q14Q11Q1`Q11g01b2S1dp,2s2O1O2Q1`Q11Q1dp,2s1O1O2S1eO3S1fQ13Q14Q11Q1`Q11g01cNS1gp,2s2O1O2Q1`Q11Q1gp,2s1O1O2S1hO3S1iQ14Q11Q1`Q11g01djS1jp,2s2O1O2Q1`Q11Q1jp,2s1O1O2S1kO3S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23O2S24O2Q13Q14Q11Q1;p,2s1O1g0074S25O3S26Q14Q11g01fGS27p,2s2O1Q27p,2s1O1O3S28pB1000S29Q13Q14g00CkS2:g01gdS2;f0O1g00iMS2<O3Q14Q11g01iES2=p,2s2O1Q2=p,2s1O1O3S2>pB1000Q13Q14Q2:g01jcS2?f0O1Q2<O3Q14Q11g01lDS2@p,2s2O1Q2@p,2s1O1O3S2ApB1000Q13Q14Q2:g01mbS2Bf0O1Q2<O3Q14Q11g01oBS2Cp,2s2O1Q2Cp,2s1O1O3S2DpB1000Q13Q14Q2:g020_S2Ef0O1Q2<O3Q14Q11g022AS2Fp,2s2O1Q2Fp,2s1O1O3S2GpB1000Q13Q14Q2:g023`S2Hf0O1Q2<O3S2IQ14Q11g025@S2Jp,2s2O1Q2Jp,2s1O1O3S2KpB1000Q13Q14Q11f0g026`S2LO3S2MQ14Q11g028<S2Np,2s2O1Q2Np,2s1O1O3S2OpB1000Q13Q14Q2:g029YS2Pf0O1Q2<O3Q13Q14Q11g02;8S2Qp,2s2O1Q2Qp,2s1O1O3Q13Q14Q11g02<TS2Rp,2s2O1Q2Rp,2s1O1O3Q14Q11g02>1S2Sp,2s2O1Q2Sp,2s1O1O3O2O2S2TpB1000Q13Q11Q13g006XS2UQ25f0O2S2Vg008kS2Wf0Q1Gp,2s1O1O2O2S2XQ14Q11g02?MS2YQ11Q1ap,2s2O1f1O3Q2YQ11Q1ap,2s1O1f1O3O3pB1000i201ipB1120S2ZQ13Q2MQ11Q13Q2VQ2Wf0Q2Sp,2s1O1O2O2S2[Q14Q11Q2YQ11Q1dp,2s2O1Q2YQ11g02@cf1O3S2\O3Q2YQ11Q1dp,2s1O1Q2\O3O3pB1000i211kpB1121S2]pB1000Q13Q14Q11f0g02B?S2^O3S2_Q11g02C\Q13Q2VQ2Wf0g009dS2`g00H^S2aQ2ag00:BS2bQ2bg00:gS2cO1O1S2dO1S2eO1O1O2O2Q2[O2Q14Q11Q2YQ11Q1dp,2s2O1f1O3Q2YQ11Q1dp,2s1O1f1O3O3pB1000pB1120S2fpB1000Q13Q2_g02D6S2gQ1jp,2s1O1Q1jp,2s2O1g02ERQ1Tp,2s1O1Q2Fp,2s1O1O5S2hpB1000Q2IQ13Q2gQ1jp,2s1O1Q1jp,2s2O1g02G1Q1Tp,2s1O1Q2Fp,2s1O1O5S2iQ2gQ1jp,2s1O1Q1jp,2s2O1g02HPQ1Vp,2s1O1Q2Jp,2s1O1O5S2jO2S2kpB1000O2O2O2O2O2O2O2O2O2O2O2O2O2i221zpB0122p,2HQg02IoS2lp,1EO6Q13Q13Q14Q11Q12p,2s2O1Q2lO3S2mQ24O2S2nQ13Q29Q13Q14Q2:Q2;Q2lO1Q2<O3Q2>pB1000S2oQ13Q14Q2:Q2?Q2lO1Q2<O3Q2ApB1000S2pQ13Q14Q2:Q2BQ2lO1Q2<O3Q2DpB1000S2qQ13Q14Q2:Q2EQ2lO1Q2<O3Q2GpB1000S2rQ13Q14Q2:Q2HQ2lO1Q2<O3S2sQ2KpB1000S2tQ13Q14Q11Q2lQ2LO3S2uQ2OpB1000S2vQ13Q14Q2:Q2PQ2lO1Q2<O3Q2TpB1000S2wQ13Q2ZQ13Q2uQ2]pB1000S2xQ13Q14Q11Q2lQ2^O3S2yQ2fpB1000S2zQ13Q2yQ2hpB1000S2{Q2sQ2kpB1000S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:f0Q3:Q13Q2nQ39Q14g00;LS3;g02KGS3<g02LdS3=p,2s2p,1cp,1rO3S3>p,2s2f4O3Q3<Q3=p,2s1p,1cp,1rO3S3?p,2s1f4O3O3f0Q2nQ13Q2mQ24Q39Q14Q3;Q3<Q3>p,2s2f8O3Q3<Q3?p,2s1f8O3O3pB1000f0Q2mQ24Q13Q16Q23Q39Q14Q3;Q3<Q3>p,2s2f<O3Q3<Q3?p,2s1f<O3O3pB1000f0Q16Q23Q13Q18Q22Q39Q14Q3;Q3<Q3>p,2s2f@O3Q3<Q3?p,2s1f@O3O3pB1000f0Q18Q22Q13Q1:Q21Q39Q14Q3;Q3<Q3>p,2s2fDO3Q3<Q3?p,2s1fDO3O3pB1000f0Q1:Q21Q13Q1<Q20Q39Q14Q3;Q3<Q3>p,2s2fHO3Q3<Q3?p,2s1fHO3O3pB1000f0Q1<Q20Q13Q1>Q1~Q39Q14Q3;Q3<Q3>p,2s2fLO3Q3<Q3?p,2s1fLO3O3pB1000f0Q1>Q1~Q13Q1@Q1}Q39Q14Q3;Q3<Q3>p,2s2fPO3Q3<Q3?p,2s1fPO3O3pB1000f0Q1@Q1}Q13Q1BQ1|Q39Q14Q3;Q3<Q3>p,2s2fTO3Q3<Q3?p,2s1fTO3O3pB1000f0Q1BQ1|Q13Q1DQ1{Q39Q14Q3;Q3<Q3>p,2s2fXO3Q3<Q3?p,2s1fXO3O3pB1000f0Q1DQ1{Q13Q1FQ1zQ39Q14Q3;Q3<Q3>p,2s2f\O3Q3<Q3?p,2s1f\O3O3pB1000f0Q1FQ1zQ13Q1HQ1yQ39Q14Q3;Q3<Q3>p,2s2f`O3Q3<Q3?p,2s1f`O3O3pB1000f0Q1HQ1yQ13Q1JQ1xQ39Q14Q3;Q3<Q3>p,2s2fdO3Q3<Q3?p,2s1fdO3O3pB1000f0Q1JQ1xQ13Q1NQ1wQ39Q14Q3;Q3<Q3>p,2s2fhO3Q3<Q3?p,2s1fhO3O3pB1000f0Q1NQ1wQ13Q1PQ1vQ39Q14Q3;Q3<Q3>p,2s2flO3Q3<Q3?p,2s1flO3O3pB1000f0Q1PQ1vQ13Q1RQ1uQ39Q14Q3;Q3<Q3>p,2s2fpO3Q3<Q3?p,2s1fpO3O3pB1000f0Q1RQ1uQ13Q1UQ1tQ39Q14Q3;Q3<Q3>p,2s2ftO3Q3<Q3?p,2s1ftO3O3pB1000f0Q1UQ1tQ13Q1WQ1sQ39Q14Q3;Q3<Q3>p,2s2fxO3Q3<Q3?p,2s1fxO3O3pB1000f0Q1WQ1sQ13Q1YQ1rQ39Q14Q3;Q3<Q3>p,2s2f|O3Q3<Q3?p,2s1f|O3O3pB1000f0Q1YQ1rQ13Q1[Q1qQ39Q14Q3;Q3<Q3>p,2s2p+01AO3Q3<Q3?p,2s1p+01AO3O3pB1000f0Q1[Q1qQ13Q1]Q1pQ39Q14Q3;Q3<Q3>p,2s2p+01EO3Q3<Q3?p,2s1p+01EO3O3pB1000f0Q1]Q1pQ13Q1_Q1oQ39Q14Q3;Q3<Q3>p,2s2p+01IO3Q3<Q3?p,2s1p+01IO3O3pB1000f0Q1_Q1oQ13Q1cQ1nQ39Q14Q3;Q3<Q3>p,2s2p+01MO3Q3<Q3?p,2s1p+01MO3O3pB1000f0Q1cQ1nQ13Q1fQ1mQ39Q14Q3;Q3<Q3>p,2s2p+01QO3Q3<Q3?p,2s1p+01QO3O3pB1000f0Q1fQ1mQ13Q1iQ1lQ39Q14Q3;Q3<Q3>p,2s2p+01UO3Q3<Q3?p,2s1p+01UO3O3pB1000f0Q1iQ1lQ39Q13Q29Q38Q14Q3;Q3<Q3>p,2s2p+01YO3Q3<Q3?p,2s1p+01YO3O3f0Q29Q38Q13Q2oQ37Q14Q3;Q3<Q3>p,2s2p+01]O3Q3<Q3?p,2s1p+01]O3O3f0Q2oQ37Q13Q2pQ36Q14Q3;Q3<Q3>p,2s2p+01aO3Q3<Q3?p,2s1p+01aO3O3f0Q2pQ36Q13Q2qQ35Q14Q3;Q3<Q3>p,2s2p+01eO3Q3<Q3?p,2s1p+01eO3O3f0Q2qQ35Q13Q2rQ34Q14Q3;Q3<Q3>p,2s2p+01iO3Q3<Q3?p,2s1p+01iO3O3f0Q2rQ34Q13Q2tQ33Q14Q3;Q3<Q3>p,2s2p+01mO3Q3<Q3?p,2s1p+01mO3O3f0Q2tQ33Q13Q2vQ32Q14Q3;Q3<Q3>p,2s2p+021O3Q3<Q3?p,2s1p+021O3O3f0Q2vQ32Q13Q2wQ31Q14Q3;Q3<Q3>p,2s2p+025O3Q3<Q3?p,2s1p+025O3O3f0Q2wQ31Q13Q2ZQ30Q14Q3;Q3<Q3>p,2s2p+029O3Q3<Q3?p,2s1p+029O3O3f0Q2ZQ30Q13Q2xQ2~Q14Q3;Q3<Q3>p,2s2p+02=O3Q3<Q3?p,2s1p+02=O3O3f0Q2xQ2~Q13Q2zQ2}Q14Q3;Q3<Q3>p,2s2p+02AO3Q3<Q3?p,2s1p+02AO3O3f0Q2zQ2}Q13Q2{Q2|Q14Q3;Q3<Q3>p,2s2p+02EO3Q3<Q3?p,2s1p+02EO3O3f0Q2{Q2|fMg00>AS3@Q2:Q2<O2S3AO1Q2GfJQ3AO1Q2KQ14Q11Q2`Q2bQ2bQ2bQ2aQ2bQ2bQ2aQ2bQ2aQ2aQ2aQ2aQ2aQ2cO1O1O1O1O1O1O1O1O1S3BO1O1O1O1O1S3CQ2`Q2aQ2bQ2aQ2bQ3BO1O1S3DO1O1O1S3EO3S3FQ10Q11Q3CQ11Q11p-0f0g02NLS3Gg02NiS3Hp-0f0Q3Gg02ONS3IQ3Gi231pn011230003100001000000S3JQ3Gn011220003001012310123i241epB0124g02OjS3KQ3Ef0O6Q3Gg02PFQ3Gf0O2S3Li252H0pB2125i261HpB0126g02PeS3MQ3FO1S3NeS3OQ3NQ3OQ3NQ14Q11Q3CQ2`Q2bQ2aQ3DO1O1O1S3PO3S3QQ10Q11Q3CQ11Q11p-0f0Q3GQ3Hp-0f0Q3GQ3JQ3Gn011230003101231012300Q3Gn011220003001012310123pB0124Q3KQ3Pf0O6Q3GQ3LpB2125pB0126Q3MQ3QO1S3ReS3SQ3RQ3SQ3Rf6Q3AO1Q2kQ13Q2iQ2jQ14Q3;Q3<Q3>p,2s2p+02PO3Q3<Q3?p,2s1p+02PO3O3f0Q2iQ2jp,2HCg02Q>p,2s1O1Q13Q14Q1KQ1LO1Q1Mp,2s1O1g02RZS3TQ1LO1O3S3UQ14Q11Q1Ep,2s1O1Q25O3S3VpB1000S3WQ13Q3MQ3UO1Q13Q14Q11Q1bg02S<Q2`Q2cO1Q1Cp,2s1O1O2S3XO3Q3MQ14Q11Q1Cp,2s1O1Q25O3S3YO1O2pB1000S3ZQ13Q3MQ3VO1S3[Q14Q11Q1Ep,2s1O1Q3XO3pB1000S3\Q13Q2UQ25Q1Gp,2s1O1O2S3]Q13Q2UQ25Q1Ip,2s1O1O2S3^Q13Q3VQ13Q14Q11Q1Gp,2s1O1Q25O3Q14Q11Q1Ip,2s1O1Q25O3O2pB1000S3_Q13Q3[Q13Q2WQ1Ip,2s1O1Q1Ep,2s1O1O2Q2UQ1Gp,2s1O1Q1Ep,2s1O1O2O2pB1000S3`Q13Q3[Q2WQ1Gp,2s1O1Q1Ep,2s1O1O2Q14Q11Q1Ip,2s1O1Q1Gp,2s1O1O3pB1000pB1000S3aQ13Q3YQ13Q3UQ3MQ14Q11Q17p,2s1O1Q25O3O1O2pB1000S3bQ13Q14Q11Q1eQ2`Q2bQ2bQ2bQ2bQ2bQ2bQ2aQ2bQ2cO1O1S3cO1O1O1O1O1O1O1O3S3dQ13Q14Q11Q1hQ2`Q2bQ2bQ2bQ2bQ2bQ2eO1O1O1O1O1O1O3S3eQ13Q14Q11Q1kQ2`Q2bQ2bQ2aQ2bQ2bQ2aQ2bQ2aQ3cO1O1O1O1O1O1O1O1O1O3S3fQ13Q14Q11Q1Zp,2s1O1Q2`Q2cO1O3S3gQ13Q2UQ25Q2=p,2s1O1O2Q2WQ2=p,2s1O1g009GQ2`Q2bQ2cO1O1S3hQ2`Q2bQ2bQ2bQ2dO1O1S3iO1S3jO1S3kO2S3lO2O2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yQ14Q3;Q3<Q3>p,2s2p+02UO3Q3<Q3?p,2s1p+02UO3O3f0Q3WQ3yQ13Q3ZQ3xQ14Q3;Q3<Q3>p,2s2p+02YO3Q3<Q3?p,2s1p+02YO3O3f0Q3ZQ3xQ13Q3\Q3wQ14Q3;Q3<Q3>p,2s2p+02]O3Q3<Q3?p,2s1p+02]O3O3f0Q3\Q3wQ13Q3]Q3vQ14Q3;Q3<Q3>p,2s2p+02aO3Q3<Q3?p,2s1p+02aO3O3f0Q3]Q3vQ13Q3^Q3uQ14Q3;Q3<Q3>p,2s2p+02eO3Q3<Q3?p,2s1p+02eO3O3f0Q3^Q3uQ13Q3_Q3tQ14Q3;Q3<Q3>p,2s2p+02iO3Q3<Q3?p,2s1p+02iO3O3f0Q3_Q3tQ13Q3`Q3sQ14Q3;Q3<Q3>p,2s2p+02mO3Q3<Q3?p,2s1p+02mO3O3f0Q3`Q3sQ13Q3aQ3rQ14Q3;Q3<Q3>p,2s2p+031O3Q3<Q3?p,2s1p+031O3O3f0Q3aQ3rQ13Q3bQ3qQ14Q3;Q3<Q3>p,2s2p+035O3Q3<Q3?p,2s1p+035O3O3f0Q3bQ3qQ13Q3dQ3pQ14Q3;Q3<Q3>p,2s2p+039O3Q3<Q3?p,2s1p+039O3O3f0Q3dQ3pQ13Q3eQ3oQ14Q3;Q3<Q3>p,2s2p+03=O3Q3<Q3?p,2s1p+03=O3O3f0Q3eQ3oQ13Q3fQ3nQ14Q3;Q3<Q3>p,2s2p+03AO3Q3<Q3?p,2s1p+03AO3O3f0Q3fQ3nQ13Q3gQ3mQ14Q3;Q3<Q3>p,2s2p+03EO3Q3<Q3?p,2s1p+03EO3O3f0Q3gQ3mg02TPp,2s1p,2s2ffO3g02V<S3zQ11p-0pB1000Q11p-0pB1000Q13Q11f1f0O1Q14Q11g003AS3{p,2s2Q1Tp,2s1O1f1O3Q3{p,2s1Q1Tp,2s1O1f1O3O3S3|pB1000pB1120Q13Q11f1g00EFS3}f0g00Q9S3~Q2Fp,2s1O1O1S40O2S41O1i271hpB1127Q11Q11f2f1O1Q3{p,2s1Q1Tp,2s1O1f2O3S42Q11Q3MQ14Q11g00BOS43f0O1Q25O3O1S44Q14Q11Q3}Q43f1O1Q2`Q3iO1S45O2Q25O3S46Q14Q11Q3}Q43f2O1Q2`Q2bQ3jO1O1S47O2Q25O3S48f7g00MhS49g00GAS4:f3O1Q3}f5Q3~Q43f3O1O1O2O2S4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120O2O2S4<i283okLpB0128S4=O2Q3zQ11p-0pB1000Q4=Q14Q3;Q3<Q3>p,2s2p+03JO3Q3<Q3?p,2s1p+03JO3O3f0Q11p-0pB1000Q4<Q13Q11f2f0O1Q3|pB1000pB1120Q13Q11f2Q41O1pB1127Q11Q11f3f1O1Q42Q11Q44Q46Q48f8Q4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120O2Q14Q3;Q3<Q3>p,2s2p+03NO3Q3<Q3?p,2s1p+03NO3O3f0Q11f4f0O1Q3|pB1000pB1120Q13Q11f5Q41O1pB1127Q11Q11f6f1O1Q42Q11Q44Q46Q48f;Q4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120O2Q13Q11f6Q41O1pB1127Q11Q11f7f1O1Q42Q11Q44Q46Q48f<Q4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120Q14Q3;Q3<Q3>p,2s2p+03RO3Q3<Q3?p,2s1p+03RO3O3f0Q11f8Q41O1pB1127Q11Q11f:f1O1Q42Q11Q44Q46Q48f?Q4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120g02VVp,2s1p,2s2frO3Q3zQ11p-0pB1000Q11p-0pB1000Q13Q11f1f0O1Q14Q11Q3{p,2s2Q1Vp,2s1O1f1O3Q3{p,2s1Q1Vp,2s1O1f1O3O3S4>pB1000pB1120Q13Q11f1Q3}f0Q3~Q2Jp,2s1O1O1S4?O2S4@O1pB1127Q11Q11f2f1O1Q3{p,2s1Q1Vp,2s1O1f2O3S4AQ11Q14Q11Q3}Q43f0O1Q45O2Q25O3S4BQ14Q11Q3}Q43f1O1Q47O2Q25O3S4Cf6Q49Q4:f2O1Q3}f4Q3~Q43f2O1O1O2O2S4DO1pB1000pB1000pB2124pB1000pB1127pB1120O2O2S4Ei293okDpB0129S4FO2Q3zQ11p-0pB1000Q4FQ14Q3;Q3<Q3>p,2s2p+03WO3Q3<Q3?p,2s1p+03WO3O3f0Q11p-0pB1000Q4EQ13Q11f2f0O1Q4>pB1000pB1120Q13Q11f2Q4@O1pB1127Q11Q11f3f1O1Q4AQ11Q4BQ4Cf7Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120O2Q14Q3;Q3<Q3>p,2s2p+03[O3Q3<Q3?p,2s1p+03[O3O3f0Q11f4f0O1Q4>pB1000pB1120Q13Q11f5Q4@O1pB1127Q11Q11f6f1O1Q4AQ11Q4BQ4Cf:Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120O2Q13Q11f6Q4@O1pB1127Q11Q11f7f1O1Q4AQ11Q4BQ4Cf;Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120Q14Q3;Q3<Q3>p,2s2p+03_O3Q3<Q3?p,2s1p+03_O3O3f0Q11f8Q4@O1pB1127Q11Q11f:f1O1Q4AQ11Q4BQ4Cf>Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120g02XCQ1Ep,2s1O1Q25O2g02XcS4GQ3VQ3[O2Q4GQ3VQ3[Q13Q2UQ25Q1Ep,2s1O1O2Q2WQ1Ep,2s1O1Q3lO2O2S4Hf0Q3Vg02YCS4IQ1_Q14Q11g02YjS4JQ1^p,2s2O1O1S4KQ4JQ1^p,2s1O1O1S4LO3S4Mg02ZHg02ZmS4NQ11Q14Q4NO1Q4JQ14Q11O1Q4NQ4Ng02[KQ14Q11Q4Jf1O1Q4Jf0O1O3Q14Q4Nf1f0O3g02[hf1f0O2O3i2:1ypB012:i2;1xpB012;Q1^p,2s2O1Q4KQ3@Q11Q4KO2Q1^p,2s1O1Q4LQ3@Q11Q4LO2O<S4Op+02LO4Q4MQ4IQ3:Q13Q13Q2mQ13Q16Q13Q18Q13Q1:Q13Q1<Q13Q1>Q13Q1@Q13Q1BQ13Q1DQ13Q1FQ13Q1HQ13Q1JQ13Q1NQ13Q1PQ13Q1RQ13Q1UQ13Q1WQ13Q1YQ13Q1[Q13Q1]Q13Q4MQ1oO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dQ39O2S4eg02\IS4fQ2nQ39Q4dQ13p-0p-0f1f1pB1000pB012:pB012;Q26Q28O2Q38O2S4gQ4fQ2mQ24Q2mQ4cg02]2S4hQ2mO1Q4fQ16Q23Q16Q4bQ4hQ16O1Q4fQ18Q22Q18Q4aQ4hQ18O1Q4fQ1:Q21Q1:Q4`Q4hQ1:O1Q4fQ1<Q20Q1<Q4_Q4hQ1<O1Q4fQ1>Q1~Q1>Q4^Q4hQ1>O1Q4fQ1@Q1}Q1@Q4]Q4hQ1@O1Q4fQ1BQ1|Q1BQ4\Q4hQ1BO1Q4fQ1DQ1{Q1DQ4[Q4hQ1DO1Q4fQ1FQ1zQ1FQ4ZQ4hQ1FO1Q4fQ1HQ1yQ1HQ4YQ4hQ1HO1Q4fQ1JQ1xQ1JQ4XQ4hQ1JO1Q4fQ1NQ1wQ1NQ4WQ4hQ1NO1Q4fQ1PQ1vQ1PQ4VQ4hQ1PO1Q4fQ1RQ1uQ1RQ4UQ4hQ1RO1Q4fQ1UQ1tQ1UQ4TQ4hQ1UO1Q4fQ1WQ1sQ1WQ4SQ4hQ1WO1Q4fQ1YQ1rQ1YQ4RQ4hQ1YO1Q4fQ1[Q1qQ1[Q4QQ4hQ1[O1Q4fQ1]Q1pQ1]Q4PQ4hQ1]O1Q4fQ1_Q1oQ4MQ1oQ4OQ4hQ1oO1O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6O6g02]PQ39Q4gQ3@p-0Q4gO2Q14p-0Q39Q4gO3eO3O6p+03dO4Q4eg02^6S4iQ1^p,2s2O1O1Q2UQ25Q4KO2Q4iQ1^p,2s1O1O1Q2UQ25Q4LO2g02^YQ3hQ3kO2Q2WQ25Q3hO2Q2UQ25Q3kO2Q2WQ25Q3lO2pB1000pB1000Q2UQ25Q3hO2S4jQ3Ig02_AQ3hQ3kf1O3pB0000i2<2HapB012<Q4jQ3IQ2UQ25Q3lO2pB1000pB112<Q11g02_eg02`ES4kg02a1g02a]Q11g02bFQ11g02boQ11g02cPQ2cO1O2g02cnS4lQ11g00gPg00>[S4mO1O2O3Q4lQ11Q4mO2O3g02dWO2g02eCQ4kO1O3g02ecQ4kO1g02fCQ11f1O2g02faQ11O1g02g?g02gcS4nQ11O1g02hNS4og02hmS4pQ4pg02iMS4qg02imS4rQ4nQ11O1Q4oQ4pQ4pQ4qg02jQS4sQ11g02k<Q11Q2cO2S4tg02k_g02lFS4uQ11Q25O2S4vO4g02liS4wO7Q3TQ4pO1g02mIQ4nQ11O1Q4oQ4pQ4pQ4qQ4rQ4nQ11O1Q4oQ4pQ4pQ4qQ4sQ11Q4vg02mmQ4tO4Q4wO7Q4rQ4nQ11O1Q4oQ4pQ4pQ4qQ4sQ11Q4tg02nTg02o;Q11Q4uQ11Q3hO2g02o^Q3jO1O3O4Q4wO7O7O8g030<Q4nQ11O1Q4qO2g030^f0f2Q3AQ14Q2:g031Pf0f2O2Q2<O3dg032<Q11Q25f1O3O4i2=4__ffpB212=i2>8__varmappB212>i2?5__witpB212?i2@4__x1pB012@Q11Q14Q11f0Q25O3Q13Q2UQ25f1O2Q2Wf1Q3lO2O2pB1000pB112@f0Q1Ep,2s1O1f7O2i2A7__arithpB212Ai2B7__sat15pB212Bi2C7__sat16pB212Ci2D5cstr0pB212Di2E4cstrpB212Ei2F3HQ1pB212Fi2G6Qself0pB212Gi2H2Z0pB012Hf0O1Q3[g00?:S4xQ11Q3XQ11Q13Q2VQ2Wf0Q3lO2O2pB0122g00m]g032[Q2`Q2cO1Q1Cp,2s1O1O2O1Q13Q2UQ25Q3XO2Q2WQ3XQ3lO2O2eQ1Ep,2s1O1fvf0O1O6pB012Hf0O1i2I1si2J1nn200112I0002111241112JpB212IQ4Hg033;Q3?Q3>p,2s1p,2s2Q3@g018lS4yg034jS4zp,1cO1O2Q14Q4yQ4zp,1cO1Q4zp,1cO1O3S4{eQ4{eQ14Q4yg036GS4|Q3>O1Q4|Q3?O1O3eQ3@Q11g00RRS4}g037bp,1cO1g00LSQ4}g039Bp,1rO1g03:]p,1cO1O2O1O2S4~O2Q14Q11Q4~Q4~O3S50eQ50eQ14Q11g00THS51Q3>O1Q51Q3?O1O3ep+036Q1FeQ1FeQ14Q11g03<>S52Q3>O1Q52Q3?O1S53O3ep+032Q1HeQ1HeQ14Q11g00V?S54Q3>O1Q54Q3?O1S55O3ep+02nQ1JeQ1JeQ14Q11g03=YS56Q3>O1Q56Q3?O1S57O3eQ4xQ11Q2Fp,2s1O1Q11Q14Q11Q3~f0O1Q40O3pB0122Q3@Q11Q40O2Q2Fp,2s2O1p+01KO6Q14Q11Q3~Q2Fp,2s2O1O1Q40O3S58eQ58eQ14Q11g03?4S59Q3>O1Q59Q3?O1S5:O3eQ4xQ11Q2Jp,2s1O1Q11Q14Q11Q3~f0O1Q4?O3pB0122Q3@Q11Q4?O2Q2Jp,2s2O1p+01JO6Q14Q11Q3~Q2Jp,2s2O1O1Q4?O3S5;eQ5;eQ14Q11g03@OS5<Q3>O1Q5<Q3?O1S5=O3ep+02RQ1[eQ1[eQ14Q11g00WZS5>Q3>O1Q5>Q3?O1S5?O3ep+01YQ11Q2XQ14Q11Q2YQ11g03AjS5@Q3>O1f1O3Q2YQ11Q5@Q3?O1f1O3O3pB1000i2K1jpB112KeQ11Q2Xg03CFQ3?Q3>f1O3S5ApB1000pB112KeQ11Q13Q2VQ2Wf0Q55O2O2Q5ApB1000pB112KeflQ3^eQ3^eQ2UQ25Q57O2ef0Q4HeQ4HeQ13Q2UQ25Q53O2Q2WQ53Q3lO2O2efhQ3_eQ3_eQ14Q11Q53Q25O3S5BQ13Q14Q11Q55Q25O3Q14Q11Q57Q25O3O2pB1000efdQ3`eQ3`eQ3MQ5BO1S5CQ13Q2WQ57Q53O2Q2UQ55Q53O2O2pB1000ef`Q3aeQ3aeQ5CQ2WQ55Q53O2Q14Q11Q57Q55O3pB1000pB1000efLQ3geQ3geQ14Q11Q5?Q2`Q2cO1O3ep+02^Q1UeQ1UeQ1Uep+02ZQ1WeQ1WeQ1WefGf:fCQ11fHf0O1Q3|pB1000pB1120S5DeQ5DeQ5Def?Q11fHQ41O1pB1127S5EeQ5EeQ11fHQ3}f0Q5:O2O1pB1127ef>Q11Q11fIf1O1Q3MQ14Q11Q43Q42O1Q25O3O1Q14Q11Q3}Q43Q3{p,2s1Q1Tp,2s1O1f3O3O1Q45O2Q25O3Q14Q11Q3}Q43Q3{p,2s1Q1Tp,2s1O1f4O3O1Q47O2Q25O3fMQ49Q4:Q3{p,2s1Q1Tp,2s1O1f5O3S5FO1Q3}f4Q3~Q43Q5FO1O1O2O2O1pB1000pB1000pB1000pB1000pB1127pB1120S5GeQ5GeQ11Q11fIf1O1Q42Q11Q44Q46Q48fNQ4;O1pB1000pB1000pB1000pB2124pB1000pB1127pB1120ef6Q11f;f0O1Q4>pB1000pB1120S5HeQ5HeQ5Hef2Q11f;Q4@O1pB1127S5IeQ5IeQ11f;Q3}f0Q5=O2O1pB1127ef1Q11Q11f<f1O1Q14Q11Q3}Q43Q4AO1Q45O2Q25O3Q14Q11Q3}Q43Q3{p,2s1Q1Vp,2s1O1f3O3O1Q47O2Q25O3f?Q49Q4:Q3{p,2s1Q1Vp,2s1O1f4O3S5JO1Q3}f3Q3~Q43Q5JO1O1O2O2O1pB1000pB1000pB1000pB1127pB1120S5KeQ5KeQ11Q11f<f1O1Q4AQ11Q4BQ4Cf@Q4DO1pB1000pB1000pB2124pB1000pB1127pB1120ep+03cONi2L3XwspB212Li2M3HD2pB012Mi2N3HD1pB012Nf1f0O2n2011000000121000000pB0126i2O3HD0pB012Of1f0O2n2011000000121000000pB0126pB0129f1f0O2n201100000012112;000pB2124i2P3HL2pB012Pi2Q3HL1pB012Qf1f0O2n2011000000121000000pB0126i2R3HL0pB012Rf1f0O2n2011000000121000000pB0126pB0128f1f0O2n201100000012112;000pB2124i2S3C14pB012Si2T3C13pB012Tf1f0O2n2001000000121000000pB0126i2U3C12pB012Uf1f0O2n2001000000121000000pB0126i2V3C11pB012Vf1f0O2n2011000000121000000pB0126i2W3C10pB012Wf1f0O2n2011000000121000000pB0126i2X2C9pB012Xf1f0O2n2011000000121000000pB0126i2Y2C8pB012Yf1f0O2n2011000000121000000pB0126i2Z2C7pB012Zf1f0O2n2011000000121000000pB0126i2[2C6pB012[f1f0O2n2011000000121000000pB0126i2\2C5pB012\f1f0O2n2011000000121000000pB0126i2]2C4pB012]f1f0O2n2011000000121000000pB0126i2^2C3pB012^f1f0O2n2011000000121000000pB0126i2_2C2pB012_f1f0O2n2011000000121000000pB0126i2`2C1pB012`f1f0O2n2011000000121000000pB2126i2a5QtblDpB012ai2b5QtblLpB012bf1f0O2n2001000000121000000i2c5QtblspB212cpB2126pB2126pB2126pB2126i2d9QdistbitspB212di2e8QlenbitspB212epB012ci2f5QctblpB012ff1f0O2n2001000000121000000pB0126i2g6Qlens2pB012gf1f0O2n2001000000121000000pB0126i2h6Qlens1pB012hf1f0O2n2011000000121000000pB0126i2i4QwinpB012if1f0O2n2011000000121000000pB0126i2j5QnlenpB012jf1f0O2n2011000000121000000pB0126i2k6QncodepB012kf1f0O2n2011000000121000000pB0126pB012df1f0O2n2011000000121000000pB0126pB012ef1f0O2n2011000000121000000pB0126i2l6QextrapB012lf1f0O2n2011000000121000000pB0126i2m7QoffsetpB012mf1f0O2n2011000000121000000pB0126i2n7QlengthpB012nf1f0O2n2011000000121000000pB0126i2o6QcheckpB012of1f0O2n2011000000121000000pB0126i2p7QLcodespB012pi2q6QLworkpB012qf1f0O2n2001000010121000000pB0126i2r6QLlenspB012rf1f0O2n2001000010121000000pB0126i2s5QLwinpB012sf1f0O2n2001000010121000000pB0126i2t5QselfpB012tf1f0O2n2011000010121000000pB0126i2u5QbackpB012uf1f0O2n2011000010121000000pB0126i2v5QsanepB012vf1f0O2n2011000010121000000pB0126i2w5QnextpB012wf1f0O2n2011000010121000000pB0126i2x9QdistcodepB012xf1f0O2n2011000010121000000pB0126i2y8QlencodepB012yf1f0O2n2011000010121000000pB0126i2z5QbitspB012zf1f0O2n2011000010121000000pB0126i2{5QholdpB012{f1f0O2n2011000010121000000pB0126i2|5QwblkpB012|f1f0O2n2011000010121000000pB0126i2}6QwnextpB012}f1f0O2n2011000010121000000pB0126i2~6QwhavepB012~f1f0O2n2011000010121000000pB0126i306QwsizepB0130f1f0O2n2011000010121000000pB0126i316QwbitspB0131f1f0O2n2011000010121000000pB0126i325QheadpB0132f1f0O2n2011000010121000000pB0126i336QtotalpB0133f1f0O2n2011000010121000000pB0126i345QdmaxpB0134f1f0O2n2011000010121000000pB0126i356QflagspB0135f1f0O2n2011000010121000000pB0126i369QhavedictpB0136f1f0O2n2011000010121000000pB0126i375QwrappB0137f1f0O2n2011000010121000000pB0126i385QlastpB0138f1f0O2n2011000010121000000pB0126i395QmodepB0139f1f0O2n2011000010121000000pB0126f1f0O2n2111000000121000000i3:1apB213:i3;2HQpB213;i3<3HQ0pB213<i3=1fpB013=o").
Qed.

  Lemma ff_loop_inst : ff_loopo s2 c r = ff_loopo s1 c r.
  Proof.
    unfold ff_loopo.
    replace (ff0o s2 c) with (ff0o s1 c).
    2:{ pose proof HQ as HQ0. ieq_open HQ0 E. unfold ff0o. rewrite Qhold, Qbits. reflexivity. }
    replace (ff_stepo (ffxo s2 c r) s2) with (ff_stepo (ffxo s1 c r) s1); [reflexivity|].
    extensionality f. unfold ff_stepo. rewrite fast_trip_inst. cbn [x_last x_end ffxo]. reflexivity.
  Qed.
End Inst.





Definition mode_ok (st : fstep) : Prop := match st with FCont _ => True | FBreak _ m _ => m = TYPE \/ m = BAD end.

Lemma dodist_mode : forall k x s here f, mode_ok (dodist k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. rewrite dodist_S. cbv zeta.
  destruct (negb _); [| destruct (_ =? 0); [apply IH | right; reflexivity]].
  destruct (_ <? _); [| exact I]. destruct (_ && _); [right; reflexivity | exact I].
Qed.
Lemma dolen_mode : forall k x s here f, mode_ok (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. rewrite dolen_S. cbv zeta.
  destruct (_ =? 0); [exact I|]. destruct (negb _); [apply dodist_mode|].
  destruct (_ =? 0); [apply IH|]. destruct (negb _); [left | right]; reflexivity.
Qed.
Lemma ff_loopo_mode : forall s c r, match snd (ff_loopo s c r) with Some (m, _) => m = TYPE \/ m = BAD | None => True end.
Proof.
  intros s c r. unfold ff_loopo.
  set (n := 8 * ic_avail_in c + ic_avail_out c + 80). clearbody n. set (f := ff0o s c). clearbody f.
  remember (Z.to_nat n) as m eqn:Em. revert n Em f.
  induction m as [|m IH]; intros n Em f.
  - rewrite iterZ_le0 by lia. exact I.
  - rewrite iterZ_step by lia. unfold ff_stepo at 1.
    pose proof (dolen_mode 4 (ffxo s c r) s (code_at s (is_lencode s) (Z.land (f_hold (fpull2_if (ffxo s c r) f)) (x_lmask (ffxo s c r)))) (fpull2_if (ffxo s c r) f)) as M.
    unfold fast_trip. destruct (dolen 4 _ s _ _) as [f'|f' mode msg]; cbn [mode_ok] in M.
    + destruct (_ && _); [apply IH; lia | exact I].
    + exact M.
Qed.





Theorem fastc_proof : FASTC.
Proof.
  intros s1 s2 c r HC E HQ HU Hh Hl. unfold amodify. cbn [RES2]. split; [reflexivity|].
  notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E.
  pose proof HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
  unfold RESTORE. cbn [w_s w_c w_r].
  set (cR := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)).
  set (sR1 := iset_bits (iset_hold s1 (ir_hold r)) (ir_bits r)).
  set (sR2 := iset_bits (iset_hold s2 (ir_hold r)) (ir_bits r)).
  assert (ER : is_mode sR1 = LEN) by (subst sR1; sacc; exact E).
  assert (HQR : IEQ sR1 sR2) by (subst sR1 sR2; ieq_close E).
  assert (HCR : CORE sR1).
  { apply (CORE_keep s1); [exact HC | subst sR1; sacc; reflexivity .. | subst sR1; sacc; exact C14]. }
  rewrite !inflate_fast_eqo. rewrite (ff_loop_inst sR1 sR2 cR r HCR ER HQR).
  pose proof (ff_loopo_mode sR1 cR r) as HM.
  destruct (ff_loopo sR1 cR r) as [f mm]. cbn [snd] in HM.
  unfold ff_posto, LOAD. cbv zeta.
  destruct mm as [[mode [msg|]]|].
  - destruct HM as [-> | ->]; subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc;
      (apply WMID_mk; [ieq_close E | uw0 W5 F0]).
  - destruct HM as [-> | ->]; subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc;
      (apply WMID_mk; [ieq_close E | uw0 W5 F0]).
  - subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc.
    apply WMID_mk; [ieq_close E | uw0 W5 F0].
Qed.
End RefInflateEqF.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Section Dispatch.
  Variable flush : Z.
  Hypothesis fastc : FASTC.

  Theorem dispatch_cong : forall s1 s2 c r,
    WINV (mkW s1 c r) -> IEQ s1 s2 -> UW s1 c r ->
    RES2 (dispatch ivar_ref flush (mkW s1 c r)) (dispatch ivar_ref flush (mkW s2 c r)).
  Proof.
    intros s1 s2 c r HW HQ HU. pose proof HW as HW0. unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (HC & HR & HMF & HWF & HWB).
    unfold dispatch. rstep gs_eq. cbv zeta. destruct HQ as [[Qm Qrest1] Qrest2]. rewrite Qm.
    assert (HQ : IEQ s1 s2) by (split; [split; [exact Qm|exact Qrest1]|exact Qrest2]). clear Qrest1 Qrest2.
    Ltac tryc lem ftac := lazymatch goal with |- RES2 ((if is_mode ?s =? ?M then _ else _) _) _ =>
      destruct (Z.eqb_spec (is_mode s) M) as [E|?NE]; [apply lem; [ftac | exact E | assumption | assumption] |] end.
    tryc (arm_HEAD_cong ivar_ref) ltac:(exact I).
    tryc (arm_gz_cong FLAGS FTrue arm_FLAGS eq_refl) ltac:(exact I).
    tryc (arm_gz_cong TIME FTrue arm_TIME eq_refl) ltac:(exact I).
    tryc (arm_gz_cong OS FTrue arm_OS eq_refl) ltac:(exact I).
    tryc (arm_gz_cong EXLEN FTrue arm_EXLEN eq_refl) ltac:(exact I).
    tryc (arm_gz_cong EXTRA FTrue arm_EXTRA eq_refl) ltac:(exact I).
    tryc (arm_gz_cong NAME FTrue arm_NAME eq_refl) ltac:(exact I).
    tryc (arm_gz_cong COMMENT FTrue arm_COMMENT eq_refl) ltac:(exact I).
    tryc (arm_gz_cong HCRC FTrue arm_HCRC eq_refl) ltac:(exact I).
    tryc (arm_DICTID_cong ivar_ref flush) ltac:(exact I).
    tryc (arm_DICT_cong ivar_ref flush) ltac:(exact I).
    tryc (arm_TYPE_cong ivar_ref flush) ltac:(exact I).
    tryc (arm_TYPEDO_cong ivar_ref flush TYPEDO (or_intror eq_refl)) ltac:(exact I).
    tryc (arm_STORED_cong ivar_ref flush) ltac:(exact I).
    tryc (arm_COPY__cong) ltac:(exact I).
    tryc (arm_COPY_cong) ltac:(exact I).
    tryc (arm_TABLE_cong flush fastc) ltac:(exact HW0).
    tryc (arm_LENLENS_cong flush fastc) ltac:(rewrite E in HMF, HWF; mred_in HMF; mred_in HWF; destruct HMF as (HCm & Hb8 & Hnc & Hnl & Hnd & Hh & HLs); unfold LL; repeat (split; [first [assumption | lia]|]); exact HWB).
    tryc (arm_CODELENS_cong flush fastc) ltac:(rewrite E in HMF, HWF; mred_in HMF; mred_in HWF; destruct HMF as (HCm & Hbx & Hnl & Hnd & Hh & HLs & HT); unfold CL; repeat (split; [first [assumption | lia]|]); exact HWB).
    tryc (arm_LEN__cong fastc) ltac:(exact HC).
    tryc (arm_LEN_cong fastc) ltac:(exact HC).
    tryc (arm_LENEXT_cong) ltac:(exact HC).
    tryc (arm_DIST_cong) ltac:(exact HC).
    tryc (arm_DISTEXT_cong) ltac:(exact HC).
    tryc (arm_MATCH_cong) ltac:(exact HC).
    tryc (arm_LIT_cong) ltac:(exact I).
    tryc (arm_CHECK_cong) ltac:(exact I).
    tryc (arm_LENGTH_cong LENGTH FTrue ltac:(discriminate) ltac:(discriminate)) ltac:(exact I).
    tryc (arm_DONE_cong DONE FTrue) ltac:(exact I).
    tryc (arm_BAD_cong FTrue) ltac:(exact I).
    tryc (arm_MEM_cong FTrue) ltac:(exact I).
    
    destruct (Z.eqb_spec (is_mode s1) SYNC) as [E|NE'].
    - apply (arm_SYNC_cong FTrue); [exact I | exact E | exact HQ | exact HU].
    - exfalso. unfold MF in HMF.
      repeat match goal with N : is_mode s1 <> ?K |- _ => rewrite (proj2 (Z.eqb_neq _ _) N) in HMF; clear N end.
      cbn [orb] in HMF. exact HMF.
  Qed.
End Dispatch.





Section Loop.
  Variable flush : Z.
  Hypothesis fastc : FASTC.

  Lemma WMID_c : forall w1 w2, WMID w1 w2 -> w_c w2 = w_c w1.
  Proof. intros w1 w2 (Ec & _). exact Ec. Qed.

  Lemma iter_cong : forall m w1 w2, WINV w1 -> WMID w1 w2 ->
    let '(st1, w1') := iterZ (Z.of_nat m) (lstep flush) (fun w0 => (SLeave, w0)) w1 in
    let '(st2, w2') := iterZ (Z.of_nat m) (lstep flush) (fun w0 => (SLeave, w0)) w2 in
    st2 = st1 /\ WMID w1' w2'.
  Proof.
    induction m as [|m IH]; intros w1 w2 HW HM.
    - cbn [Z.of_nat]. rewrite !iterZ_le0 by lia. split; [reflexivity|exact HM].
    - rewrite !iterZ_step by lia. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
      destruct w1 as [s1 c r]. destruct w2 as [s2 c2 r2]. destruct HM as (Ec & Er & HQ & HU). cbn [w_s w_c w_r] in Ec, Er, HQ, HU. subst c2 r2.
      pose proof (dispatch_safe flush (mkW s1 c r) s1 c r HW ltac:(lia)) as D.
      pose proof (dispatch_cong flush fastc s1 s2 c r HW HQ HU) as R.
      unfold lstep at 1 3.
      destruct (dispatch ivar_ref flush (mkW s1 c r)) as [u w1'|w1'|rc w1'];
        destruct (dispatch ivar_ref flush (mkW s2 c r)) as [u2 w2'|w2'|rc2 w2']; cbn [RES2] in R; try contradiction.
      + destruct R as [-> R]. destruct D as [HW' _]. apply IH; [exact HW'|exact R].
      + split; [reflexivity|exact R].
      + destruct R as [-> R]. split; [reflexivity|exact R].
  Qed.

  Theorem inf_loop_cong : forall w1 w2, WINV w1 -> WMID w1 w2 ->
    let '(st1, w1') := inf_loop ivar_ref flush w1 in
    let '(st2, w2') := inf_loop ivar_ref flush w2 in
    st2 = st1 /\ WMID w1' w2'.
  Proof.
    intros w1 w2 HW HM. unfold inf_loop. change (fun w0 : iw => _) with (lstep flush) at 1.
    change (fun w0 : iw => match dispatch ivar_ref flush w0 with ARun _ w' => inl w' | ALeave w' => inr (SLeave, w') | ARet rc w' => inr (SRet rc, w') end) with (lstep flush).
    rewrite (WMID_c _ _ HM).
    set (n := 64 * (ic_avail_in (w_c w1) + ic_avail_out (w_c w1) + 64)).
    destruct (Z_lt_le_dec n 0) as [Hn|Hn].
    - rewrite !iterZ_le0 by lia. split; [reflexivity|exact HM].
    - rewrite <- (Z2Nat.id n) by lia. apply iter_cong; [exact HW|exact HM].
  Qed.
End Loop.






Lemma blit_agree : forall (w1 w2 src : arr) dofs sofs n j,
  arr_len w2 = arr_len w1 ->
  (arr_get w2 j = arr_get w1 j \/ (dofs <= j < dofs + n /\ 0 <= j < arr_len w1)) ->
  arr_get (arr_blit w2 dofs src sofs n) j = arr_get (arr_blit w1 dofs src sofs n) j.
Proof.
  intros w1 w2 src dofs sofs n j HL H. rewrite !arr_get_blit. unfold arr_inb. rewrite HL.
  destruct H as [H|[H1 H2]].
  - destruct ((dofs <=? j) && (j <? dofs + Z.max 0 n) && ((0 <=? j) && (j <? arr_len w1))); [reflexivity|exact H].
  - replace ((dofs <=? j) && (j <? dofs + Z.max 0 n) && ((0 <=? j) && (j <? arr_len w1))) with true; [reflexivity|].
    symmetry. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.


Ltac ieq_facts HQ :=
  let HQ' := fresh "XQ" in pose proof HQ as HQ';
  unfold IEQ in HQ'; cbv zeta in HQ';
  destruct HQ' as ((Xmode & Xlast & Xwrap & Xhavedict & Xflags & Xdmax & Xtotal & Xhead & Xwbits & Xwsize & Xwhave & Xwnext
                    & Xwblk & Xhold & Xbits & Xlencode & Xdistcode & Xnext & Xsane & Xback & Xself & XLwin & XLlens & XLwork & XLcodes)
                   & Xcheck & Xlength & Xoffset & Xextra & Xlenbits & Xdistbits & Xncode & Xnlen & Xwin & Xlens1 & Xlens2 & Xctbl & Xtbls).

Ltac ieq_xfer :=
  unfold IEQ; cbv zeta; sacc;
  repeat match goal with |- _ /\ _ => split end;
  first [ assumption | reflexivity | idtac ].

Lemma shl32_1_nz : forall wb, 0 < wb < 32 -> wrap32 (Z.shiftl 1 wb) <> 0.
Proof.
  intros wb Hwb. rewrite Z.shiftl_1_l. rewrite wrap32_id; [pose proof (Z.pow_pos_nonneg 2 wb); lia|].
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.

Section UpdW.
  Variable t1 : inflate_state.
Variable t2 : inflate_state.
Variable src : arr.
Variable e : Z.
Variable copy : Z.
  Hypothesis HC : CORE t1.
  Hypothesis Hb : is_window_blk t1 <> None.
  Hypothesis HQ : IEQ t1 t2.
  Hypothesis Hcopy : 0 <= copy.

  Let V := wrap32 (Z.shiftl 1 (is_wbits t1)).

  
  Lemma sA_cong : exists u1 u2,
    updw_core t1 src e copy = updw_core u1 src e copy /\ updw_core t2 src e copy = updw_core u2 src e copy
    /\ IEQ u1 u2 /\ is_wsize u1 = V /\ 0 <= is_whave u1 <= V /\ 0 <= is_wnext u1 /\ (V <> 0 -> is_wnext u1 < V)
    /\ (is_whave u1 < V -> is_wnext u1 = is_whave u1) /\ arr_len (is_window u1) = V /\ is_wbits u1 = is_wbits t1 /\ 0 <= V.
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefInflateEqS ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p,2HCg02Q>p,2t1O1g006=S10g002gS11g01Q^S12g01R@S13O1g01SQS14p,2t1O1g02RZS15Q13O1O3S16Q11g0010S17g01MGS18p,2t1O1g0074S19O3S1:pB1000S1;Q10g02PeS1<Q16O1Q10Q11Q17g01_>S1=Q17g01`TS1>p,2t1O1O2S1?g02S<S1@g009dS1Ag00:gS1BO1g01KjS1Cp,2t1O1O2S1DO3S1EQ1<Q11Q17Q1Cp,2t1O1Q19O3S1FO1S1GO2S1HpB1000S1IQ10Q1<Q1:O1S1JQ11Q17Q18p,2t1O1Q1DO3pB1000S1KQ10g006XS1LQ19g01NdS1Mp,2t1O1O2S1NQ10Q1LQ19g01PAS1Op,2t1O1O2S1PQ10Q1:Q10Q11Q17Q1Mp,2t1O1Q19O3S1QQ11Q17Q1Op,2t1O1Q19O3S1RO2S1SpB1000S1TQ10Q1JQ10g008kS1UQ1Op,2t1O1Q18p,2t1O1O2Q1LQ1Mp,2t1O1Q18p,2t1O1O2S1VO2S1WpB1000S1XQ10Q1JQ1UQ1Mp,2t1O1Q18p,2t1O1O2Q11Q17Q1Op,2t1O1Q1Mp,2t1O1O3S1YpB1000S1ZpB1000S1[Q10Q1FQ10Q16Q1<Q11Q17g01C<S1\p,2t1O1Q19O3O1O2pB1000S1]Q10Q11Q17Q1=Q17g01b2S1^p,2t1O1O2S1_Q1Ag00:BS1`Q1`Q1`Q1`Q1`Q1`g00H^S1aQ1`Q1BO1O1S1bO1O1O1O1O1O1O1O3S1cQ10Q11Q17Q1=Q17g01cNS1dp,2t1O1O2S1eQ1AQ1`Q1`Q1`Q1`Q1`Q1aQ1`Q1`Q1BO1O1S1fO1S1gO1O1O1O1O1O1O3S1hQ10Q11Q17Q1=Q17g01djS1ip,2t1O1O2S1jQ1AQ1`Q1`Q1aQ1`Q1`Q1aQ1`Q1aQ1bO1O1O1O1O1O1O1O1O1O3S1kQ10Q11Q17g01ZfS1lp,2t1O1Q1AQ1BO1O3S1mQ10Q1LQ19g01iES1np,2t1O1O2Q1UQ1np,2t1O1g009GQ1AQ1`Q1BO1O1S1oQ1AQ1`Q1`Q1`Q1fO1S1pO1O1O1S1qO2S1rO2O2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20g02V<S21g03DkS22Q22Q21Q22Q22Q10Q11Q22g03FOS23p,2t1p,3srcp,1ep,4copyO4S24Q23f1p,3srcp,1ep,4copyO4O3Q10Q11Q22Q23p,2t2p,3srcp,1ep,4copyO4S25Q23f0p,3srcp,1ep,4copyO4O3S26Q10g01>kS27f1f0O2Q10Q11Q17Q18f1O1p,1VO3Q10Q10Q1LQ19Q1Mf1O1O2Q1LQ1Mf1O1p,1VO2O2Q10Q1LQ19Q1Of1O1O2Q10Q1<Q11Q17p,1VQ19O3S28O1S29Q1UQ1Of2O1p,1VO2pB1000Q10Q1UQ1Mf1O1p,1VO2Q11Q17Q1Of2O1Q1Mf2O1O3pB1000Q10Q11Q17Q1=Q17Q1>f1O1O2p,1VO3Q10Q11Q17Q1Cf1O1Q1Cp,2t1O1O3Q1LQ19p,1VO2S2:O2O2O2O2O2O2O2O2O2O2i202u2pB0120O2i212u1pB0121S2;O2S2<f0Q1;Q20Q10Q1IQ1~Q2<f0Q1IQ1~Q10Q1KQ1}Q2<f0Q1KQ1}Q10Q1NQ1|Q2<f0Q1NQ1|Q10Q1PQ1{Q2<f0Q1PQ1{Q10Q1TQ1zQ2<f0Q1TQ1zQ10Q1XQ1yQ2<f0Q1XQ1yQ10Q1[Q1xQ2<f0Q1[Q1xQ10Q1]Q1wQ2<f0Q1]Q1wQ10Q1cQ1vQ2<f0Q1cQ1vQ10Q1hQ1uQ2<f0Q1hQ1uQ10Q1kQ1tQ2<f0Q1kQ1tQ10Q1mQ1sQ2<f0Q1mQ1sf]p,2HbO1Q1HQ10Q1EQ1GQ2<f0Q1EQ1Gg03Gkg032[S2=Q1AQ1BO1Q1Cp,2t1O1O2S2>O1Q10Q1LQ19g00LSS2?Q2>O1S2@O2Q1UQ2@Q1rO2O2p,2HQQ27p,2t1p,2t2O2S2AQ10Q10Q11Q17g01@DS2Bp,2t2O1Q2Bp,2t1O1O3S2CQ10Q11Q17g01A`S2Dp,2t2O1Q2Dp,2t1O1O3S2EQ10Q11Q17Q1\p,2t2O1Q1\p,2t1O1O3S2FQ10Q11Q17g01DXS2Gp,2t2O1Q2Gp,2t1O1O3S2HQ10Q11Q17g01F8S2Ip,2t2O1Q2Ip,2t1O1O3S2JQ10Q11Q17g01GUS2Kp,2t2O1Q2Kp,2t1O1O3S2LQ10Q11Q17g01I1S2Mp,2t2O1Q2Mp,2t1O1O3S2NQ10Q11Q17g01JNS2Op,2t2O1Q2Op,2t1O1O3S2PQ10Q11Q17Q1Cp,2t2O1Q1Cp,2t1O1O3S2QQ10Q11Q17Q18p,2t2O1Q18p,2t1O1O3S2RQ10Q11Q17Q1Mp,2t2O1Q1Mp,2t1O1O3S2SQ10Q11Q17Q1Op,2t2O1Q1Op,2t1O1O3S2TQ10Q11Q12Q13O1Q14p,2t2O1Q14p,2t1O1O3S2UQ10Q11Q17g01U3S2Vp,2t2O1Q2Vp,2t1O1O3S2WQ10Q11Q17g01VOS2Xp,2t2O1Q2Xp,2t1O1O3S2YQ10Q11g00goS2Zg01WkS2[p,2t2O1Q2[p,2t1O1O3S2\Q10Q11Q2Zg004]S2]p,2t2O1Q2]p,2t1O1O3S2^Q10Q11Q17g01YJS2_p,2t2O1Q2_p,2t1O1O3S2`Q10Q11Q17Q1lp,2t2O1Q1lp,2t1O1O3S2aQ10Q11Q17g01\BS2bp,2t2O1Q2bp,2t1O1O3S2cQ10Q11Q13g01]^S2dp,2t2O1Q2dp,2t1O1O3S2eQ10Q11Q17Q1=Q17Q1>p,2t2O1O2Q1?O3S2fQ10Q11Q17Q1=Q17Q1^p,2t2O1O2Q1_O3S2gQ10Q11Q17Q1=Q17Q1dp,2t2O1O2Q1eO3S2hQ11Q17Q1=Q17Q1ip,2t2O1O2Q1jO3S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32Q10Q11Q17Q2Ip,2t1O1Q19O3Q11Q17g01fGS33p,2t2O1Q33p,2t1O1O3pB1000S34Q10Q11g00CkS35g01gdS36Q2Bp,2t1O1O1g00iMS37O3Q11Q17Q1np,2t2O1Q1np,2t1O1O3pB1000S38Q10Q11Q35g01jcS39Q2Bp,2t1O1O1Q37O3Q11Q17g01lDS3:p,2t2O1Q3:p,2t1O1O3pB1000S3;Q10Q11Q35g01mbS3<Q2Bp,2t1O1O1Q37O3Q11Q17g01oBS3=p,2t2O1Q3=p,2t1O1O3pB1000S3>Q10Q11Q35g020_S3?Q2Bp,2t1O1O1Q37O3Q11Q17g022AS3@p,2t2O1Q3@p,2t1O1O3pB1000S3AQ10Q11Q35g023`S3BQ2Bp,2t1O1O1Q37O3S3CQ11Q17g025@S3Dp,2t2O1Q3Dp,2t1O1O3pB1000S3EQ10Q11Q17Q2Bp,2t1O1g026`S3FO3S3GQ11Q17g028<S3Hp,2t2O1Q3Hp,2t1O1O3pB1000S3IQ10Q11Q35g029YS3JQ2Bp,2t1O1O1Q37O3Q10Q11Q17g02;8S3Kp,2t2O1Q3Kp,2t1O1O3Q10Q11Q17g02<TS3Lp,2t2O1Q3Lp,2t1O1O3Q11Q17g02>1S3Mp,2t2O1Q3Mp,2t1O1O3O2O2pB1000S3NQ10Q17Q10Q1LQ19f0O2S3OQ1Uf0Q1Mp,2t1O1O2O2Q11Q17g02?MS3PQ17Q1>p,2t2O1f1O3Q3PQ17Q1>p,2t1O1f1O3O3S3QpB1000i221ipB1122S3RQ10Q3GQ17Q10Q3OQ1Uf0Q3Mp,2t1O1O2O2S3SQ11Q17Q3PQ17Q1^p,2t2O1Q3PQ17g02@cf1O3S3TO3Q3PQ17Q1^p,2t1O1Q3TO3O3pB1000i231kpB1123pB1000S3UQ10Q11Q17Q2Bp,2t1O1g02B?S3VO3S3WQ17g02C\S3XQ10Q3OQ1Uf0Q1AQ1aQ1gO1O1O2O2S3YQ3SO2Q11Q17Q3PQ17Q1^p,2t2O1f1O3Q3PQ17Q1^p,2t1O1f1O3O3pB1000pB1122pB1000S3ZQ10Q3Wg02D6S3[Q1ip,2t1O1Q1ip,2t2O1g02ERS3\Q2[p,2t1O1Q3@p,2t1O1O5pB1000S3]Q3CQ10Q3[Q1ip,2t1O1Q1ip,2t2O1g02G1S3^Q2[p,2t1O1Q3@p,2t1O1O5Q3[Q1ip,2t1O1Q1ip,2t2O1g02HPS3_Q2]p,2t1O1Q3Dp,2t1O1O5O2pB1000S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lQ2<f0Q32Q10Q2CQ31Q3lQ2<pB1000S3mf0Q2CQ31Q10Q2EQ30Q3mf0Q2EQ30Q10Q2FQ2~Q3mf0Q2FQ2~Q10Q2HQ2}Q3mf0Q2HQ2}Q10Q2JQ2|Q3mf0Q2JQ2|Q10Q2LQ2{Q3mf0Q2LQ2{Q10Q2NQ2zQ3mf0Q2NQ2zQ10Q2PQ2yQ3mf0Q2PQ2yQ10Q2QQ2xQ3mf0Q2QQ2xQ10Q2RQ2wQ3mf0Q2RQ2wQ10Q2SQ2vQ3mf0Q2SQ2vQ10Q2TQ2uQ3mf0Q2TQ2uQ10Q2UQ2tQ3mf0Q2UQ2tQ10Q2WQ2sQ3mf0Q2WQ2sQ10Q2YQ2rQ3mf0Q2YQ2rQ10Q2\Q2qQ3mf0Q2\Q2qQ10Q2^Q2pQ3mf0Q2^Q2pQ10Q2`Q2oQ3mf0Q2`Q2oQ10Q2aQ2nQ3mf0Q2aQ2nQ10Q2cQ2mQ3mf0Q2cQ2mQ10Q2eQ2lQ3mf0Q2eQ2lQ10Q2fQ2kQ3mf0Q2fQ2kQ10Q2gQ2jQ3mf0Q2gQ2jQ10Q2hQ2iQ3mf0Q2hQ2iQ3lQ10Q34Q3kQ2<f0Q34Q3kQ10Q38Q3jQ2<f0Q38Q3jQ10Q3;Q3iQ2<f0Q3;Q3iQ10Q3>Q3hQ2<f0Q3>Q3hQ10Q3AQ3gQ2<f0Q3AQ3gQ10Q3EQ3fQ2<f0Q3EQ3fQ10Q3IQ3eQ2<f0Q3IQ3eQ10Q3NQ3dQ2<f0Q3NQ3dQ10Q3RQ3cQ2<f0Q3RQ3cQ10Q3UQ3bQ2<f0Q3UQ3bQ10Q3ZQ3aQ2<f0Q3ZQ3aQ10Q3]Q3`Q2<f0Q3]Q3`g03IFS3nQ18p,2t1O1Q19O2g03IhS3oQ1:g00DiS3pQ18p,2t1O1Q19O2S3qO2Q3qQ35Q3oQ1:Q2<f1Q1:p+02mf0O1Q1SQ10Q1QQ1RQ2<f0Q1QQ1RQ3np,1VQ19O2Q3oQ28Q3pp,1VQ19O2S3rO2Q3rQ35Q3oQ28Q2<f1Q28g03JKS3sQ22Q2;p,2t1Q3sQ22Q22Q10Q11Q22Q24Q24O3S3tQ10Q26Q10Q27p,2t1f0O2Q10Q11Q17Q18p,2t1O1p,1VO3S3uQ10Q10Q1NQ1LQ1Mp,2t1O1p,1VO2S3vO2S3wQ10Q1PQ10Q29Q1UQ1Op,2t1O1p,1VO2pB1000S3xQ10Q1UQ1Mp,2t1O1p,1VO2S3yQ1YpB1000S3zQ10Q11Q17Q1?p,1VO3S3{Q10Q11Q17Q1Cp,2t1O1Q1Cp,2t1O1O3S3|Q2:O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2O2O2pB0120S45p,2t2g03JeS46Q3tQ10Q11Q22Q25Q25O3S47Q10Q2AQ44O2S48O2S49g00>AS4:Q22Q24O2S4;Q46Q47Q48Q4:Q22Q25O2S4<Q46Q2AQ44p,2HQg00?:S4=Q17Q19Q17Q10Q11Q17f0p,1VO3Q43O2i241zpB0124Q4=Q17Q19Q17Q10Q11Q17Q19p,1VO3S4>Q10Q10Q3OQ1Lf0p,1VO2O2Q10Q1PQ10Q3xQ10Q1Uf0p,1VO2Q11Q17Q1Op,2t1O1f1O3pB1000Q3~O2O2O2O2O2pB0124Q4=Q17Q19Q17Q10Q4>Q10Q10Q1LQ19Q19O2S4?Q2:O2S4@Q10Q3OQ10Q29Q1Uf1p,1VO2pB1000Q10Q1UQ19p,1VO2S4AQ11Q17f1Q19O3S4BpB1000Q3~O2O2O2O2O2pB0124Q4=Q17Q19Q17Q10Q11Q17Q19f0O3Q10Q10Q4?Q3OO2Q10Q4?Q10Q1<Q11Q17f0Q19O3S4CO1Q1UQ19f1O2pB1000Q10Q1UQ19f0O2Q11Q17Q19Q19O3S4DpB1000Q10Q11Q17Q1?f0O3Q10Q3|Q3OO2O2O2O2O2O2O2i251VpB0125Q46Q4DQ10Q10Q4?Q4?O2S4EQ10Q4?Q10Q1<Q4DO1S4FQ1UQ19Q19O2S4GpB1000S4HQ10Q4GQ4DpB1000S4IQ10Q11Q17Q1?Q19O3S4JQ10Q3|Q4?O2S4KO2S4LO2S4MO2S4NO2S4OO2Q4:Q17Q19O2S4PQ46Q4EQ4OQ46Q4?Q4?Q4:Q17Q2@O2Q11Q17p,1VQ2@O3S4QeS4RQ4Qg02eCS4Sg02`ES4TO1g02ecS4UQ4TO1g03K@S4VQ17O1g02faS4WQ17O1g02imS4Xg02gcS4YQ17O1g02hNS4Zg02hmS4[Q4[g02iMS4\g02jQS4]Q17g02lFQ17Q19O2S4^g02mmS4_Q4^O4g02liS4`O7g030<Q4YQ17O1Q4\O2S4ag030^f0f2Q4:Q35Q37O2Q11Q35g031Pf0f2O2Q37O3dg032<Q17Q19f1O3O4S4bi264__ffpB2126i278__varmappB2127i285__witpB2128Q4?f0i297__arithpB2129S4ci2:5heq_VpB212:S4dQ4dO4Q46Q4?Q4NQ4dQ46Q4HQ4MQ4FQ4RQ4Qp-0Q4SQ4TO1Q4UQ4TO1Q4VQ17O1Q4WQ17O1g02g?S4eQ4YQ17O1Q4ZQ4[Q4[Q4\g03K^S4fQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4^g02k_S4gQ4^O4Q4`O7O6Q15Q4[O1g03LBS4hQ4YQ17O1Q4ZQ4[Q4[Q4\f2O6O8Q4aQ4bpB2126pB2127pB2128i2;4__p1pB012;p-0Q4Dg02NLS4ipB1000f1pB1000pB112;f0Q4Gf2O2pB2129pB212:pB0000Q46Q4IQ4LQ4GQ4PpB0000Q46Q4JQ4KQ4RQ4QQ17Q17g02_eS4jQ4Tg02a1S4kg02a]S4lQ17g02bFS4mQ17g02boQ17g02cPQ1BO1O2S4ng02cnS4oQ17g00gPS4pQ4pg00>[S4qO1O1S4rO2S4sO3S4tQ4lQ17Q4mQ17Q4nQ4oQ17Q4pQ4qO1O2S4uO3Q4oQ17Q4qO2S4vO3S4wO3g02dWS4xO2Q4jQ4TQ4kQ4lQ17Q4sQ4lQ17Q4uQ4vO3S4yO3Q4xO2Q4SQ4TO1O3O3Q4UQ4TO1g03LfS4zQ17g02fCS4{Q17f2O2f1Q4VQ17O1O4S4|Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17g02k<S4}Q17Q1`Q1BO1O2S4~Q4gQ4^O4Q4`O7S50Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4}Q17Q1BO2S51Q4gQ4~O4Q4`O7S52Q15Q4[O1Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q51Q4gQ4^O4Q4`O7S53O8O8Q4aQ4bpB2126pB2127pB2128i2<4__x1pB012<i2=4__x2pB012=Q17Q17Q4BQ11Q17f1f2O3S54Q11Q17f2Q19O3S55pB1000pB1000pB112<pB112=f0p,1VQ1?f2p+02WO4pB2129pB212:Q46Q3|Q4?Q4:Q17Q1Cp,2t1O1O2S56Q4dO4O4O4O4O4O4O4p,1Vf0O6Q1Op,2t1O1f4O6Q1Mp,2t1O1f5O6Q18p,2t1O1f9O6O4O4O4O4O4i2>2V0pB012>f0O1Q29Q3sQ22Q2;g03MDS57g03NcS58g03PBS59p,2t1p,1VO2Q19O2Q19O2S5:Q3sQ22Q22Q10Q11Q22Q24Q23Q5:p,3srcp,1ep,4copyO4O3S5;Q10Q26Q10Q27Q5:f0O2Q10Q11Q17Q18Q5:O1S5<p,1VO3Q10Q10Q1LQ19Q1MQ5:O1S5=O2Q1LQ5=p,1VO2O2Q10Q1LQ19Q1OQ5:O1S5>O2Q10Q29Q1UQ5>p,1VO2pB1000Q10Q1UQ5=p,1VO2Q11Q17Q5>Q5=O3pB1000Q10Q11Q17Q1=Q17Q1>Q5:O1S5?O2S5@p,1VO3Q10Q11Q17Q1CQ5:O1S5AQ1Cp,2t1O1O3Q2:O2O2O2O2O2O2O2S5BO2O2O2pB0120Q57Q58Q59p,2t2p,1VO2Q19O2Q19O2S5CQ46Q5;Q10Q11Q22Q25Q23Q5Cp,3srcp,1ep,4copyO4O3S5DQ10Q27Q5:Q5CO2S5EQ5BO2S5FO2Q4=Q17Q19Q17Q11Q22Q35Q22g03QaS5GQ18Q35Q22Q3pf0Q19O2S5HQ5:p,2t1n0100000020000S5IO1S5Jp,4copyO2Q57Q58g03R>S5KQ5Ig03S^S5LQ17Q1>Q5IO1S5MQ19p,3srcg00RRS5Np,1eQ5JO2Q5JO6O2Q19O2Q5JO2Q35Q22g00DKS5OQ3pQ2?Q5Np,4copyQ35Q17g00ICS5Pp,4copyQ2?Q5NQ5JQ1OQ5IO1S5QO2O1S5RO2p,4copyQ5Rn0100000020000S5SO2O1S5TQ19O2O1Q57Q58Q5KQ5KQ5IQ5LQ17Q5MQ5Qp,3srcQ5Np,1ep,4copyO2S5UQ5SO6S5VO2S5WQ5LQ17Q5VQ19p,3srcQ5Np,1eQ5TO2Q5TO6O2Q5TO2Q5JO2Q35Q22Q5PQ1MQ35Q22Q3pQ2?g00MhS5XQ5QQ5SO2O1S5YQ5JO2Q58Q58Q5WQ5YO2S5ZQ19O2Q5Zn0100000020101S5[O1S5\Q18Q5[O1O2Q57Q5[Q2?Q5XQ5\Q5SO2O1O2Q5[n0100000020101n0100000020101n0100000020101Q35Q22Q5GQ18Q35Q22Q3rQ57Q58Q59Q5:Q2@O2Q19O2Q19O2S5]Q5:n0100000020000S5^O1S5_p,4copyO2Q57Q58Q5KQ5^Q5LQ17Q1>Q5^O1S5`Q19p,3srcQ5Np,1eQ5_O2Q5_O6O2Q19O2Q5_O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ5_Q1OQ5^O1S5aO2O1S5bO2p,4copyQ5bn0100000020001S5cO2O1S5dQ19O2O1Q57Q58Q5KQ5KQ5^Q5LQ17Q5`Q5ap,3srcQ5UQ5cO6S5eO2S5fQ5LQ17Q5eQ19p,3srcQ5Np,1eQ5dO2Q5dO6O2Q5dO2Q5_O2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ5aQ5cO2O1S5gQ5_O2Q58Q58Q5fQ5gO2S5hQ19O2Q5hn0100000020101S5iO1S5jQ18Q5iO1O2Q57Q5iQ2?Q5XQ5jQ5cO2O1O2Q5in0100000020101n0100000020101n0100000020101O3pB0124Q4=Q35g00oNS5kQ35Q11Q22Q35Q22Q5GQ18Q35Q22Q3pQ19Q19O2S5lQ5:p,2t1n0100000020000S5mO1S5np,4copyO2Q57Q58Q5KQ5mQ5LQ17Q1>Q5mO1S5oQ19p,3srcQ5Np,1eQ5nO2Q5nO6O2Q19O2Q5nO2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ5nQ1OQ5mO1S5pO2O1S5qO2p,4copyQ5qn0100000020000S5rO2O1S5sQ19O2O1Q57Q58Q5KQ5KQ5mQ5LQ17Q5oQ5pp,3srcQ5UQ5rO6S5tO2S5uQ5LQ17Q5tQ19p,3srcQ5Np,1eQ5sO2Q5sO6O2Q5sO2Q5nO2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ5pQ5rO2O1S5vQ5nO2Q58Q58Q5uQ5vO2S5wQ19O2Q5wn0100000020101S5xO1S5yQ18Q5xO1O2Q57Q5xQ2?Q5XQ5yQ5rO2O1O2Q5xn0100000020101n0100000020101n0100000020101Q35Q22Q5GQ18Q35Q22f0Q5]Q5:n0100000020000S5zO1S5{p,4copyO2Q57Q58Q5KQ5zQ5LQ17Q1>Q5zO1S5|Q19p,3srcQ5Np,1eQ5{O2Q5{O6O2Q19O2Q5{O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ5{Q1OQ5zO1S5}O2O1S5~O2p,4copyQ5~n0100000020001S60O2O1S61Q19O2O1Q57Q58Q5KQ5KQ5zQ5LQ17Q5|Q5}p,3srcQ5UQ60O6S62O2S63Q5LQ17Q62Q19p,3srcQ5Np,1eQ61O2Q61O6O2Q61O2Q5{O2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ5}Q60O2O1S64Q5{O2Q58Q58Q63Q64O2S65Q19O2Q65n0100000020101S66O1S67Q18Q66O1O2Q57Q66Q2?Q5XQ67Q60O2O1O2Q66n0100000020101n0100000020101n0100000020101O3i2?1bpB012?Q4:Q22Q35Q22Q5GQ5<p,4copyO2Q57Q58Q5KQ5:Q5LQ17Q5?Q19p,3srcQ5Np,1eQ5<O2Q5<O6O2Q19O2Q5<O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ5<Q5>O2O1S68O2p,4copyQ68n0100000020000S69O2O1S6:Q19O2O1Q57Q58Q5KQ5KQ5:Q5LQ17Q5?Q5>p,3srcQ5UQ69O6S6;O2S6<Q5LQ17Q6;Q19p,3srcQ5Np,1eQ6:O2Q6:O6O2Q6:O2Q5<O2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ5>Q69O2O1S6=Q5<O2Q58Q58Q6<Q6=O2S6>Q19O2Q6>n0100000020101S6?O1S6@Q18Q6?O1O2Q57Q6?Q2?Q5XQ6@Q69O2O1O2Q6?n0100000020101n0100000020101n0100000020101O2Q3rg03U5Q11Q35Q3rQ5kO3S6AQ29pB1000Q29Q6ApB1000g03UPp,1VQ19O2f0O4S6BO6Q18p,2t1O1f9O6Q11Q22Q35Q22Q5GQ18Q35Q22Q3qQ5:p,2t1n0100000020000S6CO1S6Dp,4copyO2Q57Q58Q5KQ6CQ5LQ17Q1>Q6CO1S6EQ19p,3srcQ5Np,1eQ6DO2Q6DO6O2S6FQ19O2Q18Q6FO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ6DQ1OQ6CO1S6GO2O1S6HO2p,4copyQ6Hn0100000020000S6IO2O1S6JQ19O2O1Q57Q58Q5KQ5KQ6CQ5LQ17Q6EQ6Gp,3srcQ5UQ6IO6O2S6KQ5LQ17Q1>Q6KO1Q19p,3srcQ5Np,1eQ6JO2Q6JO6O2S6LQ6JO2Q18Q6LO1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q6KQ2?Q5XQ1OQ6KO1Q6IO2O1O2S6MO1Q18Q6MO1O2Q58Q6MQ19O2Q6Mn0100000020101S6NO1S6OQ18Q6NO1O2Q57Q6NQ2?Q5XQ6OQ6IO2O1O2Q6Nn0100000020101n0100000020101n0100000020101Q35Q22Q5GQ18Q35Q22Q3pQ5<Q19O2S6PQ57Q58Q59Q5:Q2?Q2=Q1AQ1BO1Q5AO2O1O2Q19O2Q19O2Q5:n0100000020000S6QO1S6Rp,4copyO2Q57Q58Q5KQ6QQ5LQ17Q1>Q6QO1S6SQ19p,3srcQ5Np,1eQ6RO2Q6RO6O2S6TQ19O2Q18Q6TO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ6RQ1OQ6QO1S6UO2O1S6VO2p,4copyQ6Vn0100000020001S6WO2O1S6XQ19O2O1Q57Q58Q5KQ5KQ6QQ5LQ17Q6SQ6Up,3srcQ5UQ6WO6O2S6YQ5LQ17Q1>Q6YO1Q19p,3srcQ5Np,1eQ6XO2Q6XO6O2S6ZQ6XO2Q18Q6ZO1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q6YQ2?Q5XQ1OQ6YO1Q6WO2O1O2S6[O1Q18Q6[O1O2Q58Q6[Q19O2Q6[n0100000020101S6\O1S6]Q18Q6\O1O2Q57Q6\Q2?Q5XQ6]Q6WO2O1O2Q6\n0100000020101n0100000020101n0100000020101S6^O3eQ11Q22Q35Q22Q5GQ18Q35Q22Q3qQ57Q58Q59p,2t1Q2@O2Q19O2Q19O2p,2t1n0100000020000S6_O1S6`p,4copyO2Q57Q58Q5KQ6_Q5LQ17Q1>Q6_O1S6aQ19p,3srcQ5Np,1eQ6`O2Q6`O6O2S6bQ19O2Q18Q6bO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ6`Q1OQ6_O1S6cO2O1S6dO2p,4copyQ6dn0100000020001S6eO2O1S6fQ19O2O1Q57Q58Q5KQ5KQ6_Q5LQ17Q6aQ6cp,3srcQ5UQ6eO6O2S6gQ5LQ17Q1>Q6gO1Q19p,3srcQ5Np,1eQ6fO2Q6fO6O2S6hQ6fO2Q18Q6hO1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q6gQ2?Q5XQ1OQ6gO1Q6eO2O1O2S6iO1Q18Q6iO1O2Q58Q6iQ19O2Q6in0100000020101S6jO1S6kQ18Q6jO1O2Q57Q6jQ2?Q5XQ6kQ6eO2O1O2Q6jn0100000020101n0100000020101n0100000020101Q6^O3eQ11Q22Q35Q22Q5GQ18Q35Q22Q3qQ57Q58Q59p,2t1Q1DO2Q19O2Q19O2p,2t1n0100000020000S6lO1S6mp,4copyO2Q57Q58Q5KQ6lQ5LQ17Q1>Q6lO1S6nQ19p,3srcQ5Np,1eQ6mO2Q6mO6O2S6oQ19O2Q18Q6oO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ6mQ1OQ6lO1S6pO2O1S6qO2p,4copyQ6qn0100000020000S6rO2O1S6sQ19O2O1Q57Q58Q5KQ5KQ6lQ5LQ17Q6nQ6pp,3srcQ5UQ6rO6O2S6tQ5LQ17Q1>Q6tO1Q19p,3srcQ5Np,1eQ6sO2Q6sO6O2S6uQ6sO2Q18Q6uO1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q6tQ2?Q5XQ1OQ6tO1Q6rO2O1O2S6vO1Q18Q6vO1O2Q58Q6vQ19O2Q6vn0100000020101S6wO1S6xQ18Q6wO1O2Q57Q6wQ2?Q5XQ6xQ6rO2O1O2Q6wn0100000020101n0100000020101n0100000020101Q35Q22Q5GQ18Q35Q22Q6PQ57Q58Q59Q5:Q1@Q1AQ1BO1Q5AO2O2Q19O2Q19O2Q5:n0100000020000S6yO1S6zp,4copyO2Q57Q58Q5KQ6yQ5LQ17Q1>Q6yO1S6{Q19p,3srcQ5Np,1eQ6zO2Q6zO6O2S6|Q19O2Q18Q6|O1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ6zQ1OQ6yO1S6}O2O1S6~O2p,4copyQ6~n0100000020001S70O2O1S71Q19O2O1Q57Q58Q5KQ5KQ6yQ5LQ17Q6{Q6}p,3srcQ5UQ70O6O2S72Q5LQ17Q1>Q72O1Q19p,3srcQ5Np,1eQ71O2Q71O6O2S73Q71O2Q18Q73O1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q72Q2?Q5XQ1OQ72O1Q70O2O1O2S74O1Q18Q74O1O2Q58Q74Q19O2Q74n0100000020101S75O1S76Q18Q75O1O2Q57Q75Q2?Q5XQ76Q70O2O1O2Q75n0100000020101n0100000020101n0100000020101O3eQ5;eQ46Q5DQ5FQ4=Q17Q18p,2t1O1Q17Q11Q22Q35Q22Q5GQ18Q35Q22Q5HQ57Q58Q59p,2t2Q2?Q2=Q1AQ1BO1Q1Cp,2t2O1O2O1S77O2Q19O2Q19O2p,2t2n0100000020000S78O1S79p,4copyO2Q57Q58Q5KQ78Q5LQ17Q1>Q78O1S7:Q19p,3srcQ5Np,1eQ79O2Q79O6O2S7;Q19O2Q18Q7;O1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ79Q1OQ78O1S7<O2O1S7=O2p,4copyQ7=n0100000020000S7>O2O1S7?Q19O2O1Q57Q58Q5KQ5KQ78Q5LQ17Q7:Q7<p,3srcQ5UQ7>O6O2S7@Q5LQ17Q1>Q7@O1Q19p,3srcQ5Np,1eQ7?O2Q7?O6O2S7AQ7?O2Q18Q7AO1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q7@Q2?Q5XQ1OQ7@O1Q7>O2O1O2S7BO1Q18Q7BO1O2Q58Q7BQ19O2Q7Bn0100000020101S7CO1S7DQ18Q7CO1O2Q57Q7CQ2?Q5XQ7DQ7>O2O1O2Q7Cn0100000020101n0100000020101n0100000020101Q35Q22Q5GQ18Q35Q22Q3pQ18Q5CO1S7EQ19O2S7FQ57Q58Q59Q5CQ2?Q2=Q1AQ1BO1Q1CQ5CO1S7GO2O1O2Q19O2Q19O2Q5Cn0100000020000S7HO1S7Ip,4copyO2Q57Q58Q5KQ7HQ5LQ17Q1>Q7HO1S7JQ19p,3srcQ5Np,1eQ7IO2Q7IO6O2S7KQ19O2Q18Q7KO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ7IQ1OQ7HO1S7LO2O1S7MO2p,4copyQ7Mn0100000020001S7NO2O1S7OQ19O2O1Q57Q58Q5KQ5KQ7HQ5LQ17Q7JQ7Lp,3srcQ5UQ7NO6O2S7PQ5LQ17Q1>Q7PO1Q19p,3srcQ5Np,1eQ7OO2Q7OO6O2S7QQ7OO2Q18Q7QO1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q7PQ2?Q5XQ1OQ7PO1Q7NO2O1O2S7RO1Q18Q7RO1O2Q58Q7RQ19O2Q7Rn0100000020101S7SO1S7TQ18Q7SO1O2Q57Q7SQ2?Q5XQ7TQ7NO2O1O2Q7Sn0100000020101n0100000020101n0100000020101S7UO3pB0124Q4=Q17Q1Cp,2t1O1Q17Q11Q22Q35Q22Q5GQ18Q35Q22Q3qQ57Q58Q59p,2t2Q2?Q2=Q1AQ1BO1f0O2O1O2Q19O2Q19O2p,2t2n0100000020000S7VO1S7Wp,4copyO2Q57Q58Q5KQ7VQ5LQ17Q1>Q7VO1S7XQ19p,3srcQ5Np,1eQ7WO2Q7WO6O2S7YQ19O2Q18Q7YO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ7WQ1OQ7VO1S7ZO2O1S7[O2p,4copyQ7[n0100000020000S7\O2O1S7]Q19O2O1Q57Q58Q5KQ5KQ7VQ5LQ17Q7XQ7Zp,3srcQ5UQ7\O6O2S7^Q5LQ17Q1>Q7^O1Q19p,3srcQ5Np,1eQ7]O2Q7]O6O2S7_Q7]O2Q18Q7_O1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q7^Q2?Q5XQ1OQ7^O1Q7\O2O1O2S7`O1Q18Q7`O1O2Q58Q7`Q19O2Q7`n0100000020101S7aO1S7bQ18Q7aO1O2Q57Q7aQ2?Q5XQ7bQ7\O2O1O2Q7an0100000020101n0100000020101n0100000020101Q7UO3pB0124Q4=Q17Q19Q17Q11Q22Q35Q22Q5GQ18Q35Q22Q5HQ5Cp,2t2n0100000020000S7cO1S7dp,4copyO2Q57Q58Q5KQ7cQ5LQ17Q1>Q7cO1S7eQ19p,3srcQ5Np,1eQ7dO2Q7dO6O2Q19O2Q7dO2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ7dQ1OQ7cO1S7fO2O1S7gO2p,4copyQ7gn0100000020000S7hO2O1S7iQ19O2O1Q57Q58Q5KQ5KQ7cQ5LQ17Q7eQ7fp,3srcQ5UQ7hO6S7jO2S7kQ5LQ17Q7jQ19p,3srcQ5Np,1eQ7iO2Q7iO6O2Q7iO2Q7dO2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ7fQ7hO2O1S7lQ7dO2Q58Q58Q7kQ7lO2S7mQ19O2Q7mn0100000020101S7nO1S7oQ18Q7nO1O2Q57Q7nQ2?Q5XQ7oQ7hO2O1O2Q7nn0100000020101n0100000020101n0100000020101Q35Q22Q5GQ18Q35Q22Q3rQ57Q58Q59Q5CQ77O2Q19O2Q19O2S7pQ5Cn0100000020000S7qO1S7rp,4copyO2Q57Q58Q5KQ7qQ5LQ17Q1>Q7qO1S7sQ19p,3srcQ5Np,1eQ7rO2Q7rO6O2Q19O2Q7rO2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ7rQ1OQ7qO1S7tO2O1S7uO2p,4copyQ7un0100000020001S7vO2O1S7wQ19O2O1Q57Q58Q5KQ5KQ7qQ5LQ17Q7sQ7tp,3srcQ5UQ7vO6S7xO2S7yQ5LQ17Q7xQ19p,3srcQ5Np,1eQ7wO2Q7wO6O2Q7wO2Q7rO2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ7tQ7vO2O1S7zQ7rO2Q58Q58Q7yQ7zO2S7{Q19O2Q7{n0100000020101S7|O1S7}Q18Q7|O1O2Q57Q7|Q2?Q5XQ7}Q7vO2O1O2Q7|n0100000020101n0100000020101n0100000020101O3pB0124Q4=Q35Q5kQ35Q11Q22Q35Q22Q5GQ18Q35Q22Q5lQ5Cp,2t2n0100000020000S7~O1S80p,4copyO2Q57Q58Q5KQ7~Q5LQ17Q1>Q7~O1S81Q19p,3srcQ5Np,1eQ80O2Q80O6O2Q19O2Q80O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ80Q1OQ7~O1S82O2O1S83O2p,4copyQ83n0100000020000S84O2O1S85Q19O2O1Q57Q58Q5KQ5KQ7~Q5LQ17Q81Q82p,3srcQ5UQ84O6S86O2S87Q5LQ17Q86Q19p,3srcQ5Np,1eQ85O2Q85O6O2Q85O2Q80O2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ82Q84O2O1S88Q80O2Q58Q58Q87Q88O2S89Q19O2Q89n0100000020101S8:O1S8;Q18Q8:O1O2Q57Q8:Q2?Q5XQ8;Q84O2O1O2Q8:n0100000020101n0100000020101n0100000020101Q35Q22Q5GQ18Q35Q22f0Q7pQ5Cn0100000020000S8<O1S8=p,4copyO2Q57Q58Q5KQ8<Q5LQ17Q1>Q8<O1S8>Q19p,3srcQ5Np,1eQ8=O2Q8=O6O2Q19O2Q8=O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ8=Q1OQ8<O1S8?O2O1S8@O2p,4copyQ8@n0100000020001S8AO2O1S8BQ19O2O1Q57Q58Q5KQ5KQ8<Q5LQ17Q8>Q8?p,3srcQ5UQ8AO6S8CO2S8DQ5LQ17Q8CQ19p,3srcQ5Np,1eQ8BO2Q8BO6O2Q8BO2Q8=O2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ8?Q8AO2O1S8EQ8=O2Q58Q58Q8DQ8EO2S8FQ19O2Q8Fn0100000020101S8GO1S8HQ18Q8GO1O2Q57Q8GQ2?Q5XQ8HQ8AO2O1O2Q8Gn0100000020101n0100000020101n0100000020101O3pB012?Q4:Q22Q35Q22Q5GQ7Ep,4copyO2Q57Q58Q5KQ5CQ5LQ17Q1>Q5CO1S8IQ19p,3srcQ5Np,1eQ7EO2Q7EO6O2Q19O2Q7EO2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ7EQ1OQ5CO1S8JO2O1S8KO2p,4copyQ8Kn0100000020000S8LO2O1S8MQ19O2O1Q57Q58Q5KQ5KQ5CQ5LQ17Q8IQ8Jp,3srcQ5UQ8LO6S8NO2S8OQ5LQ17Q8NQ19p,3srcQ5Np,1eQ8MO2Q8MO6O2Q8MO2Q7EO2Q35Q22Q5PQ1MQ35Q22Q3pQ2?Q5XQ8JQ8LO2O1S8PQ7EO2Q58Q58Q8OQ8PO2S8QQ19O2Q8Qn0100000020101S8RO1S8SQ18Q8RO1O2Q57Q8RQ2?Q5XQ8SQ8LO2O1O2Q8Rn0100000020101n0100000020101n0100000020101O2Q3rQ6BO6Q18p,2t1O1f9O6Q11Q22Q35Q22Q5GQ18Q35Q22Q3qQ5Cp,2t2n0100000020000S8TO1S8Up,4copyO2Q57Q58Q5KQ8TQ5LQ17Q1>Q8TO1S8VQ19p,3srcQ5Np,1eQ8UO2Q8UO6O2S8WQ19O2Q18Q8WO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ8UQ1OQ8TO1S8XO2O1S8YO2p,4copyQ8Yn0100000020000S8ZO2O1S8[Q19O2O1Q57Q58Q5KQ5KQ8TQ5LQ17Q8VQ8Xp,3srcQ5UQ8ZO6O2S8\Q5LQ17Q1>Q8\O1Q19p,3srcQ5Np,1eQ8[O2Q8[O6O2S8]Q8[O2Q18Q8]O1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q8\Q2?Q5XQ1OQ8\O1Q8ZO2O1O2S8^O1Q18Q8^O1O2Q58Q8^Q19O2Q8^n0100000020101S8_O1S8`Q18Q8_O1O2Q57Q8_Q2?Q5XQ8`Q8ZO2O1O2Q8_n0100000020101n0100000020101n0100000020101Q7UO3eQ11Q22Q35Q22Q5GQ18Q35Q22Q3qQ57Q58Q59p,2t2Q2@O2Q19O2Q19O2p,2t2n0100000020000S8aO1S8bp,4copyO2Q57Q58Q5KQ8aQ5LQ17Q1>Q8aO1S8cQ19p,3srcQ5Np,1eQ8bO2Q8bO6O2S8dQ19O2Q18Q8dO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ8bQ1OQ8aO1S8eO2O1S8fO2p,4copyQ8fn0100000020001S8gO2O1S8hQ19O2O1Q57Q58Q5KQ5KQ8aQ5LQ17Q8cQ8ep,3srcQ5UQ8gO6O2S8iQ5LQ17Q1>Q8iO1Q19p,3srcQ5Np,1eQ8hO2Q8hO6O2S8jQ8hO2Q18Q8jO1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q8iQ2?Q5XQ1OQ8iO1Q8gO2O1O2S8kO1Q18Q8kO1O2Q58Q8kQ19O2Q8kn0100000020101S8lO1S8mQ18Q8lO1O2Q57Q8lQ2?Q5XQ8mQ8gO2O1O2Q8ln0100000020101n0100000020101n0100000020101Q7UO3eQ1Cp,2t2O1p+01lO6Q18p,2t2O1p+01hO6Q11Q22Q35Q22Q5GQ18Q35Q22Q3pQ18p,2t2O1Q19O2Q57Q58Q59p,2t2Q1@Q1AQ1BO1Q1Cp,2t2O1O2O2Q19O2Q19O2p,2t2n0100000020000S8nO1S8op,4copyO2Q57Q58Q5KQ8nQ5LQ17Q1>Q8nO1S8pQ19p,3srcQ5Np,1eQ8oO2Q8oO6O2S8qQ19O2Q18Q8qO1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ8oQ1OQ8nO1S8rO2O1S8sO2p,4copyQ8sn0100000020000S8tO2O1S8uQ19O2O1Q57Q58Q5KQ5KQ8nQ5LQ17Q8pQ8rp,3srcQ5UQ8tO6O2S8vQ5LQ17Q1>Q8vO1Q19p,3srcQ5Np,1eQ8uO2Q8uO6O2S8wQ8uO2Q18Q8wO1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q8vQ2?Q5XQ1OQ8vO1Q8tO2O1O2S8xO1Q18Q8xO1O2Q58Q8xQ19O2Q8xn0100000020101S8yO1S8zQ18Q8yO1O2Q57Q8yQ2?Q5XQ8zQ8tO2O1O2Q8yn0100000020101n0100000020101n0100000020101Q35Q22Q5GQ18Q35Q22Q7FQ57Q58Q59Q5CQ1@Q1AQ1BO1Q7GO2O2Q19O2Q19O2Q5Cn0100000020000S8{O1S8|p,4copyO2Q57Q58Q5KQ8{Q5LQ17Q1>Q8{O1S8}Q19p,3srcQ5Np,1eQ8|O2Q8|O6O2S8~Q19O2Q18Q8~O1O2Q35Q22Q5OQ3pQ2?Q5Np,4copyQ35Q17Q5Pp,4copyQ2?Q5NQ8|Q1OQ8{O1S90O2O1S91O2p,4copyQ91n0100000020001S92O2O1S93Q19O2O1Q57Q58Q5KQ5KQ8{Q5LQ17Q8}Q90p,3srcQ5UQ92O6O2S94Q5LQ17Q1>Q94O1Q19p,3srcQ5Np,1eQ93O2Q93O6O2S95Q93O2Q18Q95O1O2Q35Q22Q5PQ1MQ35Q22Q3pQ1OQ58Q94Q2?Q5XQ1OQ94O1Q92O2O1O2S96O1Q18Q96O1O2Q58Q96Q19O2Q96n0100000020101S97O1S98Q18Q97O1O2Q57Q97Q2?Q5XQ98Q92O2O1O2Q97n0100000020101n0100000020101n0100000020101O3eQ5DeQ46Q5EQ5BQ46Q10Q2CQ10Q2EQ10Q2FQ10Q2HQ10Q2JQ10Q2LQ10Q2NQ10Q2PQ10Q2QQ10Q11Q17p,1Vp,1VO3S99Q10Q4DQ10Q4DQ2uO2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2Q10Q34Q10Q38Q10Q3;Q10Q3>Q10Q3AQ10Q3EQ10Q3IQ10Q3NQ10Q17Q10Q3OQ1Uf0Q19O2O2S9EQ3QpB1000pB1122S9FQ3cO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2Q46Q2CQ9Dp+02LQ46Q2EQ9Cp+02HQ46Q2FQ9Bp+02DQ46Q2HQ9Ap+02@Q46Q2JQ9@p+02<Q46Q2LQ9?p+028Q46Q2NQ9>p+024Q46Q2PQ9=p+020Q46Q2QQ9<p+01lQ46Q99Q9;Q4:Q17p,1VO2S9OQ46Q4DQ9:Q4PQ46Q4DQ2uQ4PQ46Q2UQ2tp+01\Q46Q2WQ2sp+01XQ46Q2YQ2rp+01TQ46Q2\Q2qp+01PQ46Q2^Q2pp+01LQ46Q2`Q2op+01HQ46Q2aQ2np+01DQ46Q2cQ2mp+01@Q46Q2eQ2lf{Q46Q2fQ2kfwQ46Q2gQ2jfsQ46Q2hQ2ifofnO4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q46Q34Q9NfjQ46Q38Q9MffQ46Q3;Q9LfbQ46Q3>Q9Kf^Q46Q3AQ9JfZQ46Q3EQ9IfVQ46Q3IQ9HfRQ46Q3NQ9GfNQ46Q9FQ3cQ17Q9Eg02PFQ3QQ4RQ4Qg02YCQ2eQ11Q17g02YjS9PQ2dp,2t2O1O1S9QQ9PQ2dp,2t1O1O1S9RO3S9Sg02ZHg02ZmS9TQ17Q11Q9TO1Q9PQ11Q17O1Q9TQ9Tg02[KQ11Q17Q9Pf1O1Q9Pf0O1O3Q11Q9Tf1f0O3g02[hf1f0O2O3i2@1ypB012@i2A1xpB012AQ2dp,2t2O1Q9QQ4:Q17Q9QO2Q2dp,2t1O1Q9RQ4:Q17Q9RO2O<f~O4Q9Sg02^6S9UQ2dp,2t2O1O1Q1LQ19Q9QO2Q9UQ2dp,2t1O1O1Q1LQ19Q9RO2g02^YQ1oQ1qO2S9VQ1UQ19Q1oO2Q1LQ19Q1qO2Q1UQ19Q1rO2pB1000pB1000S9WQ1LQ19Q1oO2S9Xg02ONS9Yg02_AQ1oQ1qf1O3pB0000i2B2HapB012BS9ZQ9XQ9YQ1LQ19Q1rO2pB1000pB112BS9[p-0Q17Q4SQ4TO1Q4UQ4TO1Q4zQ17Q4zQ17Q4zQ17Q4VQ17O1f1Q4zQ17Q4zQ17Q4zQ17Q4{Q17f1O2S9\f1Q4VQ17O1O4f1Q4VQ17O1O4f1Q4VQ17O1O4O4f1Q4VQ17O1O4f1Q4VQ17O1O4Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\g02mIS9]Q4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4^Q4_Q4}Q17Q1`Q1`Q1aQ1pO1O1O1O2S9^O4Q4`O7Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q9^g02nTS9_Q4^O4Q4`O7O7Q15Q4[O1Q4hQ4YQ17O1Q4ZQ4[Q4[Q4\f3O6S9`O8Q4aQ4bpB2126pB2127pB2128pB012<pB012;p-0Q17Q9Ef2pB1000pB112<pB112;f0Q4if8f7O3pB2129i2C7__sat15pB212Ci2D7__sat16pB212Di2E5cstr0pB212Ei2F4cstrpB212Fi2G6Xself0pB212GpB212:O2i2H2HipB012HpB0122Q46Q3UQ3bfFQ46Q3ZQ3afBQ46Q3]Q3`f>f=O4O4O4O4O4O4O4O4O4O4O4O4O4Q10Q10Q11Q17Q2BQ5CO1Q2BQ5:O1S9aO3Q10Q11Q17Q2DQ5CO1Q2DQ5:O1O3Q10Q11Q17Q1\Q5CO1Q1\Q5:O1O3Q10Q11Q17Q2GQ5CO1Q2GQ5:O1O3Q10Q11Q17Q2IQ5CO1Q2IQ5:O1S9bO3Q10Q11Q17Q2KQ5CO1Q2KQ5:O1O3Q10Q11Q17Q2MQ5CO1Q2MQ5:O1O3Q10Q11Q17Q2OQ5CO1Q2OQ5:O1O3Q10Q11Q17Q7GQ5AO3Q10Q11Q17Q7EQ5<O3Q10Q11Q17Q1MQ5CO1Q5=O3Q10Q11Q17Q8JQ5>O3Q10Q11Q12Q13O1Q14Q5CO1Q14Q5:O1O3Q10Q11Q17Q2VQ5CO1Q2VQ5:O1O3Q10Q11Q17Q2XQ5CO1Q2XQ5:O1O3Q10Q11Q2ZQ2[Q5CO1Q2[Q5:O1S9cO3Q10Q11Q2ZQ2]Q5CO1Q2]Q5:O1S9dO3Q10Q11Q17Q2_Q5CO1Q2_Q5:O1O3Q10Q11Q17Q1lQ5CO1Q1lQ5:O1O3Q10Q11Q17Q2bQ5CO1Q2bQ5:O1O3Q10Q11Q13Q2dQ5CO1Q2dQ5:O1O3Q10Q11Q17Q1=Q17Q8IO2Q5@O3Q10Q11Q17Q1=Q17Q1^Q5CO1S9eO2Q1=Q17Q1^Q5:O1S9fO2O3Q10Q11Q17Q1=Q17Q1dQ5CO1O2Q1=Q17Q1dQ5:O1O2O3Q11Q17Q1=Q17Q1iQ5CO1S9gO2Q1=Q17Q1iQ5:O1S9hO2O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q10Q11Q17Q9bQ19O3Q11Q17Q33Q5CO1Q33Q5:O1O3pB1000Q10Q11Q35Q36Q9aO1Q37O3Q11Q17Q1nQ5CO1Q1nQ5:O1O3pB1000Q10Q11Q35Q39Q9aO1Q37O3Q11Q17Q3:Q5CO1Q3:Q5:O1O3pB1000Q10Q11Q35Q3<Q9aO1Q37O3Q11Q17Q3=Q5CO1Q3=Q5:O1O3pB1000Q10Q11Q35Q3?Q9aO1Q37O3Q11Q17Q3@Q5CO1Q3@Q5:O1S9iO3pB1000Q10Q11Q35Q3BQ9aO1Q37O3S9jQ11Q17Q3DQ5CO1Q3DQ5:O1S9kO3pB1000Q10Q11Q17Q9aQ3FO3S9lQ11Q17Q3HQ5CO1Q3HQ5:O1O3pB1000Q10Q11Q35Q3JQ9aO1Q37O3Q10Q11Q17Q3KQ5CO1Q3KQ5:O1O3Q10Q11Q17Q3LQ5CO1Q3LQ5:O1O3Q11Q17Q3MQ5CO1Q3MQ5:O1S9mO3O2O2pB1000Q10Q17Q10Q3OQ1Uf0Q5=O2O2Q11Q17Q3PQ17Q8If1O3Q3PQ17Q5?f1O3O3pB1000pB1122Q10Q9lQ17Q10Q3OQ1Uf0Q9mO2O2S9nQ11Q17Q3PQ17Q9eQ3TO3Q3PQ17Q9fQ3TO3O3pB1000pB1123pB1000Q10Q11Q17Q9aQ3VO3S9oQ17Q3XQ3YQ9nO2Q11Q17Q3PQ17Q9ef1O3Q3PQ17Q9ff1O3O3pB1000pB1122pB1000Q10Q9oQ3[Q9hQ9gQ3\Q9cQ9iO5pB1000Q9jQ10Q3[Q9hQ9gQ3^Q9cQ9iO5Q3[Q9hQ9gQ3_Q9dQ9kO5O2pB1000O2O2O2O2O2O2O2O2O2O2O2O2O2S9peQ9peQ5EeQ46Q99Q10Q4@Q10Q4?Q10Q29Q4ApB1000S9qQ10Q4AQ4DpB1000S9rQ3~O2S9sO2S9tO2S9uO2Q9OQ46Q4@Q9uQ46Q4?Q2:Q4RQ4QQ9VQ9WQ9ZQ9[Q4ci2I6__sat2pB212Ii2J6__sat3pB212JpB212:S9vQ4RQ4QQ9VQ9WQ9ZQ9[p-0Q17Q4SQ4TO1Q4UQ4TO1Q9\Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9]Q4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4^Q4_Q51O4Q4`O7S9wQ9`O7S9xQ15Q4[O1Q9wO8Q4aQ4bpB2126pB2127pB2128pB012<pB012;S9yp-0Q17Q10Q3Of1O2Q1LQ19f1O2S9zpB1000pB112<pB112;S9{f0Q1Up,1VQ1rO2S9|p,1Vp+02WO3pB2129pB212IpB212JpB212:S9}O4Q46Q4?Q9tQ9vQ46Q9qQ9sQ29Q4RQ4QQ9VQ9WQ9ZQ9[p-0Q17Q4SQ4TO1Q4UQ4TO1Q9\Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4fQ4YQ17O1Q4ZQ4[Q4[Q4\Q53O6S9~Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9xQ15Q4[O1Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4^Q9_Q51O4Q4`O7O8O8Q4aQ4bpB2126pB2127pB2128pB012<pB012;p-0Q17Q4CQ4ipB1000Q10Q9zf2O2Q1UQ19f2O2pB1000pB1000pB112<pB112;f0Q9|p,1Vf4p+02XO4pB2129pB212IpB212JpB212:pB0000Q46Q9rQ3~Q4AQ4PpB0000Q46Q3{Q3}Q4RQ4QQ9VQ9WQ9ZQ9[Q17Q17Q4jQ4TQ4kQ4wQ4xO2Q4SQ4TO1O3Q4UQ4TO1Q4|Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q52Q15Q4[O1Q52O8Q4aQ4bpB2126pB2127pB2128pB012<pB012=Q17Q17Q11Q17f0f1O3Q54pB1000pB112<pB112=f0p,1VQ1?p+02YO3pB2129pB212IpB212JpB212:Q46Q3|Q2:Q56Q9}O4O4O4O4O4O4O4Q5BeO4O4O4O4O4pB012>f0O1i2K1ri2L1ei2M1nn10212?12K01021112L1112MpB212?pB212Ki2N3WN0pB012Ni2O3WH0pB012Of1f0O2n2001000010121000000i2P1apB212Pi2Q2Z0pB012Qf0O1Q1JQ3sQ22Q2;p,2t1Q3sQ22Q45p,2t2Q46Q3tQ49Q4;Q46Q47Q48Q4<Q46Q2AQ44p,2HQp+039f0O1Q3up+02jf1O1Q1Wp+02gf2O1Q1ZQ46Q3uQ43Q4RQ4QQ9VQ9WQ9ZQ9[p-0Q17Q17Q17Q4jQ4TQ4kQ4lQ17Q4mQ17Q4nQ4oQ17Q4pQ4rO1S:0O2S:1O3Q4vO3Q4xO2S:2Q4jQ4TQ:2Q4SQ4TO1O3O3Q4UQ4TO1Q4zQ17Q4zQ17Q4{Q17f3O2S:3f2Q4VQ17O1O4f1Q4VQ17O1O4Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9]Q4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4}Q17Q1fO2S:4Q9_Q51O4Q4`O7Q4hQ4YQ17O1Q4ZQ4[Q4[Q4\f5O6S:5O7Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q52Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9~Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4^Q4_Q:4O4Q4`O7Q15Q4[O1Q52O8S:6O8O8O8Q4aQ4bpB2126pB2127pB2128pB012<pB012=i2R4__x3pB012RpB012;p-0Q17Q17Q17Q10Q1Uf2f0O2f3O2Q54Q55Q4ipB1000Q1LQ19f5O2S:7Q11Q17f4f5O3pB1000S:8pB1000pB1000pB1000pB112<pB112=pB112RpB112;f0Q1VQ1Op,2t1O1p,1VQ18p,2t1O1f5f6f7p+038O8pB2129i2S6__sat9pB212Si2T7__sat10pB212TpB212:Q46Q3wQ42Q46Q1NQ3vQ4RQ4QQ9VQ9WQ9ZQ9[Q17Q4SQ4TO1Q4UQ4TO1Q9\Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9wQ15Q4[O1Q9wO8Q4aQ4bpB2126pB2127pB2128pB012<S:9Q17Q3OQ9zpB1000pB112<S::f0Q1Mp,2t1O1p+03<O2pB2129pB212SpB212TpB212:Q4RQ4QQ9VQ9WQ9ZQ9[Q17Q17Q17Q17Q4jQ4TQ4kQ4lQ17Q4oQ17Q4pQ:0O1S:;O2S:<Q4lQ17Q:1Q4vO3O3Q4xO2S:=Q4jQ4TQ:=Q4SQ4TO1O3O3S:>Q4UQ4TO1Q4zQ17Q4zQ17Q4VQ17O1f2Q4{Q17f4O2S:?O4f1Q:3O4Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9]Q4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4}Q17Q1aQ1BO1O2S:@Q9_Q4}Q17Q1`Q1aQ1BO1O1O2S:AO4Q4`O7Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q51Q4_Q:AO4Q4`O7O7Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q:AQ4gQ4~O4Q4`O7S:BQ15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4fQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q:AQ4gQ4^O4Q4`O7O6S:CQ15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4^Q4_Q:@O4Q4`O7Q15Q4[O1Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q51Q4_Q4~O4Q4`O7O8O8O8O8Q4aQ4bpB2126pB2127pB2128pB012<pB012=pB012Ri2U4__x4pB012UQ17Q17Q17Q17Q10Q1Uf2f3O2S:DQ1Lf0f3O2O2Q11Q17f4f2O3Q11Q17f5Q19O3Q4ipB1000S:EQ:7Q1Lf4f5O2pB1000pB1000pB1000pB1000pB112<pB112=pB112RpB112Uf0Q18p,2t1O1Q1Op,2t1O1p,1VQ1Mp,2t1O1f5f6f7p+038O8pB2129pB212SpB212TpB212:O4Q46Q1PQ41Q4RQ4QQ9VQ9WQ9ZQ9[Q:9Q::f0Q1Op,2t1O1p+038O2pB2129pB212SpB212TpB212:Q46Q3xQ40Q29Q4RQ4QQ9VQ9WQ9ZQ9[p-0p-0Q17Q17Q17Q:>Q4UQ4TO1Q4zQ17Q4zQ17Q4VQ17O1f2Q:3O4f1Q4VQ17O1O4Q4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4fQ4YQ17O1Q4ZQ4[Q4[Q4\Q50O6Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9]Q4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q51Q9_Q:AO4Q4`O7S:FQ:5O7Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q:BQ15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q:CQ15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9]Q4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4^Q4_Q4~O4Q4`O7S:GQ4hQ4YQ17O1Q4ZQ4[Q4[Q4\f6O6S:HO7Q15Q4[O1Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q51Q9_Q4~O4Q4`O7O8O8O8O8O8Q4aQ4bpB2126pB2127pB2128pB012<pB012=pB012RpB012;i2V4__p2pB012Vp-0p-0Q17Q17Q17Q4BQ4ipB1000Q10Q1Uf1f3O2f4O2Q11Q17f4f3O3Q:EQ10Q:7f8O2Q1Uf5f6O2pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112RpB112;pB112Vf0Q9|Q1VQ18p,2t1O1p,1VQ1Op,2t1O1f4f6f7f8p+02RO:pB2129pB212SpB212TpB212:pB0000Q46Q3zQ3~Q3yQ4RQ4QQ9VQ9WQ9ZQ9[p-0Q17Q17Q17Q17Q4jQ4TQ4kQ4lQ17Q4oQ17Q4pQ4pQ4pQ:;O1S:IO1S:JO1O2Q4lQ17Q4oQ17Q:JO2S:KQ4mQ17Q4nQ:<O3O3O3Q4xO2Q4jQ4TQ4kQ4lQ17Q:KQ4lQ17Q4oQ17Q:IO2S:LQ4vO3O3Q4xO2Q4jQ4TQ4kQ4lQ17Q:LQ4lQ17Q:1Q4yO3O3Q4xO2Q4jQ4TQ4kQ4lQ17Q:LQ4lQ17Q:1Q4sO3O3Q4xO2Q4jQ4TQ4kQ4lQ17Q4mQ17Q4nQ:KO3Q4vO3Q4xO2S:MQ4jQ4TQ:MQ4SQ4TO1O3O3O3O3O3O3Q4UQ4TO1Q4zQ17Q4zQ17Q:3f2Q:?O4f1Q4VQ17O1O4S:NQ4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4~Q9_Q:4O4Q4`O7Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q4~Q9_Q:AO4Q4`O7Q15Q4[O1Q52O8Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9]Q4YQ17O1Q4ZQ4[Q4[Q4\Q:FQ:HO7Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q:AQ4gQ:4O4Q4`O7Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q:CQ15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9wQ15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q:GQ15Q4[O1Q52O8O8O8O8O8O8O8Q4aQ4bpB2126pB2127pB2128pB012<pB012=pB012RpB012UpB012;p-0Q17Q17Q17Q17Q1Uf1f2O2Q1Uf2f4O2Q11Q17f2f3O3S:OpB1000Q10Q1Uf2f5O2f6O2Q11Q17f6f5O3Q11Q17f7Q19O3Q4ipB1000Q:7Q1LQ19f7O2Q11Q17f7f8O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112RpB112UpB112;f0Q1VQ18p,2t1O1p,1VQ1Mp,2t1O1Q1Op,2t1O1f4f5f6f7f8p+039p+03=O<pB2129pB212SpB212TpB212:pB0000Q46Q3{Q3}Q4RQ4QQ9VQ9WQ9ZQ9[p-0Q17Q17Q17Q17Q4jQ4TQ4kQ4lQ17Q4tQ4vO3Q4xO2S:PQ4jQ4TQ:PQ4SQ4TO1O3O3Q4UQ4TO1Q:NQ4WQ17O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q9]Q4YQ17O1Q4ZQ4[Q4[Q4\Q4XQ4YQ17O1Q4ZQ4[Q4[Q4\Q4]Q17Q:4Q9_Q:AO4Q4`O7Q:HO7Q15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q:CQ15Q4[O1Q4eQ4YQ17O1Q4ZQ4[Q4[Q4\Q52Q15Q4[O1Q:6O8O8O8Q4aQ4bpB2126pB2127pB2128pB012<pB012=pB012RpB012UpB012;p-0Q17Q17Q17Q17Q10Q:Df4O2Q11Q17f4Q19O3Q4ipB1000Q:OQ:8pB1000pB1000pB1000pB112<pB112=pB112RpB112UpB112;f0Q1VQ18p,2t1O1Q1Op,2t1O1p,1VQ1?f5f7p+02Sp+038O9pB2129pB212SpB212TpB212:Q46Q3|Q2:Q56Q4RQ4QQ9VQ9WQ9ZQ9[Q9yQ9{f0Q9|p,1Vp+02QO3pB2129pB212SpB212TpB212:O4O4O4O4O4O4O4i2W2F8pB212Wi2X2F7pB212Xi2Y2F3pB212YO4O4O4O4O4pB012Qf0O1n10212?12K01021112L1112MpB212?pB212Ki2Z5XtblspB012Zi2[5XctblpB012[f1f0O2n2001000010121000000i2\1HpB012\i2]6Xlens2pB012]f1f0O2n2011000010121000000pB012\i2^6Xlens1pB012^f1f0O2n2011000010121000000pB012\i2_4XwinpB012_f1f0O2n2011000010121000000pB012\i2`5XnlenpB012`f1f0O2n2011000010121000000pB012\i2a6XncodepB012af1f0O2n2011000010121000000pB012\i2b9XdistbitspB012bf1f0O2n2011000010121000000pB012\i2c8XlenbitspB012cf1f0O2n2011000010121000000pB012\i2d6XextrapB012df1f0O2n2011000010121000000pB012\i2e7XoffsetpB012ef1f0O2n2011000010121000000pB012\i2f7XlengthpB012ff1f0O2n2011000010121000000pB012\i2g6XcheckpB012gf1f0O2n2011000010121000000pB012\i2h7XLcodespB012hi2i6XLworkpB012if1f0O2n2001000010121000000pB012\i2j6XLlenspB012jf1f0O2n2001000010121000000pB012\i2k5XLwinpB012kf1f0O2n2001000010121000000pB012\i2l5XselfpB012lf1f0O2n2011000010121000000pB012\i2m5XbackpB012mf1f0O2n2011000010121000000pB012\i2n5XsanepB012nf1f0O2n2011000010121000000pB012\i2o5XnextpB012of1f0O2n2011000010121000000pB012\i2p9XdistcodepB012pf1f0O2n2011000010121000000pB012\i2q8XlencodepB012qf1f0O2n2011000010121000000pB012\i2r5XbitspB012rf1f0O2n2011000010121000000pB012\i2s5XholdpB012sf1f0O2n2011000010121000000pB012\i2t5XwblkpB012tf1f0O2n2011000010121000000pB012\i2u6XwnextpB012uf1f0O2n2011000010121000000pB012\i2v6XwhavepB012vf1f0O2n2011000010121000000pB012\i2w6XwsizepB012wf1f0O2n2011000010121000000pB012\i2x6XwbitspB012xf1f0O2n2011000010121000000pB012\i2y5XheadpB012yf1f0O2n2011000010121000000pB012\i2z6XtotalpB012zf1f0O2n2011000010121000000pB012\i2{5XdmaxpB012{f1f0O2n2011000010121000000pB012\i2|6XflagspB012|f1f0O2n2011000010121000000pB012\i2}9XhavedictpB012}f1f0O2n2011000010121000000pB012\i2~5XwrappB012~f1f0O2n2011000010121000000pB012\i305XlastpB0130f1f0O2n2011000010121000000pB012\i315XmodepB0131f1f0O2n2011000010121000000pB012\f1f0O2n2111000010121000000i322XQpB2132i332VRpB2133Q2<ei342WBpB0134i352WLpB0135f1f0O2n2001000010121000000pB212Pi363C14pB0136i373C13pB0137f1f0O2n2001000010121000000pB012\i383C12pB0138f1f0O2n2001000010121000000pB012\i393C11pB0139f1f0O2n2011000010121000000pB012\i3:3C10pB013:f1f0O2n2011000010121000000pB012\i3;2C9pB013;f1f0O2n2011000010121000000pB012\i3<2C8pB013<f1f0O2n2011000010121000000pB012\i3=2C7pB013=f1f0O2n2011000010121000000pB012\i3>2C6pB013>f1f0O2n2011000010121000000pB012\i3?2C5pB013?f1f0O2n2011000010121000000pB012\i3@2C4pB013@f1f0O2n2011000010121000000pB012\i3A2C3pB013Af1f0O2n2011000010121000000pB012\i3B2C2pB013Bf1f0O2n2011000010121000000pB012\i3C2C1pB013Cf1f0O2n2011000010121000000pB212\o").
Qed.

  Lemma updw_core_cong : IEQ (updw_core t1 src e copy) (updw_core t2 src e copy).
  Proof.
    destruct sA_cong as (u1 & u2 & -> & -> & HQu & W1 & W2 & W3 & W4 & W5 & L1 & WBu & VP).
    pose proof (wrap32_range (Z.shiftl 1 (is_wbits t1))) as VR. fold V in VR.
    clear HQ HC Hb. ieq_facts HQu.
    Ltac nz W1 := sacc;
      repeat match goal with X : ?f ?b = ?f ?a |- context [?f ?b] => lazymatch f with is_window => fail | _ => rewrite !X end end;
      rewrite ?W1.
    unfold updw_core, sA. nz W1. unfold shl32. rewrite ?WBu. fold V.
    destruct (Z.eqb_spec V 0) as [V0|V0].
    { 
      nz W1. rewrite V0. rewrite (proj2 (Z.leb_le 0 copy) Hcopy). ieq_xfer; try (rewrite !arr_len_blit; exact XLwin).
      intros i Hi. exfalso. lia. }
    nz W1.
    rewrite (wrap32_id (V - is_wnext u1)) by lia.
    destruct (Z.leb_spec V copy) as [LE|GT]; nz W1.
    - ieq_xfer.
      + rewrite !arr_len_blit. exact XLwin.
      + intros i Hi. apply blit_agree; [exact XLwin|]. right. rewrite L1. lia.
    - set (dist := if copy <? V - is_wnext u1 then copy else V - is_wnext u1).
      assert (Hd : 0 <= dist <= copy /\ dist <= V - is_wnext u1 /\ (dist = copy \/ dist = V - is_wnext u1))
        by (subst dist; destruct (Z.ltb_spec copy (V - is_wnext u1)); lia).
      rewrite (wrap32_id (copy - dist)) by lia.
      destruct (Z.eqb_spec (copy - dist) 0) as [CD|CD]; cbn [negb]; nz W1.
      + rewrite (wrap32_id (is_wnext u1 + dist)) by lia.
        assert (AG : forall i, 0 <= i < (if is_whave u1 <? V then is_whave u1 + dist else is_whave u1) ->
                  arr_get (arr_blit (is_window u2) (is_wnext u1) src (e - copy) dist) i = arr_get (arr_blit (is_window u1) (is_wnext u1) src (e - copy) dist) i).
        { intros i Hi. apply blit_agree; [exact XLwin|]. rewrite L1.
          destruct (Z_lt_le_dec i (is_wnext u1)) as [A|A]; [left; apply Xwin|].
          - destruct (Z.ltb_spec (is_whave u1) V); [pose proof (W5 ltac:(lia)); lia|lia].
          - destruct (Z_lt_le_dec i (is_wnext u1 + dist)) as [B|B]; [right; lia|left; apply Xwin].
            destruct (Z.ltb_spec (is_whave u1) V); [pose proof (W5 ltac:(lia)); lia|lia]. }
        destruct (Z.eqb_spec (is_wnext u1 + dist) V) as [EV|EV]; nz W1;
          (destruct (Z.ltb_spec (is_whave u1) V) as [WH|WH]; nz W1); rewrite ?(wrap32_id (is_whave u1 + dist)) by lia;
          ieq_xfer; try (rewrite !arr_len_blit; exact XLwin); intros i Hi; apply AG;
          first [rewrite (proj2 (Z.ltb_lt _ _) WH); exact Hi | rewrite (proj2 (Z.ltb_ge _ _) WH); exact Hi].
      + ieq_xfer.
        * rewrite !arr_len_blit. exact XLwin.
        * intros i Hi. apply blit_agree; [rewrite !arr_len_blit; exact XLwin|]. rewrite arr_len_blit, L1.
          destruct (Z_lt_le_dec i (copy - dist)) as [A|A]; [right; lia|left].
          apply blit_agree; [exact XLwin|]. rewrite L1.
          destruct (Z_lt_le_dec i (is_wnext u1)) as [B|B]; [left; apply Xwin|right; lia].
          destruct (Z_lt_le_dec (is_whave u1) V); [pose proof (W5 ltac:(lia)); lia|lia].
  Qed.
End UpdW.





Definition UWS (s : inflate_state) : Prop :=
  is_wrap s = 5 /\ gzb (is_mode s) = false
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = MEM))).

Lemma UW_UWS : forall s c r, UW s c r -> UWS s.
Proof.
  intros s c r (W & G & [F|(F & M & _)]); (split; [exact W|]); (split; [exact G|]); [left; exact F|right].
  split; [exact F|]. destruct M as [M|M]; [left; exact M|right; left; exact M].
Qed.
Lemma UWS_UW : forall s c r, UWS s -> is_mode s <> MEM -> ir_put r = 0 -> ir_out r = arr_len (ic_outbuf c) -> UW s c r.
Proof.
  intros s c r (W & G & [F|[F M]]) NM Hp Ho; (split; [exact W|]); (split; [exact G|]); [left; exact F|right].
  split; [exact F|]. split; [|exact (conj Hp Ho)]. destruct M as [M|[M|M]]; [left; exact M|right; exact M|exfalso; exact (NM M)].
Qed.






Lemma lv_fin_cong : forall flush t1 t2 c r,
  IEQ t1 t2 -> UW t1 c r -> REGS c r ->
  snd (lv_fin flush t1 (c_rest c r) r) = snd (lv_fin flush t2 (c_rest c r) r)
  /\ IEQ (fst (lv_fin flush t1 (c_rest c r) r)) (fst (lv_fin flush t2 (c_rest c r) r))
  /\ UWS (fst (lv_fin flush t1 (c_rest c r) r)).
Proof.
  intros flush t1 t2 c r HQ HU HR. ieq_facts HQ.
  pose proof HR as (RN & RH & RNH & RP & RL & RPL & _).
  assert (OUT0 : is_flags t1 <> 0 -> wrap32 (ir_out r - ic_avail_out (c_rest c r)) = 0).
  { intros F. destruct HU as (_ & _ & [F0|(_ & _ & P0 & O0)]); [exfalso; exact (F F0)|].
    unfold c_rest. sacc. rewrite O0, <- RPL, P0. replace (0 + ir_left r - ir_left r) with 0 by lia. reflexivity. }
  unfold lv_fin, dt_model, UPDATE_CHECK_bytes. cbv zeta.
  sacc; rewrite ?Xwrap, ?Xtotal, ?Xflags, ?Xbits, ?Xlast, ?Xmode.
  destruct (Z.eqb_spec (is_flags t1) 0) as [F0|F0]; cbn [negb].
  - rewrite (Xcheck F0).
    match goal with |- context [if ?cnd then _ else _] => destruct cnd eqn:C end; sacc; rewrite ?Xwrap, ?Xtotal, ?Xflags, ?Xbits, ?Xlast, ?Xmode.
    + split; [reflexivity|]. split; [ieq_xfer|]. apply (UW_UWS _ c r). destruct HU as (A1 & A2 & A3). sacc. exact (conj A1 (conj A2 A3)).
    + split; [reflexivity|]. split; [ieq_xfer|]. apply (UW_UWS _ c r). destruct HU as (A1 & A2 & A3). sacc. exact (conj A1 (conj A2 A3)).
  - rewrite (OUT0 F0). rewrite Z.eqb_refl. cbn [negb]. rewrite !Bool.andb_false_r. sacc; rewrite ?Xwrap, ?Xtotal, ?Xflags, ?Xbits, ?Xlast, ?Xmode.
    split; [reflexivity|]. split; [ieq_xfer|]. apply (UW_UWS _ c r). destruct HU as (A1 & A2 & A3). sacc. exact (conj A1 (conj A2 A3)).
Qed.






Definition ZC (zc : ZCall) : Prop :=
  0 <= zc_avail_out zc < 2 ^ 32 /\ zlength (zc_input zc) < 2 ^ 32 /\ bytes_ok (zc_input zc).

Lemma WINV_entry' : forall st zc,
  INV st -> ZC zc ->
  WINV (W0 st zc) /\ PHI (W0 st zc) < 64 * (ic_avail_in (w_c (W0 st zc)) + ic_avail_out (w_c (W0 st zc)) + 64).
Proof.
  intros st zc (HC & HBs & HM) (Hao & Hlen & Hby).
  pose proof (zlength_nonneg (zc_input zc)) as LN. destruct HBs as [B1 B2].
  assert (HR : REGS (icall_of_zcall zc) (mkIR 0 (zlength (zc_input zc)) 0 (zc_avail_out zc) (is_hold st) (is_bits st) (zlength (zc_input zc)) (zc_avail_out zc) Z_OK)).
  { unfold REGS, HB, icall_of_zcall. cbn [ic_input ic_outbuf ir_next ir_have ir_put ir_left ir_hold ir_bits].
    rewrite arr_len_of_list. unfold arr_make. rewrite arr_len_init.
    repeat (split; [first [lia | intros i; apply arr_get_of_list_byte; exact Hby] |]). lia. }
  unfold W0, s_entry. destruct (Z.eqb_spec (is_mode st) TYPE) as [ET|ET].
  - split.
    + unfold WINV. cbn [w_s w_c w_r]. sacc. split; [core_keep HC; apply CORE_length; exact HC|]. split; [exact HR|].
      rewrite ET in HM. split; [revert HM; mred; intros HM; split; [common_keep (proj1 HM) | exact (proj2 HM)]|].
      split; [mred; unfold icall_of_zcall; cbn [ic_outbuf]; unfold arr_make; rewrite arr_len_init; reflexivity|].
      intros _; reflexivity.
    + unfold PHI. cbn [w_s w_c w_r]. sacc. unfold icall_of_zcall. cbn [ic_avail_in ic_avail_out]. mred. lia.
  - split.
    + unfold WINV. cbn [w_s w_c w_r]. cbn [ir_hold ir_bits ir_out ir_put]. split; [exact HC|]. split; [exact HR|]. split; [exact HM|].
      split; [|intros _; reflexivity].
      unfold WF. destruct ((is_mode st =? LENGTH) || (is_mode st =? DONE) || (is_mode st =? BAD)); [exact I|].
      unfold icall_of_zcall. cbn [ic_outbuf]. unfold arr_make. rewrite arr_len_init.
      destruct ((is_mode st =? HEAD) || (is_mode st =? FLAGS)); [split|]; reflexivity.
    + unfold PHI. cbn [w_s w_c w_r]. cbn [ir_have ir_bits ir_left]. unfold icall_of_zcall. cbn [ic_avail_in ic_avail_out].
      pose proof (rank_range (is_mode st)). lia.
Qed.


Lemma inf_loop_MEM : forall flush w,
  is_mode (w_s w) = MEM -> 0 <= ic_avail_in (w_c w) -> 0 <= ic_avail_out (w_c w) ->
  inf_loop ivar_ref flush w = (SRet Z_MEM_ERROR, w).
Proof.
  intros flush [s c r] E Hai Hao. cbn [w_s w_c] in E, Hai, Hao. unfold inf_loop. cbn [w_c].
  rewrite iterZ_step by lia. unfold dispatch at 1. unfold abind at 1. rewrite gs_eq. cbn [w_s]. cbv zeta. rewrite E.
  mred. reflexivity.
Qed.


Lemma W0_WMID : forall s1 s2 zc, IEQ s1 s2 -> UWS s1 -> is_mode s1 <> MEM -> 0 <= zc_avail_out zc ->
  WMID (W0 s1 zc) (W0 s2 zc).
Proof.
  intros s1 s2 zc HQ HUS NM Hao. ieq_facts HQ. unfold W0, s_entry. rewrite Xmode, Xhold, Xbits.
  apply WMID_mk.
  - destruct (Z.eqb_spec (is_mode s1) TYPE) as [ET|ET]; [|exact HQ].
    unfold IEQ; cbv zeta; sacc. live_red. cbn [tbl_eq].
    repeat match goal with |- _ /\ _ => split end; first [assumption | reflexivity | (intros X; discriminate X) | idtac].
  - apply UWS_UW.
    + destruct HUS as (A1 & A2 & A3). destruct (Z.eqb_spec (is_mode s1) TYPE) as [ET|ET]; [|exact (conj A1 (conj A2 A3))].
      split; [sacc; exact A1|]. split; [reflexivity|]. sacc. destruct A3 as [F|(F & M)]; [left; exact F|exfalso].
      rewrite ET in M. destruct M as [M|[M|M]]; discriminate M.
    + destruct (Z.eqb_spec (is_mode s1) TYPE) as [ET|ET]; sacc; [intros X; discriminate X|exact NM].
    + reflexivity.
    + cbn [ir_out icall_of_zcall ic_outbuf]. unfold arr_make. rewrite arr_len_init. reflexivity.
Qed.

Section TwoHooks.
  Context {St : Type}.
  Variable H1 : zhooks St.
Variable H2 : zhooks St.
  Hypothesis HZ : forall a b, srel (fun r1 r2 => option_map fst r1 = option_map fst r2) (zalloc H1 a b) (zalloc H2 a b).
  Hypothesis HF : forall b, srel eq (zfree H1 b) (zfree H2 b).

  
  Definition UWO (s1 : inflate_state) (o1 o2 : option inflate_state) : Prop :=
    match o1, o2 with
    | None, None => True
    | Some t1, Some t2 => IEQ t1 t2 /\ is_mode t1 = is_mode s1 /\ is_wrap t1 = is_wrap s1 /\ is_flags t1 = is_flags s1
    | _, _ => False
    end.

  Lemma updw_core_mwf : forall s src e copy,
    is_mode (updw_core s src e copy) = is_mode s /\ is_wrap (updw_core s src e copy) = is_wrap s /\ is_flags (updw_core s src e copy) = is_flags s.
  Proof.
    intros. pose proof (updw_core_fields s src e copy) as F. cbv zeta in F. destruct F as (F1 & F2 & F3 & _).
    exact (conj F1 (conj F2 F3)).
  Qed.

  Lemma updatewindow_cong : forall s1 s2 src e copy,
    CORE s1 -> is_wbits s1 <> 0 -> IEQ s1 s2 -> 0 <= copy ->
    srel (UWO s1) (updatewindow H1 s1 src e copy) (updatewindow H2 s2 src e copy).
  Proof.
    intros s1 s2 src e copy HC Hwb HQ Hcopy. ieq_facts HQ.
    rewrite !updatewindow_unfold. rewrite Xwblk, Xwbits.
    pose proof HC as (C1 & C2 & _).
    destruct (is_window_blk s1) as [b|] eqn:EB.
    - eapply (srel_bind (fun o1 o2 => o1 = Some s1 /\ o2 = Some s2)).
      + apply srel_ret. split; reflexivity.
      + intros o1 o2 [-> ->]. rewrite !updw_body_eq. apply srel_ret. cbn [UWO]. split; [|apply updw_core_mwf].
        apply updw_core_cong; [exact HC | rewrite EB; intros X; discriminate X | exact HQ | exact Hcopy].
    - eapply (srel_bind (fun o1 o2 => match o1, o2 with
                                       | None, None => True
                                       | Some t1, Some t2 => IEQ t1 t2 /\ CORE t1 /\ is_window_blk t1 <> None /\ is_wbits t1 = is_wbits s1
                                                             /\ (is_mode t1 = is_mode s1 /\ is_wrap t1 = is_wrap s1 /\ is_flags t1 = is_flags s1)
                                       | _, _ => False end)).
      + eapply srel_bind; [apply HZ|]. intros r1 r2 Er.
        destruct r1 as [[b1 g1]|]; destruct r2 as [[b2 g2]|]; cbn [option_map fst] in Er; try discriminate Er.
        * injection Er; intros <-. apply srel_ret. split; [|split; [apply CORE_fresh_window; [exact HC|first [exact EB|reflexivity]|exact Hwb]|split; [sacc; intros X; discriminate X|split; [reflexivity|sacc; repeat split; reflexivity]]]].
          pose proof (C1 ltac:(first [exact EB|reflexivity])) as Z0. pose proof HC as (_ & _ & _ & _ & _ & C6 & _). destruct (C6 Z0) as [WH0 _].
          ieq_xfer; unfold iarr_u8_of; rewrite ?arr_len_init; try reflexivity.
          intros i Hi. exfalso. rewrite WH0 in Hi. lia.
        * apply srel_ret. exact I.
      + intros o1 o2 Ho. destruct o1 as [u1|]; destruct o2 as [u2|]; try contradiction; [|apply srel_ret; exact I].
        destruct Ho as (HQ' & HC' & Hb' & Hwb' & (M1 & M2 & M3)). rewrite !updw_body_eq. apply srel_ret. cbn [UWO]. rewrite <- M1, <- M2, <- M3. split; [|apply updw_core_mwf].
        apply updw_core_cong; [exact HC' | exact Hb' | exact HQ' | exact Hcopy].
  Qed.

  
  Definition IRES (p1 p2 : inflate_state * ZRet) : Prop :=
    snd p1 = snd p2 /\ IEQ (fst p1) (fst p2) /\ UWS (fst p1).

  Lemma IEQ_MEM : forall a b, IEQ a b -> IEQ (iset_mode a MEM) (iset_mode b MEM).
  Proof.
    intros a b HQ. ieq_facts HQ. unfold IEQ; cbv zeta; sacc. live_red. cbn [tbl_eq].
    repeat match goal with |- _ /\ _ => split end; first [assumption | reflexivity | (intros X; discriminate X) | idtac].
  Qed.
  Lemma UWS_MEM : forall a, UWS a -> UWS (iset_mode a MEM).
  Proof.
    intros a (A1 & A2 & A3). unfold UWS. sacc. split; [exact A1|]. split; [reflexivity|].
    destruct A3 as [F|(F & _)]; [left; exact F|right]. split; [exact F|]. right; right; reflexivity.
  Qed.

  Lemma inf_leave_cong : forall flush s1 s2 c r,
    WINV (mkW s1 c r) -> IEQ s1 s2 -> UW s1 c r ->
    srel IRES (inf_leave H1 flush (mkW s1 c r)) (inf_leave H2 flush (mkW s2 c r)).
  Proof.
    intros flush s1 s2 c r HW HQ HU. ieq_facts HQ.
    unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (HC & HR & HMF & HWF & HWB).
    pose proof HR as (RN & RH & RNH & RP & RL & RPL & HBr & RIN & RNI & RNO).
    pose proof HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & _).
    intros g. rewrite !(inf_leave_eq _). revert g.
    match goal with |- forall g, mrel _ (?m1 g) (?m2 g) => change (srel IRES m1 m2) end.
    assert (EQc : lv_cond flush (s_rest s2 r) (c_rest c r) r = lv_cond flush (s_rest s1 r) (c_rest c r) r)
      by (unfold lv_cond, s_rest; sacc; rewrite Xwsize, Xmode; reflexivity).
    rewrite EQc.
    assert (HQr : IEQ (s_rest s1 r) (s_rest s2 r)) by (unfold s_rest; ieq_xfer).
    assert (HUr : UW (s_rest s1 r) c r) by (unfold s_rest; destruct HU as (A1 & A2 & A3); split; [sacc; exact A1|]; split; [sacc; exact A2|sacc; exact A3]).
    assert (HCr : CORE (s_rest s1 r)) by (unfold s_rest; core_keep HC; apply CORE_length; exact HC).
    destruct (lv_cond flush (s_rest s1 r) (c_rest c r) r) eqn:LC.
    - 
      assert (WB : is_wbits s1 <> 0).
      { intros W. destruct (C9 W) as [N _]. pose proof (C1 N) as Z0. pose proof (HWB W) as P0.
        assert (NLD : is_mode s1 <> LENGTH /\ is_mode s1 <> DONE).
        { split; intros E; rewrite E in HMF; revert HMF; mred; intros [X _]; exact (X W). }
        unfold WF in HWF.
        revert LC. unfold lv_cond, s_rest, c_rest. sacc. rewrite Z0, Z.eqb_refl. change (negb true) with false. rewrite Bool.orb_false_l.
        destruct (Z.eqb_spec (is_mode s1) BAD) as [EB'|NB].
        - rewrite EB' in *. replace (BAD <? BAD) with false by reflexivity. rewrite Bool.andb_false_r. cbn [andb]. intros X; discriminate X.
        - assert (EO : ir_out r = ir_left r).
          { destruct NLD as [N1 N2]. rewrite (proj2 (Z.eqb_neq _ _) N1), (proj2 (Z.eqb_neq _ _) N2) in HWF. cbn [orb] in HWF.
            destruct ((is_mode s1 =? HEAD) || (is_mode s1 =? FLAGS)); [destruct HWF as [E1 _]|rename HWF into E1]; rewrite E1, <- RPL, P0; lia. }
          rewrite EO. replace (ir_left r - ir_left r) with 0 by lia. change (wrap32 0 =? 0) with true. cbn [negb andb]. intros X; discriminate X. }
      eapply srel_bind.
      { apply updatewindow_cong; [exact HCr | unfold s_rest; sacc; exact WB | exact HQr | pose proof (wrap32_range (ir_out r - ic_avail_out (c_rest c r))); lia]. }
      intros o1 o2 Ho. destruct o1 as [t1|]; destruct o2 as [t2|]; try contradiction.
      + destruct Ho as (HQt & M1 & M2 & M3). apply srel_ret.
        assert (HUt : UW t1 c r).
        { destruct HUr as (A1 & A2 & A3). split; [rewrite M2; exact A1|]. split; [rewrite M1; exact A2|rewrite M1, M3; exact A3]. }
        destruct (lv_fin_cong flush t1 t2 c r HQt HUt HR) as (E1 & E2 & E3).
        split; [exact E1|]. split; [exact E2|exact E3].
      + 
        apply srel_ret.
        destruct (lv_fin_cong flush (s_rest s1 r) (s_rest s2 r) c r HQr HUr HR) as (E1 & E2 & E3).
        rewrite (lv_fin_pre flush (s_rest s1 r)), (lv_fin_pre flush (s_rest s2 r)) in E1, E2. rewrite (lv_fin_pre flush (s_rest s1 r)) in E3.
        cbn [fst snd] in E1, E2, E3.
        unfold lv_mem. split; [| split]; cbn [fst snd].
        * unfold zret_of_icall. f_equal; [exact (f_equal zr_consumed E1) | exact (f_equal zr_output E1) | exact (f_equal zr_strm E1)].
        * exact (IEQ_MEM _ _ E2).
        * exact (UWS_MEM _ E3).
    - apply srel_ret. destruct (lv_fin_cong flush (s_rest s1 r) (s_rest s2 r) c r HQr HUr HR) as (E1 & E2 & E3).
      split; [exact E1|]. split; [exact E2|exact E3].
  Qed.

  Theorem inflate_m_cong : forall flush s1 s2 zc,
    FASTC ->
    INV s1 -> ZC zc -> IEQ s1 s2 -> UWS s1 ->
    srel IRES (inflate_m ivar_ref H1 s1 zc flush) (inflate_m ivar_ref H2 s2 zc flush).
  Proof.
    intros flush s1 s2 zc fastc I1 Hzc HQ HUS. pose proof Hzc as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
    pose proof (INV_check s1 I1) as CK1.
    assert (CK2 : inflateStateCheck s2 = false) by (unfold inflateStateCheck; rewrite (proj1 (proj1 HQ)); exact CK1).
    rewrite (inflate_m_W0 H1) by exact CK1. rewrite (inflate_m_W0 H2) by exact CK2.
    destruct (Z.eq_dec (is_mode s1) MEM) as [EM|NM].
    - 
      assert (EM2 : is_mode s2 = MEM) by (rewrite (proj1 (proj1 HQ)); exact EM).
      rewrite (inf_loop_MEM flush (W0 s1 zc)); cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      rewrite (inf_loop_MEM flush (W0 s2 zc)); cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM2. change (MEM =? TYPE) with false. cbv iota. exact EM2. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      apply srel_ret. split; [reflexivity|]. cbn [fst]. split; [|unfold W0, s_entry; cbn [w_s]; rewrite EM; change (MEM =? TYPE) with false; cbv iota; exact HUS].
      unfold W0, s_entry. cbn [w_s]. rewrite EM, EM2. change (MEM =? TYPE) with false. cbv iota. exact HQ.
    - destruct (WINV_entry' s1 zc I1 Hzc) as [HW HP].
      pose proof (W0_WMID s1 s2 zc HQ HUS NM ltac:(lia)) as HM.
      pose proof (inf_loop_cong flush fastc _ _ HW HM) as L. pose proof (inf_loop_post flush _ HW HP) as P.
      destruct (inf_loop ivar_ref flush (W0 s1 zc)) as [st1 w1']. destruct (inf_loop ivar_ref flush (W0 s2 zc)) as [st2 w2'].
      destruct L as [-> HM']. destruct P as [HW' Pst].
      destruct w1' as [t1 c1 r1]. destruct w2' as [t2 c2 r2]. destruct HM' as (Ec & Er & HQ' & HU'). cbn [w_s w_c w_r] in Ec, Er, HQ', HU'. subst c2 r2.
      destruct st1 as [|rc].
      + apply inf_leave_cong; [exact HW' | exact HQ' | exact HU'].
      + apply srel_ret. split; [reflexivity|]. cbn [fst]. split; [exact HQ'|exact (UW_UWS _ _ _ HU')].
  Qed.
End TwoHooks.





Lemma inflate_m_sim {St} (H : zhooks St) : forall s zc flush g,
  mall (fun p => exists ch, ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some (fst p))
       (inflate_m ivar_ref H s zc flush g).
Proof.
  intros s zc flush g.
  destruct (inflateStateCheck s) eqn:CK.
  { unfold inflate_m at 2. rewrite CK. unfold sret. cbn [mall fst]. exists None. unfold ipure, inflate_m. rewrite CK. reflexivity. }
  rewrite (inflate_m_W0 H) by exact CK.
  assert (P2 : forall ch, ipure (inflate_m ivar_ref hooks_pure s zc flush) ch
                         = ipure (let '(stop, w) := inf_loop ivar_ref flush (W0 s zc) in
                                  match stop with SLeave => inf_leave hooks_pure flush w | SRet rc => sret (w_s w, zret_of_icall (w_c w) rc) end) ch).
  { intros ch. rewrite (inflate_m_W0 hooks_pure) by exact CK. reflexivity. }
  destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [t c r]].
  destruct stop as [|rc].
  2:{ unfold sret. cbn [mall fst]. exists None. rewrite P2. reflexivity. }
  rewrite (inf_leave_eq H).
  assert (P3 : forall ch, ipure (inf_leave hooks_pure flush (mkW t c r)) ch =
            ipure (sbind (if lv_cond flush (s_rest t r) (c_rest c r) r
                          then updatewindow hooks_pure (s_rest t r) (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r)) (wrap32 (ir_out r - ic_avail_out (c_rest c r)))
                          else sret (Some (s_rest t r)))
                         (fun so => match so with
                                    | None => sret (lv_mem (s_rest t r) (c_rest c r) r)
                                    | Some s' => sret (lv_fin flush s' (c_rest c r) r)
                                    end)) ch).
  { intros ch. unfold ipure. rewrite (inf_leave_eq hooks_pure). reflexivity. }
  destruct (lv_cond flush (s_rest t r) (c_rest c r) r).
  2:{ unfold sbind, sret. cbn [mall mbind fst snd]. exists None. rewrite P2, P3. reflexivity. }
  destruct (is_window_blk (s_rest t r)) as [b|] eqn:EB.
  - rewrite (updatewindow_some H _ _ _ _ b EB). unfold sbind, sret. cbn [mall mbind fst snd]. exists None.
    rewrite P2, P3. unfold ipure, sbind. rewrite (updatewindow_some hooks_pure _ _ _ _ b EB). unfold sret. cbn [mbind fst snd]. reflexivity.
  - rewrite updatewindow_unfold, EB. rewrite !sbind_assoc.
    apply mall_sbind_any. intros rr g1.
    destruct rr as [[b gg]|].
    + unfold sbind at 1. unfold sret at 1. cbn [mbind fst snd]. rewrite updw_body_eq. unfold sret. cbn [mall mbind fst snd].
      exists (Some (b, gg)). rewrite P2, P3. unfold ipure, sbind. rewrite updatewindow_unfold, EB.
      unfold sbind, sret. cbn [zalloc hooks_pure mbind fst snd]. rewrite updw_body_eq. reflexivity.
    + unfold sbind, sret. cbn [mall mbind fst snd]. exists None. rewrite P2, P3. unfold ipure, sbind. rewrite updatewindow_unfold, EB.
      unfold sbind, sret. cbn [zalloc hooks_pure mbind fst snd]. reflexivity.
Qed.


Lemma inflate_INV' : forall s zc flush ch s' zr,
  INV s -> ZC zc -> ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some (s', zr) -> INV s'.
Proof.
  intros s zc flush ch s' zr HI Hz E.
  unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
  destruct (WINV_entry' s zc HI Hz) as [HW HP].
  pose proof (inf_loop_post flush (W0 s zc) HW HP) as L.
  destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop w'].
  destruct stop as [|rc].
  - destruct L as [HW' _]. destruct w' as [s1 c1 r1].
    destruct (inf_leave hooks_pure flush (mkW s1 c1 r1) ch) as [p| | |] eqn:EL; try discriminate E.
    destruct p as [[s2 zr2] ch']. cbn [fst] in E.
    assert (E2 : s2 = s') by (injection E; intros _ X; exact X). subst s2.
    exact (inf_leave_INV flush s1 c1 r1 ch s' zr2 ch' HW' EL).
  - destruct L as [_ HI']. unfold sret in E. cbn [fst] in E.
    assert (E2 : w_s w' = s') by (injection E; intros _ X; exact X). rewrite <- E2. exact HI'.
Qed.

Lemma inflate_m_INV {St} (H : zhooks St) : forall s zc flush g,
  INV s -> ZC zc -> mall (fun p => INV (fst (fst p))) (inflate_m ivar_ref H s zc flush g).
Proof.
  intros s zc flush g HI Hz. eapply mall_mono; [|apply (inflate_m_sim H)].
  intros [[s' zr] g'] [ch E]. cbn [fst] in E |- *. exact (inflate_INV' s zc flush ch s' zr HI Hz E).
Qed.
