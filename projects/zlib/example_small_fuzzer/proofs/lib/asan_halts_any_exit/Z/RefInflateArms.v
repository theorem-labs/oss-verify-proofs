(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateArms.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 1014 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateArms () := "I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:SymEx2Expr6szwrapC56Stdlib6ZArith6BinInt1Z3powI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5icall00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5iregs00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState4ares00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateArms=codelens_bodyK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState2iw01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState4ares01C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateArms7DECODE1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:is_lencodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:is_lenbitsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState2iw00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8code_valC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZERefInflateA_CODELENS16cl_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateOkb5ddropC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9code_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateArms8NEEDBITSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZERefInflateA_CODELENS15cl_nbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZERefInflateA_CODELENS18cl_afterK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState4ares02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState4ares03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZERefInflateA_CODELENS1@codelens_body_eqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateArms8DECODE_kC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefInflateOkb8dec_idx1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@RefInflateArmLib9leave_okbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZERefInflateA_CODELENS1=DECODE_k_run'C47Corelib4Init5Logic8eq_ind_rC47Corelib4Init5Logic7f_equalK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5iregs01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:irset_holdC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_holdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_haveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState6ir_putC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_leftC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5ir_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState6ir_retK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=inflate_state01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_modeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9iset_lensC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_lensC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_haveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_lastC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_havedictC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_flagsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_dmaxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_checkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_totalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=is_window_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_holdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_offsetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_extraC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_distcodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_distbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_ncodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_nlenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_ndistC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_workC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_codesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_saneC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_backC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState6is_wasC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;is_self_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:is_reqwrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:is_reqbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateArms:NEEDBITS_kC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZDRefInflateA_LENLENS1?NEEDBITS_k_run'C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9iset_modeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState3BADC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9icset_msgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIfaceMMSG_invalid_bit_length_repeatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZERefInflateA_CODELENS17cl_baseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateArms5BITSvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZERefInflateA_CODELENS16cl_repC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5icall01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8ic_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:ic_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;ic_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9ic_outbufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;ic_next_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState<ic_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;ic_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState<ic_total_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8ic_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState<ic_data_typeI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes4negbI47Corelib7Numbers7BinNums8positive00C57Corelib7BinNums6PosDef3Pos4div2C57Corelib7BinNums6PosDef3Pos7div2_upC56Stdlib6ZArith6BinInt1Z4of_NC57Corelib7BinNums6PosDef3Pos4landC57Corelib7BinNums6NatDef1N5ldiffK47Corelib7Numbers7BinNums1N02C57Corelib7BinNums6PosDef3Pos6pred_NC57Corelib7BinNums6NatDef1N8succ_posC57Corelib7BinNums6NatDef1N3lorC57Corelib7BinNums6PosDef3Pos3eqbC57Corelib7BinNums6PosDef3Pos3addC56Stdlib6ZArith6BinInt1Z7pos_subC57Corelib7BinNums6PosDef3Pos6to_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9iset_haveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZERefInflateA_CODELENS14lrepC56Stdlib6ZArith6BinInt1Z6to_natI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_ind".

Module RefInffastGen.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInffast_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInffast17.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInffast_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
End RefInffastGen.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefInffastGen.

Module RefItable1.

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.






Definition SV0 (s2v s5v s1v s3v : Z) : list (Z * nat * Z) :=
  [(184, 8%nat, s2v); (160, 8%nat, s5v); (192, 8%nat, s1v); (176, 8%nat, s3v)].


Definition slots_in (SV : list (Z * nat * Z)) : Prop :=
  forall e, In e SV -> let '(o, w, _) := e in 0 <= o /\ o + Z.of_nat w <= 208.

End Walk.
End RefItable1.

Module RefItable2.

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.


Local Ltac sidew :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ => rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
  end.

End Walk.
End RefItable2.

Module RefItable3.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

End Walk.
End RefItable3.

Module RefItable4.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.


Fixpoint spills_ok (SV : list (Z * nat * Z)) (l : list (Z * Z)) : bool :=
  match l with
  | [] => true
  | (o, _) :: l' => (112 <=? o) && (o + 8 <=? 208) && fslots_miss SV o 8 && spills_ok SV l'
  end.


Definition SV1 (s0v s4v s6v s7v s8v : Z) (l : list (Z * nat * Z)) : list (Z * nat * Z) :=
  (136, 8%nat, s8v) :: (144, 8%nat, s7v) :: (152, 8%nat, s6v) :: (168, 8%nat, s4v) :: (200, 8%nat, s0v) :: l.
Definition SV2 (s9v s10v : Z) (l : list (Z * nat * Z)) : list (Z * nat * Z) :=
  (120, 8%nat, s10v) :: (128, 8%nat, s9v) :: l.

Lemma SV1_in : forall a b c d e p q r s, slots_in (SV1 a b c d e (SV0 p q r s)).
Proof.
  intros. unfold SV1, RefItable1.SV0, RefItable1.slots_in. intros x Hx.
  repeat (destruct Hx as [<-|Hx]; [cbn; lia|]). destruct Hx.
Qed.
Lemma SV2_in : forall u v a b c d e p q r s, slots_in (SV2 u v (SV1 a b c d e (SV0 p q r s))).
Proof.
  intros. unfold SV2, SV1, RefItable1.SV0, RefItable1.slots_in. intros x Hx.
  repeat (destruct Hx as [<-|Hx]; [cbn; lia|]). destruct Hx.
Qed.





Definition spillsB (v0 v4 v6 v7 v8 : Z) : list (Z * Z) :=
  [(136, v8); (144, v7); (152, v6); (168, v4); (200, v0)].
End Walk.
End RefItable4.

Module RefItable5.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.
Local Notation SV1 := (@RefItable4.SV1).
Local Notation SV2 := (@RefItable4.SV2).

Lemma ty_code_range : forall t, 0 <= ty_code t < 3.
Proof. intros t; destruct t; cbn; lia. Qed.
Lemma ty_code_codes : forall t, codetype_eqb t CODES = true -> ty_code t = 0.
Proof. intros t; destruct t; cbn; intros; first [reflexivity | discriminate]. Qed.
Lemma ty_code_ncodes : forall t, codetype_eqb t CODES = false -> ty_code t <> 0.
Proof. intros t; destruct t; cbn; intros; first [lia | discriminate]. Qed.





Lemma left_rec_16 : forall cnt n l, left_rec cnt n 16 l = Some l.
Proof. intros cnt n l. destruct n; reflexivity. Qed.
End Walk.
End RefItable5.

Module RefItable6.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable5.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.


Definition offs_fun (o : arr) (i : Z) : Z := arr_get o (i + 1).

Lemma offs_fun_range : forall cnt j, 0 <= offs_fun (itm_offs cnt) j < 65536.
Proof. intros. unfold offs_fun. apply itm_offs_range. Qed.

Lemma itm_root_minmax : forall b mx mn, itm_root b mx mn = Z.max mn (Z.min b mx).
Proof. intros. unfold itm_root. destruct (Z.ltb_spec mx b); [destruct (Z.ltb_spec mx mn) | destruct (Z.ltb_spec b mn)]; lia. Qed.





Lemma psum_0 : forall cnt, psum cnt 0 = 0. Proof. reflexivity. Qed.
Local Ltac zofnat :=
  change (Z.of_nat 14) with 14; change (Z.of_nat 13) with 13; change (Z.of_nat 12) with 12; change (Z.of_nat 11) with 11;
  change (Z.of_nat 10) with 10; change (Z.of_nat 9) with 9; change (Z.of_nat 8) with 8; change (Z.of_nat 7) with 7;
  change (Z.of_nat 6) with 6; change (Z.of_nat 5) with 5; change (Z.of_nat 4) with 4; change (Z.of_nat 3) with 3;
  change (Z.of_nat 2) with 2; change (Z.of_nat 1) with 1.
Local Ltac psimp := cbn [psum]; zofnat; lia.
End Walk.
End RefItable6.

Module RefItable7.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.
Local Notation offs_fun := RefItable6.offs_fun.






Definition ext_addr (t : codetype) (WP : Z) : Z := match t with CODES => WP | LENS => 0x2e9b0 | DISTS => 0x2e930 end.
Definition base_addr (t : codetype) (WP : Z) : Z := match t with CODES => WP | LENS => 0x2e9f0 | DISTS => 0x2e970 end.
Definition isLENS (t : codetype) : Z := match t with LENS => 1 | _ => 0 end.
Definition isDISTS (t : codetype) : Z := match t with DISTS => 1 | _ => 0 end.


Definition SV3 (bp tp tbt isl isd s11v : Z) (l : list (Z * nat * Z)) : list (Z * nat * Z) :=
  (40, 8%nat, bp) :: (32, 8%nat, tp) :: (8, 8%nat, tbt) :: (24, 8%nat, isl) :: (16, 8%nat, isd) :: (112, 8%nat, s11v) :: l.
End Walk.
End RefItable7.

Module RefItable8.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable7.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.



Lemma zx_shl32_shr31 : forall d, 0 <= d < 2 ^ 31 -> (szwrap 32 d * 2 ^ 32) mod 2 ^ 64 / 2 ^ 31 = 2 * d.
Proof.
  intros d Hd. rewrite szwrap32_small by lia.
  rewrite Z.mod_small by (split; [nia|]; change (2 ^ 64) with (2 ^ 32 * 2 ^ 32); nia).
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

Lemma zx_shl32_shr30 : forall d, 0 <= d < 2 ^ 31 -> (szwrap 32 d * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30 = 4 * d.
Proof.
  intros d Hd. rewrite szwrap32_small by lia.
  rewrite Z.mod_small by (split; [nia|]; change (2 ^ 64) with (2 ^ 32 * 2 ^ 32); nia).
  change (2 ^ 32) with (4 * 2 ^ 30). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma zx_shl32_shr30' : forall d, 0 <= d < 2 ^ 31 -> (d * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30 = 4 * d.
Proof.
  intros d Hd. rewrite Z.mod_small by (split; [nia|]; change (2 ^ 64) with (2 ^ 32 * 2 ^ 32); nia).
  change (2 ^ 32) with (4 * 2 ^ 30). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma zx_shl32_shr31' : forall d, 0 <= d < 2 ^ 31 -> (d * 2 ^ 32) mod 2 ^ 64 / 2 ^ 31 = 2 * d.
Proof.
  intros d Hd. rewrite Z.mod_small by (split; [nia|]; change (2 ^ 64) with (2 ^ 32 * 2 ^ 32); nia).
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma u16_lext : tab_u16 lext_a 31 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u16_lbase : tab_u16 lbase_a 31 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u16_dext : tab_u16 dext_a 32 = true. Proof. vm_compute. reflexivity. Qed.
Lemma u16_dbase : tab_u16 dbase_a 32 = true. Proof. vm_compute. reflexivity. Qed.


Definition here_opv (t : codetype) (work : arr) (w : Z) : Z :=
  if w + 1 <? it_match t then 0
  else if it_match t <=? w then it_extra t work (w - it_match t) else 96.
Definition here_val (t : codetype) (work : arr) (w : Z) : Z :=
  if w + 1 <? it_match t then w
  else if it_match t <=? w then it_base t work (w - it_match t) else 0.

Lemma code_pack_wrap8_op : forall a b c, code_pack (wrap8 a) b c = code_pack a b c.
Proof. intros. unfold code_pack. rewrite !wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.
Lemma code_pack_wrap8_bits : forall a b c, code_pack a (wrap8 b) c = code_pack a b c.
Proof. intros. unfold code_pack. rewrite !wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.

Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.
Local Notation ext_addr := RefItable7.ext_addr.
Local Notation base_addr := RefItable7.base_addr.
End Walk.
End RefItable8.

Module RefItable9.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable8.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Lemma zext16_dec : forall d, -1 <= d < 65536 -> (szwrap 32 d * 2 ^ 48) mod 2 ^ 64 / 2 ^ 48 = d mod 65536.
Proof.
  intros d Hd. rewrite szwrap32_small by lia.
  change (2 ^ 64) with (65536 * 2 ^ 48). rewrite Z.mul_mod_distr_r by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.


Lemma shl32p_shr31 : forall d, (d * 2 ^ 32 + 4294967296) / 2 ^ 31 = 2 * (d + 1).
Proof.
  intros d. replace (d * 2 ^ 32 + 4294967296) with ((2 * (d + 1)) * 2 ^ 31) by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.
Lemma shl32p_shr31' : forall d, 0 <= d -> d + 1 < 2 ^ 31 -> (d * 2 ^ 32 + 4294967296) mod 2 ^ 64 / 2 ^ 31 = 2 * (d + 1).
Proof.
  intros d H0 H1. rewrite Z.mod_small by (split; [nia|]; change (2 ^ 64) with (2 ^ 31 * 2 ^ 33); nia).
  apply shl32p_shr31.
Qed.


Definition newhuff (huff inc : Z) : Z := if negb (inc =? 0) then Z.land huff (inc - 1) + inc else 0.

Lemma land_pow2_range : forall a b, 0 <= a -> 0 <= b -> 0 <= Z.land a b <= a /\ Z.land a b <= b.
Proof.
  intros a b Ha Hb. pose proof (land_upper a b Ha) as H1. pose proof (land_upper b a Hb) as H2.
  rewrite (Z.land_comm b a) in H2. lia.
Qed.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.
Local Notation ext_addr := RefItable7.ext_addr.
Local Notation base_addr := RefItable7.base_addr.






Definition lowreg (l : Z) : Z := if l =? 4294967295 then -1 else l.

End Walk.
End RefItable9.

Module RefItable10.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable8.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable9.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.



Lemma shl32c_shr31 : forall d c k, c = k * 4294967296 -> (d * 2 ^ 32 + c) / 2 ^ 31 = 2 * (d + k).
Proof.
  intros d c k ->. replace (d * 2 ^ 32 + k * 4294967296) with ((2 * (d + k)) * 2 ^ 31) by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.
Lemma shl32c_shr31' : forall d c k, c = k * 4294967296 -> 0 <= d + k < 2 ^ 31 ->
  (d * 2 ^ 32 + c) mod 2 ^ 64 / 2 ^ 31 = 2 * (d + k).
Proof.
  intros d c k Hc Hb. rewrite Z.mod_small by (subst c; split; [nia|]; change (2 ^ 64) with (2 ^ 31 * 2 ^ 33); nia).
  apply shl32c_shr31. exact Hc.
Qed.

Ltac norm_shl32 :=
  repeat match goal with
  | |- context [(?d * 2 ^ 32 + ?c) mod 2 ^ 64 / 2 ^ 31] =>
      let k := eval vm_compute in (c / 4294967296) in
      rewrite (shl32c_shr31' d c k eq_refl) by lia
  | |- context [(?d * 2 ^ 32 + ?c) / 2 ^ 31] =>
      let k := eval vm_compute in (c / 4294967296) in
      rewrite (shl32c_shr31 d c k eq_refl)
  end.


Lemma curr_rec_fuel_le : forall count drop max n n' curr lft,
  0 <= curr -> 0 <= drop -> curr + drop <= max -> max <= 15 ->
  max - (curr + drop) <= Z.of_nat n -> max - (curr + drop) <= Z.of_nat n' ->
  curr_rec count drop max n curr lft = curr_rec count drop max n' curr lft.
Proof.
  intros count drop max n. revert max.
  induction n as [|n IH]; intros max n' curr lft H0 H1 H2 H3 Hn Hn'.
  - destruct n' as [|n']; [reflexivity|]. cbn [curr_rec]. unfold curr_step.
    rewrite !wrap32_id by lia. replace (curr + drop <? max) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - destruct n' as [|n'].
    + cbn [curr_rec]. unfold curr_step. rewrite !wrap32_id by lia.
      replace (curr + drop <? max) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + cbn [curr_rec]. unfold curr_step. rewrite !wrap32_id by lia.
      destruct (Z.ltb_spec (curr + drop) max); [|reflexivity].
      destruct (_ <=? 0); [reflexivity|]. cbn [fst snd]. apply IH; lia.
Qed.

Lemma curr_step_small : forall cnt drop mx curr lft,
  0 <= curr <= 15 -> 0 <= drop <= 15 ->
  curr_step cnt drop mx (curr, lft) =
  (if curr + drop <? mx then
     if lft - arr_get cnt (curr + drop) <=? 0 then (false, (curr, lft - arr_get cnt (curr + drop)))
     else (true, (curr + 1, Z.shiftl (lft - arr_get cnt (curr + drop)) 1))
   else (false, (curr, lft))).
Proof. intros. unfold curr_step. rewrite !wrap32_id by lia. reflexivity. Qed.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

End Walk.
End RefItable10.

Module RefItable11.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastMem.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastMem.ItableMem2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable8.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable9.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Definition SAVB (s0v s4v s6v s7v s8v s9v s10v s11v : Z) : list (Z * nat * Z) :=
  [(200, 8%nat, s0v); (168, 8%nat, s4v); (152, 8%nat, s6v); (144, 8%nat, s7v); (136, 8%nat, s8v);
   (128, 8%nat, s9v); (120, 8%nat, s10v); (112, 8%nat, s11v)].
Definition SAVA (s1v s2v s3v s5v : Z) : list (Z * nat * Z) :=
  [(192, 8%nat, s1v); (184, 8%nat, s2v); (176, 8%nat, s3v); (160, 8%nat, s5v)].


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.
Local Notation ext_addr := RefItable7.ext_addr.
Local Notation base_addr := RefItable7.base_addr.
Local Notation isLENS := RefItable7.isLENS.
Local Notation isDISTS := RefItable7.isDISTS.


Lemma szwrap64_div4_mod16 : forall x, (szwrap 64 x / 2 ^ 2) mod 2 ^ 16 = (x / 2 ^ 2) mod 2 ^ 16.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInflateArms ()) [] "p%1p%2p'2g0000S10g000NS11g000oS12g001LS13g001lS14f0g002IS15g002gS16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g003LS17O1O1S18O1S19O1S1:O1O1S1;O1O1O1O1O1O1O1O1O1O1S1<O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1=O1S1>O2Q15Q16Q1=O1O1S1?O2Q1>O2Q15Q18O1S1@O2g0041S1Ag004JS1BQ10Q1@g004dS1CO3S1DO1S1EQ1BQ10Q12Q13Q14f1Q1>O2Q1?O2Q1>O2S1FQ14g005BS1GQ1@g005_S1HQ1FQ1@O2O2Q13Q1FQ1@O2O2O3pB1000g006<S1IQ1FQ1@O2g006cS1JQ1CQ1@O2S1Kg007?S1Lg007ZS1MQ1CQ13Q12Q13Q14f2Q1>O2Q1?O2Q1>O2S1NQ1@O2S1OO2Q1JQ1OQ1@O2O2pB1000g0086S1PQ1NQ1@O2Q1JQ1@Q1CO2S1QQ1LQ1JQ1@Q13Q12Q13Q14f3Q1>O2Q1?O2Q1>O2S1RQ1@O2S1SO2Q1MQ1SQ1CO2O2pB1000g008]S1TQ1RQ1@O2Q1DQ1BQ10Q1HQ12Q13Q14f4Q1>O2Q1?O2Q1>O2S1UQ1@O2Q1CO3pB1000g009CS1VQ1UQ1@O2Q1DQ1BQ10Q13Q12Q13Q14f5Q1>O2Q1?O2Q1>O2S1WQ1@O2Q1WO3pB1000Q1HQ1WQ1@O2Q10Q13Q12Q13Q14f6Q1>O2S1XQ1?O2Q1>O2Q1@O2Q10Q11f7Q1@O2Q1EQ1BQ10f8Q14Q1GQ1@Q1Hf8Q1@O2O2Q13f8Q1@O2O2O3pB1000Q1If8Q1@O2Q1KQ1LQ1MQ1CQ13f9Q1@O2S1YO2Q1JQ1YQ1@O2O2pB1000Q1Pf9Q1@O2Q1QQ1LQ1JQ1@Q13f:Q1@O2S1ZO2Q1MQ1ZQ1CO2O2pB1000Q1Tf:Q1@O2Q1DQ1BQ10Q1Hf;Q1@O2Q1CO3pB1000Q1Vf;Q1@O2Q1DQ1BQ10Q13f<Q1@O2f<O3pB1000Q1Hf<Q1@O2Q10Q13f=Q1@O2Q10Q11f8Q15Q1<O1S1[O2S1\Q1AQ1BQ10Q1[Q1CO3S1]O1Q1BQ10f9Q14Q1GQ1[Q1Hf9Q1[O2O2Q13f9Q1[O2O2O3pB1000S1^Q1If9Q1[O2S1_Q1JQ1CQ1[O2S1`Q1LQ1MQ1CQ13f:Q1[O2S1aO2Q1JQ1aQ1[O2O2pB1000S1bQ1Pf:Q1[O2S1cQ1JQ1[Q1CO2Q1LQ1JQ1[Q13f;Q1[O2S1dO2Q1MQ1dQ1CO2O2pB1000S1eQ1Tf;Q1[O2S1fQ1]Q1BQ10Q1Hf<Q1[O2Q1CO3pB1000S1gQ1Vf<Q1[O2S1hQ1]Q1BQ10Q13f=Q1[O2f=O3pB1000S1iQ1Hf=Q1[O2S1jQ10Q13f>Q1[O2S1kQ10Q1\Q1^Q1_Q1bQ1cQ1eQ1fQ1gQ1hQ1iQ1jQ10Q1kQ10Q11Q14fLQ1>O2Q1?O2Q1AQ1BQ10Q1?Q1CO3S1lO1Q1BQ10Q14fMQ1>O2S1mQ14Q1GQ1?Q1HQ1mQ1?O2O2Q13Q1mQ1?O2O2O3pB1000Q1IQ1mQ1?O2Q1JQ1CQ1?O2Q1LQ1MQ1CQ13Q14fNQ1>O2S1nQ1?O2S1oO2Q1JQ1oQ1?O2O2pB1000Q1PQ1nQ1?O2Q1JQ1?Q1CO2Q1LQ1JQ1?Q13Q14fOQ1>O2S1pQ1?O2S1qO2Q1MQ1qQ1CO2O2pB1000Q1TQ1pQ1?O2Q1lQ1BQ10Q1HQ14fPQ1>O2S1rQ1?O2Q1CO3pB1000Q1VQ1rQ1?O2Q1lQ1BQ10Q13Q14fQQ1>O2S1sQ1?O2Q1sO3pB1000Q1HQ1sQ1?O2Q10Q13Q14fRQ1>O2Q1?O2Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10g009iS1tg00:IS1ug00;5S1vg00;aS1wQ10g00<JS1xQ10g00=3Q10g00=TQ17O1O2S1yg00>2S1zQ10g00>[S1{Q1{Q1{Q1{Q1{Q1{Q1{Q1{Q1{Q1{Q1{Q1{Q1{g00?:S1|O1O1S1}O1S1~O1S20O1S21O1S22O1O1S23O1S24O1S25O1S26O1S27O1S28O2S29O3Q1wQ10Q1zQ10Q21O2S2:Q1wQ10Q1zQ10Q20O2Q1wQ10Q1zQ10Q1~O2Q1xQ10Q1yQ1zQ10Q1{Q1|O1O2S2;O3O3O3O3O3S2<Q1vQ1zQ10Q1|O2S2=Q1vQ1wQ10Q2=Q1wQ10Q1zQ10Q27O2S2>Q1wQ10Q1xQ10Q1yQ1zQ10Q24O2O3S2?Q1zQ10Q1}O2O3O3O3Q1vQ2=Q1vQ1wQ10Q1zQ10Q1{Q1{Q1{Q1{Q28O1O1S2@O1O1O2S2AQ1wQ10Q1zQ10Q25O2Q1wQ10Q1xQ10Q1yQ1zQ10Q23O2O3Q1wQ10Q1zQ10Q22O2Q2:O3O3O3O3S2Bg00?YS2CQ1wQ10Q2=Q1wQ10g00@EQ10g00@nQ10Q1[O2Q2;O3S2DQ1wQ10Q2AQ1wQ10Q1xQ10Q1yQ1zQ10Q2@O2O3S2EQ1wQ10Q29Q2>O3O3O3O3O3g00AWS2FO2O2O2O2O2O2Q1tQ1uQ1vQ2<Q1vQ2=Q1vQ1wQ10Q2=Q1wQ10Q29Q1wQ10Q2>Q1wQ10Q1zQ10Q26O2Q2?O3O3O3O3Q1vQ2=Q1vQ2BQ2CQ1wQ10Q2=Q1wQ10Q2DQ1wQ10Q2EQ1wQ10Q2>Q2:O3O3O3O3Q2FO2O2O2O2O2O2g00BCQ1uO1O3O3g00BcQ1uO1g00CCS2GQ10Q2GQ10Q2GQ10g00CaS2HQ10f8O2f4g00D?S2IQ10O1O4f2Q2GQ10Q2HQ10f:O2f6Q2IQ10O1O4O4f1Q2GQ10Q2GQ10Q2HQ10f9O2f5Q2IQ10O1O4f3Q2GQ10Q2HQ10f;O2f7Q2IQ10O1O4O4O4g00D]Q10O1g00E;S2Jg00E_S2KQ10O1g00FJS2Lg00FiS2MQ2Mg00GIS2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2Ng00GiS2OQ2KQ10O1Q2LQ2MQ2MQ2Ng00HMS2PQ2KQ10O1Q2LQ2MQ2MQ2Ng00I1S2QQ10g00I\S2RQ10Q1?O2S2Sg00J?S2TQ2RQ10Q1CO2S2UO4g00JfS2VO7O6g00KFS2WQ2MO1Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10g00KhS2XQ10g00LKS2YQ10Q16g00LnS2ZQ17O1O1O2S2[Q2RQ10Q1>O2S2\O3Q2TQ2XQ10g00MSS2]Q10Q2SQ2YQ10Q2ZQ2ZQ16Q17O1O1S2^O1O2O3Q2YQ10Q2ZQ17O1O2S2_O3O4Q2VO7O8Q2WQ2MO1Q2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2Ug00N6S2`Q2RQ10Q1[O2S2aO4Q2VO7S2bQ2WQ2MO1g00N]S2cQ2KQ10O1Q2LQ2MQ2MQ2NQ2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2Ug00OAS2dQ2YQ10Q16Q17O1O2S2eO4Q2VO7Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2eQ2`Q2aO4Q2VO7O7O8Q2WQ2MO1Q2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2OQ2KQ10O1Q2LQ2MQ2MQ2NQ2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2aQ2TQ2UO4Q2VO7O6S2fQ2WQ2MO1Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2YQ10Q2ZQ2ZQ17O1O1O2S2gQ2TQ2XQ10Q2]Q10Q2aQ2YQ10Q16Q2^O1O2O3Q2eO3O4Q2VO7O8Q2WQ2MO1Q2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2bQ2WQ2MO1Q2cQ2KQ10O1Q2LQ2MQ2MQ2NQ2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2UQ2dQ2YQ10Q17O2S2hO4Q2VO7Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2hQ2`Q2aO4Q2VO7O7O8Q2WQ2MO1Q2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2fQ2WQ2MO1Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2YQ10Q18O2S2iQ2TQ2XQ10Q2]Q10Q2aQ2YQ10Q2ZQ18O1O2O3Q2hO3O4Q2VO7O8Q2WQ2MO1Q2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2UQ2`Q2RQ10Q1@O2S2jO4Q2VO7S2kQ2WQ2MO1Q2cQ2KQ10O1Q2LQ2MQ2MQ2NQ2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2UQ2dQ2YQ10Q19O2S2lO4Q2VO7Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2lQ2`Q2jO4Q2VO7O7O8Q2WQ2MO1Q2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2OQ2KQ10O1Q2LQ2MQ2MQ2NQ2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2jQ2TQ2UO4Q2VO7O6S2mQ2WQ2MO1Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2[Q2TQ2XQ10Q2]Q10Q2jQ2gO3Q2lO3O4Q2VO7O8Q2WQ2MO1Q2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2kQ2WQ2MO1Q2cQ2KQ10O1Q2LQ2MQ2MQ2NQ2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2UQ2dQ2YQ10Q2^O2S2nO4Q2VO7Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2nQ2`Q2jO4Q2VO7O7O8Q2WQ2MO1Q2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2JQ2KQ10O1Q2LQ2MQ2MQ2NQ2mQ2WQ2MO1Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10g00OhQ10Q2_Q2\O3Q2TQ2XQ10Q2]Q10Q2jQ2iO3Q2nO3O4Q2VO7O8Q2WQ2MO1Q2PQ2KQ10O1Q2LQ2MQ2MQ2NQ2QQ10Q2hQ2TQ2eO4Q2VO7O8O8O8O8O8O8O8O8O8g00PKQ2KQ10O1Q2NO2g00Pmf0f2g00Q_g00R9S2og00RYS2pO2Q1BQ2og00S9f0f2O2Q2pO3dg00SeQ10Q1Cf1O3O4i204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124i254__x3pB0125i264__x4pB0126i274__x5pB0127i284__x6pB0128i294__x7pB0129i2:4__x8pB012:i2;4__x9pB012;i2<5__x10pB012<i2=5__x11pB012=Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1lg00TDS2qpB1000Q1BQ10Q1XQ14Q1GQ1?f;O2f3O2O3pB1000Q1`Q1LQ1MQ1Cf3O2Q1Jf3Q1[O2O2pB1000Q1]Q2qpB1000S2rQ1BQ10f9Q14Q1GQ1[f<O2f4O2O3pB1000Q1`Q1LQ1MQ1Cf4O2Q1Jf4Q1[O2O2pB1000Q2rQ1BQ10f8Q14Q1GQ1[f=O2f5O2O3pB1000Q1KQ1LQ1MQ1Cf=O2Q1Jf=Q1@O2O2pB1000Q1DQ2qpB1000S2sQ1BQ10f<Q14Q1GQ1@f=O2f>O2O3pB1000Q1KQ1LQ1MQ1Cf<O2Q1Jf<Q1@O2O2pB1000Q2sQ1BQ10Q12f;Q1>O2Q14Q1GQ1@f<O2f=O2O3pB1000Q1BQ10f9f:O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1123pB1124pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=f0f2f9f@fFfGfTfMfNf1f8f?f7f=f>fDfEfKfLfRfSODi2>7__arithpB212>i2?2r3pB212?i2@2q3pB212@i2A3H23pB212Ai2B3H22pB212Bi2C3H21pB212Ci2D3H20pB212Di2E3H19pB212Ei2F2r2pB212Fi2G2q2pB212Gi2H3H18pB212Hi2I3H17pB212Ii2J3H16pB212Ji2K3H15pB212Ki2L3H14pB212Li2M2r1pB212Mi2N2q1pB212Ni2O3H13pB212Oi2P3H12pB212Pi2Q3H11pB212Qi2R3H10pB212Ri2S2H9pB212Si2T2r0pB212Ti2U2q0pB212Ui2V2H8pB212Vi2W2H7pB212Wi2X2H6pB212Xi2Y2H5pB212Yi2Z2H4pB212Zi2[1rpB212[i2\1qpB212\i2]2H3pB212]i2^2H2pB212^i2_2H1pB212_i2`2H0pB212`i2a1HpB212aQ1BQ10Q13Q1Hg00TaQ15Q1;O1f0O2g00V:S2tQ15Q16Q17O1O1S2uQ2uO2S2vO2Q2tQ2uQ15Q1:O1O2S2wO2Q13Q1Hf0Q2vO2Q2wO2O3ei2b1xpB012bo").
Qed.

End Walk.
End RefItable11.

Module RefItable12.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastMem.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastMem.ItableMem2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable8.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable9.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable10.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable11.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.



Lemma it_step_eq : forall x st,
  it_step x st =
  let ty := x_ty x in
  let w := arr_get (t_work st) (t_sym st) in
  let here := code_pack (RefItable8.here_opv ty (t_work st) w) (wrap8 (t_len st - t_drop st)) (RefItable8.here_val ty (t_work st) w) in
  let fill := shl32 1 (t_curr st) in
  let tbl := it_fill here (shl32 1 (t_len st - t_drop st)) (t_huff st) (t_drop st) (t_next st) fill (t_tbl st) in
  let huff := RefItable9.newhuff (t_huff st) (it_incr_back (t_huff st) (t_len st)) in
  let sym := wrap32 (t_sym st + 1) in
  let c := wrap16 (arr_get (t_count st) (t_len st) - 1) in
  let count := arr_set (t_count st) (t_len st) c in
  let len := if (c =? 0) && negb (t_len st =? x_max x)
             then arr_get (x_lens x) (x_lens_ofs x + arr_get (t_work st) sym) else t_len st in
  let st1 := mkItSt huff sym len (t_next st) (t_curr st) (t_drop st) (t_low st) (t_used st) fill count tbl (t_work st) in
  if (c =? 0) && (t_len st =? x_max x) then ItBreak st1
  else if (x_root x <? len) && negb (Z.land huff (x_mask x) =? t_low st) then
    let drop := if t_drop st =? 0 then x_root x else t_drop st in
    let next := t_next st + fill in
    let curr := it_subtable_curr count len drop (x_max x) in
    let used := wrap32 (t_used st + Z.shiftl 1 curr) in
    let st2 := mkItSt huff sym len next curr drop (t_low st) used fill count tbl (t_work st) in
    if it_not_enough ty used then ItFail st2
    else ItCont (mkItSt huff sym len next curr drop (Z.land huff (x_mask x)) used fill count
                        (arr_set tbl (x_table x + Z.land huff (x_mask x)) (code_pack curr (x_root x) (next - x_table x)))
                        (t_work st))
  else ItCont st1.
Proof.
  intros x st. unfold it_step, RefItable8.here_opv, RefItable8.here_val, RefItable9.newhuff. cbv zeta.
  destruct (arr_get (t_work st) (t_sym st) + 1 <? it_match (x_ty x));
    [| destruct (it_match (x_ty x) <=? arr_get (t_work st) (t_sym st))]; rewrite ?RefItable8.code_pack_wrap8_op; reflexivity.
Qed.

Lemma shl32_pow2 : forall k, 0 <= k <= 15 -> shl32 1 k = 2 ^ k.
Proof. intros k Hk. pose proof (itm_used_pow2 k Hk) as H. unfold itm_used in H. exact H. Qed.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.
Local Notation ext_addr := RefItable7.ext_addr.
Local Notation base_addr := RefItable7.base_addr.
Local Notation isLENS := RefItable7.isLENS.
Local Notation isDISTS := RefItable7.isDISTS.
Local Notation lowreg := RefItable9.lowreg.


Local Ltac fr1 H1 := rewrite (H1 _ eq_refl).
Local Ltac by_frames5 H5 H4 H3 H2 H1 Q := rewrite (H5 _ eq_refl), (H4 _ eq_refl), (H3 _ eq_refl), (H2 _ eq_refl), (H1 _ eq_refl); exact Q.

End Walk.
End RefItable12.

Module RefItable_run.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItableModel3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItableModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastMem.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastMem.ItableMem2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable8.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable9.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable10.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable11.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable12.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.



Lemma it_step_work : forall x st,
  match it_step x st with ItCont s | ItBreak s | ItFail s => t_work s end = t_work st.
Proof.
  intros x st. rewrite RefItable12.it_step_eq. cbv zeta.
  destruct (_ && (t_len st =? x_max x)); [reflexivity|].
  destruct ((x_root x <? _) && _); [|reflexivity].
  destruct (it_not_enough _ _); reflexivity.
Qed.


Lemma it_left_check_split : forall cnt,
  it_left_check cnt = if 2 - arr_get cnt 1 <? 0 then None else left_rec cnt 15 2 (2 - arr_get cnt 1).
Proof.
  intros cnt. rewrite it_left_check_rec, left_rec_S. unfold MAXBITS. cbn [Z.leb].
  change (Z.shiftl 1 1) with 2. reflexivity.
Qed.


Section Walk.


Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.
Local Notation ext_addr := RefItable7.ext_addr.
Local Notation base_addr := RefItable7.base_addr.
Local Notation isLENS := RefItable7.isLENS.
Local Notation isDISTS := RefItable7.isDISTS.
Local Notation lowreg := RefItable9.lowreg.

End Walk.
End RefItable_run.

Module RefItableGen.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItable_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

End RefItableGen.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefItableGen.

Module RefInflateSafeFCw.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeFC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem inflate_fast_congr_proof : inflate_fast_congr_stmt.
Proof. exact inflate_fast_congr. Qed.
End RefInflateSafeFCw.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateArms.RefInflateSafeFCw.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeFR.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_TERM.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_BAD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_TERM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_TERM.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_LIT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_TERM.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_TYPE.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CHECK.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_LENGTH.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DICT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_CHECK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_DIST.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_COPY.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_STORED.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_EXTRA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_HDR.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_FLAGS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_HEAD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_DIST.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_DIST.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_LENEXT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_DIST.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_MATCH.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_LEN.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS11.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_TABLE.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS11.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_LENLENS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateA_CODELENS11.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateA_CODELENS1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateA_CODELENS11.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Lemma codelens_body_leave_okb : forall s c r (b : bool) s1 c1 r1,
  codelens_body (mkW s c r) = ARun b (mkW s1 c1 r1) -> leave_okb s1 = leave_okb s.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefInflateArms ()) [] "p%1p%2p%3p%4p'2g00VWS10g00X;S11g00YWS12g00R9S13Q10Q11Q12g004JS14g00[3S15Q13O1g00\NS16g00]oS17f6f5f4O3O1g00_HS18Q13f3Q17f2f1f0O3S19O3O3g00`cS1:Q15Q13O1Q16Q17f7f6f5O3S1;O1Q15Q13O1Q14Q15Q13O1f0Q18Q13f5Q17f4f3f2O3O3O3i201apB0120f0Q15g0000S1<Q15Q13O1g00a?g00bZS1=f7O1g00d9S1>f7O1Q1;O3g00eXS1?Q15Q13O1f0Q13Q15Q13O1g00g1S1@g00gNS1Af4O1g002IS1Bg002gS1CQ1CQ1CQ1Cg003LS1DO1O1O1S1EO1O1S1FO2Q18Q13g00RYS1GQ17g00hkS1Hf2Q1Af4O1O2f1g00jOS1If0g00kjS1Jf4O1O2O3O3Q15g00FiS1KQ15Q13O1g00mHS1Lg001lS1MQ1Jf4O1g00ndS1NQ1Af4O1O1O2Q19O2Q1?Q15Q13O1f0g010GS1Of2f1f9f0O4i211wi222s2i232c2i242r2n01121000130122123124g011mS1PQ13f0O2S1Qg013HS1RQ13f1f0O3S1Si251xi262rcn1011250003201201211012120126121n0100000020000i272s1i282c1i292r1n01121000131127128129S1TQ1QQ1Si2:4heren10112500032112:1211012120126121S1Ug014cf7f6f5O3O6Q14Q15Q13O1Q1UQ18Q13f4Q17f3f2f1O3S1VO3O3g016QS1Wg00>[S1XQ1XQ1XQ1XQ1XQ1XQ1XQ1Xg00?:S1YO1O1O1O1O1O1O1O1S1ZQ1=f8O1g017mS1[Q1>f8O1O1Q1JQ17f8f7f6O3S1\O5Q15Q1<O1g00Q_S1]Q15Q1<O1f0O2Q14Q15Q1<O1Q1WQ1ZQ1=f9O1Q1[Q1>f9O1O1Q1JQ17f9f8f7O3S1^O5f0O3Q15Q1<Q14Q15Q1<O1Q1WQ1ZQ1=f;O1Q1[Q1>f;O1O1Q1JQ17f;f:f9O3S1_O5f0O3Q14Q15Q13O1Q15Q1<Q15Q13O1f1Q1TQ1QQ1Sn10112500032112:1211012120126121Q18Q13f9Q1\O3O3Q14Q13g019KS1`f9O1Q1`f=O1O3i2;1HpB112;i2<2HDpB112<f1Q1<Q1?Q1?Q14Q15Q1<O1Q1WQ1ZQ1=f?O1Q1[Q1>f?O1O1Q1JQ17f?f>f=O3O5Q18Q1<f2f0O3O3Q14Q15Q13O1Q1?Q15Q13O1f1Q13Q15Q13O1Q1@Q1Af6O1Q1FO2Q18Q13Q1GQ17Q1Hf2Q1Af6O1O2f1Q1If0Q1Jf6O1O2O3O3Q15Q1KQ15Q13O1Q1LQ1MQ1Jf6O1Q1NQ1Af6O1O1O2Q19O2Q1?Q15Q13O1f0Q1Of2f1f;f0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121n0100000020000n01121000131127128129Q18Q13f=Q17f<f;f:O3S1aO3S1bO3Q14Q13Q1`f=O1Q1`fAO1O3S1cpB112;pB112<f0Q10Q11Q12Q14Q15Q1<O1Q1WQ1ZQ1=fDO1Q1[Q1>fDO1O1Q1JQ17fDfCfBO3O5Q18Q1<f7Q19O3O3Q14Q15Q13O1Q13Q15Q13O1Q1@Q1Af8O1Q1FO2Q18Q13Q1GQ17Q1Hf3Q1Af8O1O2f2Q1If1Q1Jf8O1O2O3O3Q15Q1KQ15Q13O1Q1LQ1MQ1Jf8O1Q1NQ1Af8O1O1O2Q1VO2Q1?Q15Q13O1f0Q1Of2f1f=f0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121n0100000020000Q18Q13fBQ17fAf@f?O3O3O3g01:mQ1ZQ1=fFO1Q1[Q1>fFO1O1Q1JfFfEfDf9f4f3f2f1O<g007?S1dQ14Q10f4fFO3Q14Q11f3fEO3O2Q1dQ14Q10f5fGO3Q14Q11f4fFO3Q14Q13Q1`fDO1Q1`fHO1O3f0Q14Q10f7fIO3g01<XS1eQ10fJQ10Q14Q15Q1<O1Q1WQ1ZQ1=fKO1Q1[Q1>fKO1O1Q1JQ17fKfJfIO3O5Q18Q1<f>Q17f0f8f7O3S1fO3O3Q14Q15Q13O1Q13Q15Q13O1Q1@Q1Af?O1Q1FO2Q18Q13Q1GQ17Q1Hf1Q1Af?O1O2f9Q1If8Q1Jf?O1O2O3O3Q15Q1KQ15Q13O1Q1LQ1MQ1Jf?O1Q1NQ1Af?O1O1O2Q17f1f9f8O3O2Q1?Q15Q13O1f0Q1Of2f1fDf0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121n0100000020000Q18Q13fIQ17fHfGfFO3O3O3Q14Q11f:fLO3Q14Q13Q1`fJO1Q1`fNO1O3pB1000pB112;pB112<i2=2s0pB012=Q14Q15Q1<O1Q1WQ1ZQ1=fJO1Q1[Q1>fJO1O1Q1JQ17fJfIfHO3S1gO5Q18Q1<f=Q17fJf7f6O3O3O3Q14Q15Q13O1Q13Q15Q13O1Q1@Q1Af>O1Q1FO2Q18Q13Q1GQ17Q1HfKQ1Af>O1O2f8Q1If7Q1Jf>O1O2O3O3Q15Q1KQ15Q13O1Q1LQ1MQ1Jf>O1Q1NQ1Af>O1O1O2Q17fKf8f7O3O2Q1?Q15Q13O1f0Q1Of2f1fCf0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121n0100000020000Q18Q13fHQ17fGfFfEO3O3O3Q14Q11f9fKO3Q1eQ11fLQ11Q14Q15Q13O1Q13Q15Q13O1Q1@Q1AfAO1Q1FO2Q18Q13Q1GQ17Q1HfNQ1AfAO1O2f0Q1If:Q1JfAO1O2O3O3Q15Q1KQ15Q13O1Q1LQ1MQ1JfAO1Q1NQ1AfAO1O1O2Q17fNf0f:O3O2Q1?Q15Q13O1f0Q1Of2f1fFf0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121n0100000020000Q18Q13fKQ1gO3O3Q14Q15Q1<O1Q1WQ1ZQ1=fOO1Q1[Q1>fOO1O1Q1JQ17fOfNfMO3S1hO5Q18Q1<fBQ17fOf1f;O3O3O3Q14Q13Q1`fLO1Q1`fPO1O3pB112<pB112;i2>2c0pB012>Q14Q15Q13O1Q13Q15Q13O1Q1@Q1Af@O1Q1FO2Q18Q13Q1GQ17Q1HfMQ1Af@O1O2fLQ1If9Q1Jf@O1O2O3O3Q15Q1KQ15Q13O1Q1LQ1MQ1Jf@O1Q1NQ1Af@O1O1O2Q17fMfLf9O3O2Q1?Q15Q13O1f0Q1Of2f1fEf0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121n0100000020000Q18Q13fJQ17fIfHfGO3O3O3Q14Q15Q1<O1Q1WQ1ZQ1=fNO1Q1[Q1>fNO1O1Q1JQ17fNfMfLO3S1iO5Q18Q1<fAQ17fNfMf:O3O3O3Q1@Q1AfBO1Q1FO2Q13Q13Q14Q15Q13O1Q13Q15Q13O1f0Q18Q13Q1GQ17Q1HfQQ1AfDO1O2fPQ1If=Q1JfDO1O2S1jO3O3S1kQ15Q1KQ15Q13O1Q1LQ1MQ1JfDO1Q1NQ1AfDO1O1O2S1lQ17fQfPf=O3S1mO2Q1?Q15Q13O1f0Q1Of2f1fIf0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121n0100000020000Q18Q13fNQ17fMfLfKO3O3S1nO3Q14Q13Q1`fNO1Q1`fRO1O3pB112;f0Q14Q15Q13O1Q18Q13Q1GQ17Q1HfPQ1AfCO1O2fOQ1If<Q1JfCO1O2O3O3Q18Q13fMQ17fLfKfJO3O3S1oO3g01=6S1pQ15Q13O1Q12Q15Q13O1Q15Q13Q12f0Q1?Q12f0f0i2?1ii2@3w_si2A3w_ci2B3w_rn0112?00013012@12A12BS1qg01=SS1rg01>oS1sg01@KS1tf?g01AjS1ug01BJS1vf?O1Q1JfFO1O2O2S1wO1g01CfS1xQ1wO1g01EBS1yQ1wO1g01F]S1zQ1wO1Q1vQ1wO1g01H9S1{g000oS1|g01INS1}f?O1Q1JfFO1O2O1g01JjS1~Q1wO1g01LDS20Q1wO1g01M_S21Q1wO1O9Q1rQ1sQ1tf@Q1uQ1vf@O1Q1JfGO1O2O2S22O1Q1xQ22O1Q1yQ22O1Q1zQ22O1Q1vQ22O1Q1{Q1|Q1}f@O1Q1JfGO1O2O1Q1~Q22O1Q20Q22O1Q21Q22O1O9n1011200003201201211112121126121i2C1epB012CQ1kQ1nf0O6Q14Q12Q1jfKO3Q1pQ15Q13O1Q11Q15Q13O1Q15Q13Q11f0Q1?Q11f0f1n0112?00013012@12A12BS23fSfTn1011200003201201211012120126121pB012CQ18Q13Q1GQ17Q1HfRQ1AfEO1O2fQQ1If>Q1JfEO1O2O3O3Q18Q13fOQ1iO3f1O6Q14Q11fQfMO3Q1pQ15Q13O1Q10Q15Q13O1Q15Q13Q10f0Q1?Q10f0f2n0112?00013012@12A12BS24g01O:S25g01P^S26g01R:S27fUg01SXS28Q1<g01TnS29fUO1g01VJS2:fUO1g01WfS2;Q1AfHO1O1O4O2S2<O1g01Y;S2=Q2<O1g01ZWS2>Q2<O1g01\3S2?Q2<O1g01]SS2@Q2<O1g01_0S2AQ2<O1g01`LS2BQ2<O1g01aiS2CQ2<O1g01cFS2DQ2<O1g01dbS2EQ2<O1g01f?S2FQ2<O1g01g\S2GQ2<O1g01i9S2HQ2<O1g01jVS2IQ2<O1g01l4S2JQ2<O1g01mVS2KQ2<O1g01o2S2LQ2<O1g020NS2MQ2<O1g021lS2NQ2<O1g023JS2OQ2<O1Q1=Q2<O1g024gS2PQ2<O1Q1>Q2<O1g026GS2QQ2<O1g027gS2RQ2<O1g029DS2SQ2<O1g02:`S2TQ2<O1Q1{Q1MQ2:fUO1Q1BQ1DO1O2O1g02<=S2UQ2<O1Q29Q2<O1g02=YS2VQ2<O1g02?5S2WQ2<O1g02@RS2XQ2<O1g02AnS2YQ2<O1g02CJS2ZQ2<O1g02DeS2[Q2<O1g02FES2\Q2<O1g02GdS2]Q2<O1OVQ25Q26Q27fVQ28Q1<Q29fVO1Q2:fVO1Q2;Q1AfIO1O1O4O2S2^O1Q2=Q2^O1Q2>Q2^O1Q2?Q2^O1Q2@Q2^O1Q2AQ2^O1Q2BQ2^O1Q2CQ2^O1Q2DQ2^O1Q2EQ2^O1Q2FQ2^O1Q2GQ2^O1Q2HQ2^O1Q2IQ2^O1Q2JQ2^O1Q2KQ2^O1Q2LQ2^O1Q2MQ2^O1Q2NQ2^O1Q2OQ2^O1Q1=Q2^O1Q2PQ2^O1Q1>Q2^O1Q2QQ2^O1Q2RQ2^O1Q2SQ2^O1Q2TQ2^O1Q1{Q1MQ2:fVO1Q1BQ1DO1O2O1Q2UQ2^O1Q29Q2^O1Q2VQ2^O1Q2WQ2^O1Q2XQ2^O1Q2YQ2^O1Q2ZQ2^O1Q2[Q2^O1Q2\Q2^O1Q2]Q2^O1OVn1011200003201201211112121126121pB012CQ18Q13Q1GQ17Q1HfSQ1AfFO1O2S2_fRQ1If?Q1JfFO1O2O3O3Q18Q13fPQ1hO3f2O6Q14Q10Q2_fOO3Q1pQ15Q13O1Q13Q15Q13O1Q15Q13Q13f0f1Q1GQ1Gn1011200003201201211012120126121pB012CS2`Q18Q13Q1GQ17Q1HfTQ1AfGO1O2fSQ1If@Q1JfGO1O2O3O3Q18Q13fQQ17fPfOfNO3O3f3O6Q14Q13Q1GfQO3Q14Q13Q1GfRO3Q14Q10Q1HfVQ1AfIO1O2fRO3Q1:Q10Q1HfWQ1AfJO1O2Q10Q14Q11fWfSO3Q14Q12Q1IfEQ1JfLO1O2fSO3Q14Q13Q1`f2O1Q1`fZO1O3pB1000pB1000pB0127Q14Q11fVfRO3Q14Q12Q1IfDQ1JfKO1O2fRO3Q1]Q13Q1`fYO1O2i2D3_H1pB012Di2E3_H0pB012EfSf0O6pB012;i2F2_HpB012Ff0O1i2G2H0pB212Gf0O1pB212Gf0O1pB212Gf0O1pB212GpB012;Q14Q15Q13O1Q15Q1KQ15Q13O1Q1LQ1MQ1JfCO1Q1NQ1AfCO1O1O2Q17fPfOf<O3O2Q1?Q15Q13O1f0Q1Of2f1fHf0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121Q1oO3g02ICS2aQ1ZQ1lQ1mO3Q15Q1KO1Q1]Q15Q1KO1f0O2Q14Q15Q1KO1Q2aQ1ZQ1MQ1JfEO1Q1NQ1AfEO1O1O2Q17fRfQf>O3O3f0O3Q15Q1KQ14Q15Q1KO1Q2aQ1ZQ1MQ1JfGO1Q1NQ1AfGO1O1O2Q17fTfSf@O3O3f0O3Q14Q15Q13O1Q15Q1KQ15Q13O1f1Q1?Q15Q13O1f0Q1Of2f1fMf0O4n01121000130122123124Q1QQ1Sn1011250003201201211012120126121Q18Q13fRQ17fQfPfOO3O3O3Q14Q13Q1`fRO1Q1`fVO1O3pB112;i2H2HNpB112Hf1Q1KQ1KQ1?Q14Q15Q1KO1Q2aQ1ZQ1MQ1JfKO1Q1NQ1AfKO1O1O2Q17fXfWfDO3O3S2bQ18Q1Kf1f0O3O3Q14Q15Q13O1Q1?Q15Q13O1f1Q1Of2f1fOf0O4n01121000130122123124Q18Q13fVQ17fUfTfSO3O3S2cO3Q14Q13Q1`fVO1Q1`fZO1O3S2dpB112;S2epB112HpB1121f0Q1?Q1?Q14Q15Q1KO1Q2bQ18Q1Kg00JfS2ff0O3O3Q2epB112Hf0Q10Q11Q12Q14Q15Q1KO1Q2aQ1ZQ1MQ1JfPO1Q1NQ1AfPO1O1O2Q17f]f\fIO3O3Q18Q1KQ2fQ19O3O3Q14Q15Q13O1Q1Of3f2fQf1O4Q18Q13f[Q17fZfYfXO3O3O3g02JaQ1ZQ1MQ1JfRO1Q1NQ1AfRO1O1O2f_f^fKf4f3f2f1O9Q1dQ14Q10f4f_O3Q14Q11f3f^O3O2Q1dQ14Q10f5f`O3Q14Q11f4f_O3Q14Q13Q1`f]O1Q1`faO1O3f0Q14Q10f7fbO3Q1eQ10fcQ10Q14Q15Q1KO1Q2aQ1ZQ1MQ1JfWO1Q1NQ1AfWO1O1O2Q17fdfcfPO3O3Q18Q1KQ2fQ1fO3O3Q14Q15Q13O1Q1Of1f9fXf8O4Q18Q13fbQ17faf`f_O3O3O3Q14Q11f:feO3Q14Q13Q1`fcO1Q1`fgO1O3pB1000pB112;pB112HpB0122Q14Q15Q1KO1Q2aQ1ZQ1MQ1JfVO1Q1NQ1AfVO1O1O2Q17fcfbfOO3O3Q18Q1KQ2fQ17fcf7f6O3O3O3Q14Q15Q13O1Q1Ofdf8fWf7O4Q18Q13faQ17f`f_f^O3O3O3Q14Q11f9fdO3Q1eQ11feQ11Q14Q15Q13O1Q1Ofgf0fZf:O4Q18Q13fdQ17fcfbfaO3O3O3Q14Q15Q1KO1Q2aQ1ZQ1MQ1Jf[O1Q1NQ1Af[O1O1O2Q17fhfgfTO3O3Q18Q1KQ2fQ17fhf1f;O3O3O3Q14Q13Q1`feO1Q1`fiO1O3pB112HpB112;pB0123Q14Q15Q13O1Q1OfffefYf9O4Q18Q13fcQ17fbfaf`O3O3O3Q14Q15Q1KO1Q2aQ1ZQ1MQ1JfZO1Q1NQ1AfZO1O1O2Q17fgfffSO3O3Q18Q1KQ2fQ17fgfff:O3O3O3g02LMg02LkS2gQ1Af[O1Q1FO2Q2gQ2:fhO1g004dS2hO2O2Q13Q13Q14Q15Q13O1Q13Q15Q13O1f0Q18Q13g02MHS2iQ17g02MhS2jfjg02OFS2kO2S2lg02P^S2mfig02R<S2nO2S2oQ1If=Q1Jf]O1O2S2pO3O3S2qQ13Q15Q13O1Q1@Q1MQ2SfjO1Q2TfjO1O2Q1MQ2:fjO1Q1Mg02ShS2rQ1Af]O1O1g02UMS2sQ1vQ2pO1Q1NQ1Af]O1O1S2tO2O2S2uO2O2S2vQ18Q13Q2iQ17Q2lQ2oQ1IQ2pQ2tO2S2wO3O3Q18Q13Q1GQ17g02VfS2xfjQ2uQ13Q1<Q2gQ1Af]O1Q1FO2g02XJS2yQ1<Q29fjO1Q1|Q2:fjO1Q1BQ1DO1O2O3Q2hn0100000020000O3fiQ2wO3O3n0100000020001n0100000020001Q18Q13fgQ17fffefdO3O3S2zO3Q14Q13Q1`fgO1Q1`fkO1O3pB112;f0Q14Q15Q13O1Q18Q13Q2iQ17Q2jfiQ2kO2S2{Q2mfhQ2nO2S2|Q1If<Q1Jf\O1O2S2}O3O3Q18Q13ffQ17fefdfcO3O3S2~O3Q1pQ15Q13O1Q12Q15Q13O1Q15Q13Q12f0Q1qQ1rQ1sQ1tf?Q1uQ1vf?O1Q1Jf_O1O2O2S30O1Q1xQ30O1Q1yQ30O1Q1zQ30O1Q1vQ30O1Q1{Q1|Q1}f?O1Q1Jf_O1O2O1Q1~Q30O1Q20Q30O1Q21Q30O1O9Q1rQ1sQ1tf@Q1uQ1vf@O1Q1Jf`O1O2O2S31O1Q1xQ31O1Q1yQ31O1Q1zQ31O1Q1vQ31O1Q1{Q1|Q1}f@O1Q1Jf`O1O2O1Q1~Q31O1Q20Q31O1Q21Q31O1O9n1011200003201201211112121126121pB012CQ2qQ2zf0O6Q14Q12Q2pfdO3Q1pQ15Q13O1Q11Q15Q13O1Q15Q13Q11f0Q23g02Y`S32g02[<S33flO1g02\YS34flO1g02^8S35flO1g02_XS36flO1g02a6S37flO1g02bVS38flO1g02d7S39flO1g02eWS3:flO1g02g8S3;flO1g02hUS3<flO1Q2nO;Q32Q33fmO1Q34fmO1Q35fmO1Q36fmO1Q37fmO1Q38fmO1Q39fmO1Q3:fmO1Q3;fmO1Q3<fmO1Q2nO;n1011200003201201211012120126121pB012CQ18Q13Q2iQ17Q2jfkQ2kO2S3=Q2mfjQ2nO2S3>Q1If>Q1Jf^O1O2S3?O3O3Q18Q13fhQ17fgfffeO3O3S3@f1O6Q14Q11Q3>ffO3Q1pQ15Q13O1Q10Q15Q13O1Q15Q13Q10f0Q24Q25Q2kQ2=fnO1Q2>fnO1Q2?fnO1Q2@fnO1Q2AfnO1Q2BfnO1Q2CfnO1Q2DfnO1Q2EfnO1Q2FfnO1Q2GfnO1Q2HfnO1Q2IfnO1Q2JfnO1Q2KfnO1Q2LfnO1Q2MfnO1Q2NfnO1Q2OfnO1Q1=fnO1Q2PfnO1Q1>fnO1Q2QfnO1Q2RfnO1Q2SfnO1Q2TfnO1Q2:fnO1Q2UfnO1Q29fnO1Q2VfnO1Q2WfnO1Q2XfnO1Q2YfnO1Q2ZfnO1Q2[fnO1Q2\fnO1Q2]fnO1OVQ25Q2kQ2=foO1Q2>foO1Q2?foO1Q2@foO1Q2AfoO1Q2BfoO1Q2CfoO1Q2DfoO1Q2EfoO1Q2FfoO1Q2GfoO1Q2HfoO1Q2IfoO1Q2JfoO1Q2KfoO1Q2LfoO1Q2MfoO1Q2NfoO1Q2OfoO1Q1=foO1Q2PfoO1Q1>foO1Q2QfoO1Q2RfoO1Q2SfoO1Q2TfoO1Q2:foO1Q2UfoO1Q29foO1Q2VfoO1Q2WfoO1Q2XfoO1Q2YfoO1Q2ZfoO1Q2[foO1Q2\foO1Q2]foO1OVn1011200003201201211112121126121pB012CQ18Q13Q2iQ17Q2jflQ2kO2S3AQ2mfkQ2nO2S3BQ1If?Q1Jf_O1O2S3CO3O3Q18Q13fiQ17fhfgffO3O3S3Df2O6Q14Q10Q3AfhO3Q1pQ15Q13O1Q13Q15Q13O1Q15Q13Q13f0f1Q2iQ2in1011200003201201211012120126121pB012CS3EQ18Q13Q2iQ17Q2jfmQ2kO2S3FQ2mflQ2nO2S3GQ1If@Q1Jf`O1O2S3HO3O3Q18Q13fjQ17fifhfgO3O3S3If3O6Q14Q13Q2ifjO3Q14Q13Q2ifkO3Q14Q10Q2jfoQ2kO2S3JfkO3Q1:Q10Q2jfpQ2kO2Q10Q14Q11Q2mfpQ2nO2flO3Q14Q12Q1IfEQ1JfeO1O2S3KflO3Q14Q13Q1`f2O1Q1`fsO1O3pB1000pB1000pB0127Q14Q11Q2mfoQ2nO2fkO3Q14Q12Q1IfDQ1JfdO1O2S3LfkO3Q1]Q13Q1`frO1O2pB012DpB012Eflf0O6pB012;pB012Ff0O1pB212Gf0O1pB212Gf0O1pB212Gf0O1pB212GpB012;Q14Q15Q13O1Q13Q15Q13O1Q1@Q1MQ2SfiO1Q2TfiO1O2Q1MQ2:fiO1Q1MQ2rQ1Af\O1O1Q2sQ1vQ2}O1Q1NQ1Af\O1O1S3MO2O2S3NO2O2Q18Q13Q2iQ17Q2{Q2|Q1IQ2}Q3MO2S3OO3O3Q18Q13Q1GQ17Q2xfiQ3NQ13Q1<Q2gQ1Af\O1Q1FO2Q2yQ1<Q29fiO1Q1|Q2:fiO1Q1BQ1DO1O2O3Q2hn0100000020000O3fhQ3OO3O3n0100000020001Q2~O3Q2vQ13Q13Q14Q15Q13O1Q13Q15Q13O1f0Q18Q13Q2iQ17Q3AQ3BQ1IQ3CQ1NQ1Af_O1O1S3PO2S3QO3O3S3RQ18Q13Q1GQ17Q2xflQ1MQ2rQ1Af_O1O1Q2sQ1vQ3CO1Q3PO2O2Q13Q1<Q2gQ1Af_O1Q1FO2Q2yQ1<Q29flO1Q1|Q2:flO1Q1BQ1DO1O2O3Q2hn0100000020000O3fkQ3QO3O3S3Sn0100000020001Q3DO3Q14Q13Q1`fiO1Q1`fmO1O3pB112;f0Q14Q15Q13O1Q18Q13Q2iQ17Q3=Q3>Q1IQ3?Q1NQ1Af^O1O1S3TO2S3UO3O3Q3@O3Q1pQ15Q13O1Q12Q15Q13O1Q15Q13Q12f0Q1qQ1rQ1sQ1tQ1IfAQ1JfaO1O2S3VQ1uQ1vQ3VO1S3WQ1NQ1AfaO1O1S3XO2O2S3YO1Q1xQ3YO1Q1yQ3YO1Q1zQ3YO1Q1vQ3YO1Q1{Q1|Q1}Q3VO1Q3XO2O1Q1~Q3YO1Q20Q3YO1Q21Q3YO1O9Q1rQ1sQ1tQ1IfBQ1JfbO1O2S3ZQ1uQ1vQ3ZO1S3[Q1NQ1AfbO1O1S3\O2O2S3]O1Q1xQ3]O1Q1yQ3]O1Q1zQ3]O1Q1vQ3]O1Q1{Q1|Q1}Q3ZO1Q3\O2O1Q1~Q3]O1Q20Q3]O1Q21Q3]O1O9n1011200003201201211112121126121pB012CS3^Q3RQ3Df0O6Q14Q12Q3QffO3S3_Q1pQ15Q13O1Q11Q15Q13O1Q15Q13Q11f0Q23Q32Q33fnO1Q34fnO1Q35fnO1Q36fnO1Q37fnO1Q38fnO1Q39fnO1Q3:fnO1Q3;fnO1Q3<fnO1Q2nO;Q32Q33foO1Q34foO1Q35foO1Q36foO1Q37foO1Q38foO1Q39foO1Q3:foO1Q3;foO1Q3<foO1Q2nO;n1011200003201201211012120126121pB012CQ18Q13Q2iQ17Q3FQ3GQ1IQ3HQ1NQ1Af`O1O1S3`O2S3aO3O3Q3If1O6Q14Q11Q3GfhO3Q1pQ15Q13O1Q10Q15Q13O1Q15Q13Q10f0Q24Q25Q2kQ2=fpO1Q2>fpO1Q2?fpO1Q2@fpO1Q2AfpO1Q2BfpO1Q2CfpO1Q2DfpO1Q2EfpO1Q2FfpO1Q2GfpO1Q2HfpO1Q2IfpO1Q2JfpO1Q2KfpO1Q2LfpO1Q2MfpO1Q2NfpO1Q2OfpO1Q1=fpO1Q2PfpO1Q1>fpO1Q2QfpO1Q2RfpO1Q2SfpO1Q2TfpO1Q2:fpO1Q2UfpO1Q29fpO1Q2VfpO1Q2WfpO1Q2XfpO1Q2YfpO1Q2ZfpO1Q2[fpO1Q2\fpO1Q2]fpO1OVQ25Q2kQ2=fqO1Q2>fqO1Q2?fqO1Q2@fqO1Q2AfqO1Q2BfqO1Q2CfqO1Q2DfqO1Q2EfqO1Q2FfqO1Q2GfqO1Q2HfqO1Q2IfqO1Q2JfqO1Q2KfqO1Q2LfqO1Q2MfqO1Q2NfqO1Q2OfqO1Q1=fqO1Q2PfqO1Q1>fqO1Q2QfqO1Q2RfqO1Q2SfqO1Q2TfqO1Q2:fqO1Q2UfqO1Q29fqO1Q2VfqO1Q2WfqO1Q2XfqO1Q2YfqO1Q2ZfqO1Q2[fqO1Q2\fqO1Q2]fqO1OVn1011200003201201211112121126121pB012CQ18Q13Q2iQ17Q2jfnQ2kO2S3bQ2mfmQ2nO2Q1IQ3VQ3XO2S3cO3O3Q18Q13fkQ17fjfifhO3O3S3df2O6Q14Q10Q3bfjO3Q1pQ15Q13O1Q13Q3EQ18Q13Q2iQ17Q3JQ2mfnQ2nO2Q1IQ3ZQ3\O2S3eO3O3Q18Q13flQ17fkfjfiO3O3S3ff3O6Q14Q13Q2iflO3Q14Q13Q2ifmO3Q14Q10Q2jfqQ2kO2fmO3Q1:Q10Q2jfrQ2kO2Q10Q14Q11Q2mfrQ2nO2fnO3Q14Q12Q1IQ1IfGQ1JfgO1O2Q1NQ1AfgO1O1S3gO2fnO3Q14Q13Q1`f2O1Q1`fuO1O3pB1000S3hpB1000pB0127Q14Q11Q2mfqQ2nO2fmO3Q14Q12Q1IQ1IfFQ1JffO1O2Q1NQ1AffO1O1O2fmO3S3iQ1]Q13Q1`ftO1O2pB012DpB012Efnf0O6pB012;pB012Ff0O1pB212Gf0O1pB212Gf0O1pB212Gf0O1pB212GpB012;Q14Q15Q13O1Q18Q13Q1GQ17Q2xfkQ1MQ2rQ1Af^O1O1Q2sQ1vQ3?O1Q3TO2O2Q13Q1<Q2gQ1Af^O1Q1FO2Q2yQ1<Q29fkO1Q1|Q2:fkO1Q1BQ1DO1O2O3Q2hn0100000020000O3fjQ3UO3O3Q3@O3Q1pQ15Q13O1Q12Q3^Q3SQ3Df0O6Q3_Q1pQ15Q13O1Q11Q15Q13O1Q15Q13Q11f0Q23fnfon1011200003201201211012120126121pB012CQ18Q13Q1GQ17Q2xfmQ1MQ2rQ1Af`O1O1Q2sQ1vQ3HO1Q3`O2O2Q13Q1<Q2gQ1Af`O1Q1FO2Q2yQ1<Q29fmO1Q1|Q2:fmO1Q1BQ1DO1O2O3Q2hn0100000020000O3flQ3aO3O3Q3If1O6Q14Q11flfhO3Q1pQ15Q13O1Q10Q15Q13O1Q15Q13Q10f0Q24g02j6S3jQ3jg02jVS3kQ1<O2S3lQ1<Q10g02khS3mQ3kQ1<Q1<Q1<Q3jQ3lQ1<O2S3ni2I3lenpB112Ii2J4copypB112Ji2K4havepB112Ki2L4lenspB112Li2M1npB112MQ3mQ3kQ1<Q1<Q1<Q3mQ3nf4g02lGS3oQ3lQ1<Q3oQ3kQ1<f3f2O4f1O4Q13Q3ng02lgQ2gf2Q2hO2O1f6f0Q28Q1<f4f3Q2;f1O1O4Q1{Q1Mf3Q1BQ1DO1O2O1Q1{Q1|f2Q1BQ1DO1O2O1f1O5Q3oQ3lQ1<Q3oQ3kQ1<f4f3O4f2O4n0100000020000i2N2n'n0112M0002001012NpB012IpB012JpB012KpB012LpB012Mi2O4lrepp?100012OS3pQ1<Q3mQ1<Q1<Q13Q1<Q1<Q13Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<fcQ2hg02mEQ1<f0Q1Bg02mjf1O1O1S3qQ3qQ2hi2P1pi2Q2p0n0112P00031012Q1012Q00S3rg00=TS3sg02nLf0O1O1S3ti2R1zn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ1<Q1<Q1Bg00LnS3uQ3uQ3uQ3uQ3uQ3uQ3uQ3uQ3uQ3uQ3uQ3uQ3uQ3uQ3uQ1DO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3vQ2hg02o1S3wg02oOf1f0O2O1Q3wg0301S3xg030RS3yf1O1g0310S3zf0O1O2O1i2S1bn0112S0003001012S1012SS3{Q1<Q1<Q3vQ2hQ3wQ3xQ3yf0O1Q3zf1O1O2O1Q3sg031Tg0328Q3zf1O1Q3zf0O1O2O1O1n0112S0003001012S1012SS3|n011200003001012010120Q1<Q13Q1FQ1GQ2iQ2ii2T1yn0112T0003001012P1012PS3}Q1<Q13Q1FQ2ig032Wf1f0O2S3~Q2ii2U1qn0112T0003001012U1012QS40Q1<Q13Q1FQ2iQ2iQ3~n0112T0003001012Q1012US41n011250003001012P1012PQ1BQ3uQ1DO1O1S42Q13Q1<Q2gQ1AfcO1Q1BQ3uQ1EO1O1S43O2Q42Q1BQ3uQ3uQ1CQ1DO1O1O1O1S44n0100000020000n0100000020000Q2sQ1vQ1IfCQ1JfcO1O2O1Q1NQ1AfcO1O1O2S45Q1<Q1<Q2sQ1vQ3LO1Q1NQ1AfdO1O1S46O2S47Q2rQ1AfdO1O1S48Q1Bg0338f1f0O2S49O1S4:g033YS4;f1f0O2S4<i2V2y'n0112T0003001012V1012VQ1<Q1<Q47Q48Q4;f0f1O2S4=Q3sQ49O1S4>n0112T0003001012V1012Vi2W2x'n011250003001012W1012WQ1Yg034:S4?f0O1Q1Yn0112R0003001012P1012PQ29fpO1Q2:fpO1Q1MQ2rQ1AfcO1O1Q45O2Q13Q1<Q2gQ1AfcO1Q1FO2Q2yQ1<Q29fpO1Q1|Q2:fpO1Q1BQ1DO1O2O3Q2hn0100000020000O5Q3jQ3kQ1<Q10f1g034^S4@Q27ftf1O2f0O2n200112P00012012L12Kn200112500012012P12RQ3jQ3lQ1<Q10Q3pQ1<Q3mQ1<Q1<Q13Q1<Q1<Q13Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<fdQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3rQ3tn0112R0003001012P1012PQ2hQ3{Q3|n011200003001012010120Q3}Q40Q41n011250003001012P1012PQ42Q13Q1<Q2gQ1AfdO1Q43O2Q42Q44n0100000020000n0100000020000Q47Q1<Q1<Q2sQ1vQ3KO1Q1NQ1AfeO1O1S4AO2S4BQ2rQ1AfeO1O1S4CQ4:Q4<n0112T0003001012V1012VQ1<Q1<Q4BQ4CQ4=Q4>n0112T0003001012V1012Vn011250003001012W1012WQ1YQ4?f0O1Q1Yn0112R0003001012P1012PQ29fqO1Q2:fqO1Q1MQ48Q47O2Q13Q1<Q2gQ1AfdO1Q1FO2Q2yQ1<Q29fqO1Q1|Q2:fqO1Q1BQ1DO1O2O3Q2hn0100000020000S4DO5Q3jQ3kQ1<Q10f1Q4@Q27fuf1O2f0O2n200112P00012012L12Kn200112500012012P12Rn1011200003201201211112121126121pB012CQ18Q13Q1GQ17Q2xfnQ1MQ2rQ1AfaO1O1S4EQ2sQ3WQ3XO2O2Q13Q1<Q2gQ1AfaO1Q1FO2Q2yQ1<Q29fnO1Q1|Q2:fnO1Q1BQ1DO1O2O3Q2hn0100000020000S4FO3fmQ3cO3O3Q3df2O6Q14Q10Q2xfnQ1MQ4EQ2sQ1uQ1vfAO1Q1JfaO1O2Q3XO2O2Q4FO3fjO3Q1pQ15Q13O1Q13Q2`Q18Q13Q1GQ17Q2xfoQ1MQ2rQ1AfbO1O1Q2sQ3[Q3\O2O2Q13Q1<Q2gQ1AfbO1Q1FO2Q2yQ1<Q29foO1Q1|Q2:foO1Q1BQ1DO1O2O3Q2hn0100000020000O3fnQ3eO3O3Q3ff3O6Q14Q13Q1GflO3Q14Q13Q1GfmO3Q14Q10Q2xfqQ1MQ48Q2sQ1uQ1vfDO1Q1JfdO1O2Q46O2O2Q4DO3fmO3Q1:Q10Q2xfrQ1MQ4CQ2sQ1uQ1vfEO1Q1JfeO1O2Q4AO2O2Q13Q1<Q2gQ1AfeO1Q1FO2Q2yQ1<Q29frO1Q1|Q2:frO1Q1BQ1DO1O2O3Q2hn0100000020000O3Q10Q14Q11frfnO3Q3hpB1000pB0127Q14Q11fqfmO3Q3ig036<g037^Q1MQ2rQ1AfgO1O1Q2sQ1uQ1vfGO1Q1JfgO1O2Q3gO2O2S4GO1Q29ftO1Q2:ftO1Q4GQ13Q1<Q2gQ1AfgO1Q1FO2Q2yQ1<Q29ftO1Q1|Q2:ftO1Q1BQ1DO1O2O3Q2hn0100000020000S4HO5Q3nQ3jQ3lQ1<Q14Q13Q1`Q3jQ3lQ1<Q10f0Q3jQ3kQ1<Q10f1Q4@Q27fzf1O2f0O2n200112P00012012L12Kn200112500012012P12RO1Q1`fvO1O3f0Q3lQ3jQ3kQ1<Q1<Q14Q13Q1`Q3jQ3kQ1<Q10f1Q4@Q27f|f1O2f0O2n200112P00012012L12KO1Q1`fzO1O3pB112Rf0Q3kQ1<Q1<Q1]Q13Q1`f}O1O2i2X2cppB012Xi2Y1hpB012Yi2Z1lpB012Zf1f0O2n200112P00012012012RpB012Pf1f0O2n200112P00012012P12RpB212PQ14Q13Q1`Q2xftQ4GQ4HO3O1Q1`ftO1O3epB012DpB012Efnf0O6pB012;pB012Ff0O1pB212Gf0O1pB212Gf0O1pB212Gf0O1pB212GpB012;n0112S01020101f1O1i2[2b0pB212[pB012;n0112S01020101f2O1pB212[pB012HpB012;f:f0f1f2O8pB012GpB012;pB012Hf8f0f5f4O8pB012Gf1f0O2n2001000000121000000pB2120pB012;pB012HpB0124pB0123pB0122f2f1f0O3n0112?01013112@12A12BpB0121i2\1un0112\010101pB0120f1f0O2Q1?Q14Q15Q1KO1Q2aQ1ZQ1MQ1JfHO1Q1NQ1AfHO1O1O2Q17fUfTfAO3O3Q1PQ1Kf0O2O3Q14Q15Q13O1Q1PQ13f1O2S4IQ18Q13fSQ17fRfQfPO3O3O3Q1:Q15Q13O1Q1PQ13f2O2S4JQ15Q13O1Q15Q13p-0f0g00TDS4Kg038>S4LQ4Kn1011200003201201211012120126121pB012CS4Mg038ZS4NQ18Q13fTQ17fSfRfQO3O3f0O6Q4Kg0396S4OQ14Q13Q1`fTO1Q1`fXO1O3f0O2pB212GpB012;pB012HpB0121f0O1Q1<Q1?Q14Q15Q1KO1Q2aQ1ZQ1MQ1JfJO1Q1NQ1AfJO1O1O2Q17fWfVfCO3O3Q1RQ1Kf1f0O3O3Q14Q15Q13O1Q1RQ13f2f1O3S4PQ18Q13fUQ17fTfSfRO3O3O3Q1:Q15Q13O1Q1RQ13f3f2O3S4QQ15Q13O1Q15Q13p-0f0Q4KQ4KQ4Ln1011200003201201211012120126121pB012CS4RQ4NQ2cf0O6Q4KQ4OQ2df0O2pB212GpB012;pB012HpB0121pB0126f1f0O2n1011200103211201211112121126121f0f2O2pB212HpB2120pB012;n0112S01020101f2O1pB212[pB012<pB012;f:f0f1f2O8pB012GpB012;pB012<f8f0f5f4O8pB012Gf1f0O2n2001000000121000000pB2120pB012;pB012<i2]2r0pB012]pB012>pB012=f2f1f0O3n0112?01013112@12A12BpB0121pB012:f1f0O2Q1?Q14Q15Q1<O1Q1WQ1ZQ1=f<O1Q1[Q1>f<O1O1Q1JQ1aO5Q1PQ1<f0O2O3Q14Q15Q13O1Q4IQ18Q13f:Q1^O3O3Q1:Q15Q13O1Q4JQ4MQ4NQ18Q13f;Q17f:f9f8O3O3f0O6Q4KQ4OQ14Q13Q1`f;O1Q1`f?O1O3f0O2pB212GpB012;pB012<pB0121f0O1Q1<Q1?Q14Q15Q1<O1Q1WQ1ZQ1=f>O1Q1[Q1>f>O1O1Q1JQ17f>f=f<O3O5Q1RQ1<f1f0O3O3Q14Q15Q13O1Q4PQ18Q13f<Q1_O3O3Q1:Q15Q13O1Q4QQ4RQ4NQ1bf0O6Q4KQ4OQ1cf0O2pB212GpB012;pB012<pB0121pB0126f1f0O2n1011200103211201211112121126121f0f2O2pB212<pB2120pB212;pB012;pB0129pB0128pB0127pB012Si2^1rpB012^i2_1cpB012_i2`1spB012`o").
Qed.
Lemma codelens_while_leave_okb : forall k s c r (u : unit) s1 c1 r1,
  codelens_while k (mkW s c r) = ARun u (mkW s1 c1 r1) -> leave_okb s1 = leave_okb s.
Proof.
  induction k as [|k IH]; intros s c r u s1 c1 r1 H; destruct u.
  - rewrite codelens_while_O in H. injection H as <- _ _. reflexivity.
  - rewrite codelens_while_S in H. destruct (is_have s <? is_nlen s + is_ndist s); [| injection H as <- _ _; reflexivity].
    destruct (codelens_body (mkW s c r)) as [[|] [s' c' r'] | w | rc w] eqn:HB; [| | discriminate H | discriminate H].
    + rewrite (IH _ _ _ _ _ _ _ H). exact (codelens_body_leave_okb _ _ _ _ _ _ _ HB).
    + injection H as <- _ _. exact (codelens_body_leave_okb _ _ _ _ _ _ _ HB).
Qed.

Section Arms.

  
  Definition codelens_chain (flush : Z) (w : iw) : bool :=
    codelens_okb w && match codelens_next flush w with Some w2 => len__chain w2 | None => true end.
  
  Definition lenlens_chain (flush : Z) (w : iw) : bool :=
    lenlens_okb w && match lenlens_next w with Some w2 => codelens_chain flush w2 | None => true end.
  
  Definition table_chain (flush : Z) (w : iw) : bool :=
    match table_next w with Some w2 => lenlens_chain flush w2 | None => true end.

  
  Definition okL (flush : Z) (w : iw) : bool :=
    let s := w_s w in let m := is_mode s in
    if (m =? DICT) || (m =? MEM) || (m =? SYNC) then true
    else leave_okb s &&
      (if m =? DISTEXT then distext_chain w
       else if m =? DIST then dist_chain w
       else if m =? LENEXT then lenext_chain w
       else if m =? MATCH then match_okb s
       else if m =? LEN then len_chain w
       else if m =? LEN_ then len__chain w
       else if m =? TABLE then table_chain flush w
       else if m =? LENLENS then lenlens_chain flush w
       else if m =? CODELENS then codelens_chain flush w
       else true).
  Local Ltac xe_leaf := split; [assumption | repeat (split; [first [assumption | reflexivity] |]); first [assumption | reflexivity]].
  
  Local Ltac okL_at H Hm := unfold okL in H; cbn [w_s w_c w_r] in H; rewrite Hm in H; cbn -[leave_okb distext_chain dist_chain lenext_chain match_okb len_chain len__chain table_chain lenlens_chain codelens_chain iset_mode] in H.
  Local Ltac ok_leave := intros flush w Hm H; okL_at H Hm; first [exact H | apply andb_prop in H; exact (proj1 H)].
  Local Ltac ok_both := intros flush w Hm H; okL_at H Hm; apply andb_prop in H; exact H.

  
  Lemma okL_plain : forall flush s c r m,
    is_mode s = m ->
    In m [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; TYPE; TYPEDO; STORED; COPY_; COPY; LIT; CHECK; LENGTH; DONE; BAD] ->
    okL flush (mkW s c r) = leave_okb s.
  Proof.
    intros flush s c r m Hm Hin. unfold okL. cbn [w_s w_c w_r]. rewrite Hm. cbn in Hin.
    repeat (destruct Hin as [<-|Hin]; [cbn -[leave_okb]; apply Bool.andb_true_r|]). destruct Hin.
  Qed.
  Local Ltac inm := cbn; repeat (first [left; reflexivity | right]).

  
  Lemma okL_type1 : forall flush s c' r', okL flush (mkW (iset_mode (iset_check s 1) TYPE) c' r') = true.
  Proof.
    intros. rewrite (okL_plain flush (iset_mode (iset_check s 1) TYPE) c' r' TYPE eq_refl ltac:(inm)).
    unfold leave_okb. cbn [is_wrap is_flags is_check iset_mode iset_check]. rewrite Bool.orb_true_iff. right. reflexivity.
  Qed.

  
  Lemma okL_carry : forall flush s c r s' c' r' m m',
    is_mode s = m -> okL flush (mkW s c r) = true ->
    In m [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; TYPE; TYPEDO; STORED; COPY_; COPY; LIT; CHECK; LENGTH; DONE; BAD] ->
    is_mode s' = m' ->
    In m' [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; TYPE; TYPEDO; STORED; COPY_; COPY; LIT; CHECK; LENGTH; DONE; BAD] ->
    is_wrap s' = is_wrap s -> is_flags s' = is_flags s -> is_check s' = is_check s ->
    okL flush (mkW s' c' r') = true.
  Proof.
    intros flush s c r s' c' r' m m' Hm H Hin Hm' Hin' E1 E2 E3.
    rewrite (okL_plain flush s c r m Hm Hin) in H. rewrite (okL_plain flush s' c' r' m' Hm' Hin').
    unfold leave_okb in *. rewrite E1, E2, E3. exact H.
  Qed.
  Lemma hcrc_on_flags : forall s, hcrc_on s = true -> (is_flags s =? 0) = false.
  Proof.
    intros s H. unfold hcrc_on in H. apply andb_prop in H. destruct H as [H _].
    apply Z.eqb_neq. intros E. rewrite E in H. discriminate H.
  Qed.
  Lemma flags_deflated_nz : forall f, Z.land f 255 = Z_DEFLATED -> (f =? 0) = false.
  Proof. intros f H. apply Z.eqb_neq. intros E. rewrite E in H. cbv in H. discriminate H. Qed.
  
  Lemma okL_hcrc : forall flush s s' c' r' m', hcrc_on s = true -> is_mode s' = m' ->
    In m' [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; TYPE; TYPEDO; STORED; COPY_; COPY; LIT; CHECK; LENGTH; DONE; BAD] ->
    is_flags s' = is_flags s -> okL flush (mkW s' c' r') = true.
  Proof.
    intros flush s s' c' r' m' Hon Hm' Hin' E2. rewrite (okL_plain flush s' c' r' m' Hm' Hin').
    unfold leave_okb. rewrite E2, (hcrc_on_flags s Hon). cbn [negb]. rewrite Bool.orb_true_r. reflexivity.
  Qed.
  Local Ltac carry m m' := intros; eapply (okL_carry _ _ _ _ _ _ _ m m'); [eassumption | eassumption | inm | reflexivity | inm | reflexivity | reflexivity | reflexivity].
  Local Ltac hcarry m' := intros; eapply (okL_hcrc _ _ _ _ _ m'); [eassumption | reflexivity | inm | reflexivity].

  
  Lemma leave_okb_same : forall s s', is_wrap s' = is_wrap s -> is_flags s' = is_flags s -> is_check s' = is_check s ->
    leave_okb s' = leave_okb s.
  Proof. intros s s' E1 E2 E3. unfold leave_okb. rewrite E1, E2, E3. reflexivity. Qed.
  Local Ltac okL_goal m := unfold okL; cbn [w_s w_c w_r]; rewrite m; cbn -[leave_okb distext_chain dist_chain lenext_chain match_okb len_chain len__chain table_chain lenlens_chain codelens_chain iset_mode].

  
  Lemma distext_next_facts : forall w w2, distext_next w = Some w2 ->
    is_mode (w_s w2) = MATCH /\ leave_okb (w_s w2) = leave_okb (w_s w).
  Proof.
    intros [s c r] w2 H. unfold distext_next in H. cbn [w_s w_c w_r] in H.
    destruct (is_extra s =? 0); [injection H as <-; split; reflexivity|].
    destruct (NEEDBITS (is_extra s) (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1]; try discriminate H.
    injection H as <-. split; reflexivity.
  Qed.
  Lemma dist_next_facts : forall w w2, dist_next w = Some w2 ->
    is_mode (w_s w2) = DISTEXT /\ leave_okb (w_s w2) = leave_okb (w_s w).
  Proof.
    intros [s c r] w2 H. unfold dist_next in H. cbn [w_s w_c w_r] in H.
    destruct (DECODE1 (is_distcode s) (is_distbits s) (mkW s c r)) as [last [s1 c1 r1] | w1 | rc w1]; try discriminate H.
    assert (TL : forall h rt sb, dist_tailnext s c h rt sb = Some w2 -> is_mode (w_s w2) = DISTEXT /\ leave_okb (w_s w2) = leave_okb s).
    { intros h rt sb X. unfold dist_tailnext in X. destruct (negb (Z.land (code_op h) 64 =? 0)); [discriminate X|]. injection X as <-. split; reflexivity. }
    destruct (dist_two (code_op last)); [| exact (TL _ _ _ H)].
    destruct (DECODE2 (is_distcode s) last (mkW s c r1)) as [here [s2 c2 r2] | w1 | rc w1]; try discriminate H. exact (TL _ _ _ H).
  Qed.
  Lemma lenext_next_facts : forall w w2, lenext_next w = Some w2 ->
    is_mode (w_s w2) = DIST /\ leave_okb (w_s w2) = leave_okb (w_s w).
  Proof.
    intros [s c r] w2 H. unfold lenext_next in H. cbn [w_s w_c w_r] in H.
    destruct (is_extra s =? 0); [injection H as <-; split; reflexivity|].
    destruct (NEEDBITS (is_extra s) (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1]; try discriminate H.
    injection H as <-. split; reflexivity.
  Qed.
  Lemma len_next_facts : forall w w2, len_next w = Some w2 ->
    is_mode (w_s w2) = LENEXT /\ leave_okb (w_s w2) = leave_okb (w_s w).
  Proof.
    intros [s c r] w2 H. unfold len_next in H. cbn [w_s w_c w_r] in H.
    destruct ((6 <=? ir_have r) && (258 <=? ir_left r) && (ir_bits r <? 8)); [discriminate H|].  
    assert (TL : forall h rt sb, is_wrap sb = is_wrap s -> is_flags sb = is_flags s -> is_check sb = is_check s ->
              len_tailnext c h rt sb = Some w2 -> is_mode (w_s w2) = LENEXT /\ leave_okb (w_s w2) = leave_okb s).
    { intros h rt sb E1 E2 E3 X. unfold len_tailnext in X. cbv zeta in X.
      destruct ((code_op h =? 0) || negb (Z.land (code_op h) 32 =? 0) || negb (Z.land (code_op h) 64 =? 0)); [discriminate X|].
      injection X as <-. split; [reflexivity|]. cbn [w_s]. apply leave_okb_same; cbn; assumption. }
    destruct (DECODE1 (is_lencode s) (is_lenbits s) (mkW (iset_back s 0) c r)) as [last [s1 c1 r1] | w1 | rc w1]; try discriminate H.
    destruct (len_two (code_op last)); [| exact (TL last r1 (iset_back s 0) eq_refl eq_refl eq_refl H)].
    destruct (DECODE2 (is_lencode s) last (mkW (iset_back s 0) c r1)) as [here [s2 c2 r2] | w1 | rc w1]; try discriminate H.
    exact (TL here (ddrop r2 (code_bits last)) (addback (iset_back s 0) (code_bits last)) eq_refl eq_refl eq_refl H).
  Qed.
  Lemma table_next_facts : forall w w2, table_next w = Some w2 ->
    is_mode (w_s w2) = LENLENS /\ (leave_okb (w_s w) = true -> leave_okb (w_s w2) = true).
  Proof.
    intros [s c r] w2 H. unfold table_next in H.
    destruct (NEEDBITS 14 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1] eqn:HN; try discriminate H.
    destruct (_ || _); [discriminate H|]. injection H as <-.
    destruct (NEEDBITS_k_run 8 _ s c r s1 c1 r1 HN) as [-> ->]. split; [reflexivity | intros X; exact X].
  Qed.
  Lemma lenlens_next_facts : forall w w2, lenlens_next w = Some w2 ->
    is_mode (w_s w2) = CODELENS /\ (leave_okb (w_s w) = true -> leave_okb (w_s w2) = true).
  Proof.
    intros [s c r] w2 H. unfold lenlens_next in H.
    destruct (lenlens_while1 19 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1] eqn:HW; try discriminate H.
    cbv zeta in H.
    destruct (inflate_table CODES (is_lens (ll2 19 s1)) 0 19 (is_codes (ll2 19 s1)) 0 7 (is_work (ll2 19 s1))) as [[[[ret tbl] nxt] lb] wk].
    destruct (ret =? 0); [| discriminate H].
    apply (f_equal (fun o => match o with Some x => x | None => w2 end)) in H. cbn beta iota in H. subst w2. cbn [w_s].
    split; [reflexivity|]. intros Hl.
    rewrite (leave_okb_same (ll2 19 s1) (ll_s2 (ll_tab (ll2 19 s1) tbl nxt lb wk)) eq_refl eq_refl eq_refl).
    rewrite (ll2_leave_okb 19 s1). rewrite (lenlens_while1_leave_okb 19 s c r s1 c1 r1 HW). exact Hl.
  Qed.
  Lemma codelens_next_facts : forall flush w w2, codelens_next flush w = Some w2 ->
    is_mode (w_s w2) = LEN_ /\ (leave_okb (w_s w) = true -> leave_okb (w_s w2) = true).
  Proof.
    intros flush [s c r] w2 H. rewrite codelens_next_eq in H.
    destruct (codelens_while 321 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1] eqn:HW; try discriminate H.
    destruct (is_mode s1 =? BAD); [discriminate H|]. unfold cl_post_next in H.
    destruct (arr_get (is_lens s1) 256 =? 0); [discriminate H|].
    destruct (inflate_table LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1)) as [[[[ret tbl] nxt] lb] wk].
    destruct (negb (ret =? 0)); [discriminate H|]. cbv zeta in H.
    destruct (inflate_table DISTS _ _ _ _ _ 6 _) as [[[[ret2 tbl2] nxt2] db] wk2].
    destruct (negb (ret2 =? 0)); [discriminate H|]. destruct (flush =? Z_TREES); [discriminate H|].
    apply (f_equal (fun o => match o with Some x => x | None => w2 end)) in H. cbn beta iota in H. subst w2. cbn [w_s].
    split; [reflexivity|]. intros Hl. rewrite leave_okb_tab2. rewrite (codelens_while_leave_okb 321 s c r u s1 c1 r1 HW). exact Hl.
  Qed.
End Arms.
