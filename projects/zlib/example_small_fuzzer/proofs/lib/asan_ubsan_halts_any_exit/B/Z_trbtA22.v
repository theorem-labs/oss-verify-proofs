(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_tr_bt19p.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 GenBitlenModel GenCodesModel SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zh_kit Zlib_iface L_libA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_env Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_trcbA1 Z_trcbA4 Z_trbtA_iface
     Z_trbtA1 Z_trbtA3 Z_trbtA2 Z_trbtA7 Z_trbtA9 Z_trbtA10 Z_trbtA11 Z_trbtA_mid Z_trbtA12 Z_trbtA13 Z_trbtA_pbk Z_trbtA14 Z_trbtA19 Z_trbtA20 Z_trbtA21.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_trbtA22 () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes6option01C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C46Stdlib6ZArith:ZArith_dec;Z_lt_le_decC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notI47Corelib4Init5Logic2ex00K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr01C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z;mul_pos_posC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7fs_sizeI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModel5tsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:mat_stableC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_AsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Z_trbtA28bD_cellsK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8max_codeK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_depthC45stdpp9bitvector;definitions;bv_unsignedI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_env5denvA00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep8dlay_okA00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>GenBitlenModel7bt_safeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6ret_stC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7aclientI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6L_libA5LIB_Ac99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA22<bt_body_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface7za_sameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep7dchunksC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep4dl_SC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit3zshC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_drep6di_topC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface<af_sp0_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:af_sp0_winK47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=af_live_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModel:toff_tsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModel4toffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA129toff_mod4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid=bt_desc_factsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_trbtA_iface7bt_descC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefBuildTree1;elems_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8sd_elemsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefBuildTree1;tsize_elemsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid;SDA_A_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid5SDA_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid;sd_ml_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=sd_max_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=sd_extra_baseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface@af_client_constsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_constsC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z3divK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface>e_stack_mallocC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8entry_stC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA139btA_savedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA138bt_proA0K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_monoK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA139bt_proA16K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift9asta_evt'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit;wclient_nilC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit<wclient_consC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit<ART_of_munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC47Corelib4Init5Peano2ltC47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00C46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7call_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface?af_frames_alignC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface?af_frames_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface@af_fshadow_apartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface<af_frames_hiC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega:ZMicromega;ZArithProof03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit8shad_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview<avct_zlengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview<av32_zlengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4av32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview;av8_zlengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview3av8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview<av16_zlengthK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr@u32arr_transportC47Corelib4Init5Logic8iff_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_rangesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_env<LIB_FP_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_env>LIB_A_of_munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview8agree_ivC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit:in_live_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview;u8arr_agreeC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview;av32_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview<u32arr_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs8drv_cellC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_clx7LIB_imgC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6L_libA9LIB_A_locC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lkit;wr_at_rw_CBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacArw_cells_split_CBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac;mk_CB_cellsC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit<rw_cells_appC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit7wclientC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface@in_fframe_shadowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;ret_pc_evenC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid9sdesc_libC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA128bt_restAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid<btA_mid_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Z_trbtA74al4RC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid9btA_slotsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA117btF_sh0K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel6bt_updK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees@gen_bitlen_loop2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees:gen_bitlenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState3LenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9gen_codesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees:build_treeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7SysStep>rw_cells_wr_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit9wr_at_appC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_clxCclient_static_rangeC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface>af_frames_disjc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA22;fs_size_posC46Stdlib9micromega;ZifyClasses9and_morphC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid<shz_or_sdescC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA208gbA_pre1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA20=gbA_pre1_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid5STP_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA20:btA1_slotsK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameFstk_transport_disjointC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA208gbA_msetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA20=gbA_mset_postC47Corelib5Lists7ListDef6repeatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trkit3c2sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA20:bt_partB2AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA20?bt_partB2A_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4avctC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA197btF_sh1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA218btA_rel1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface@af_frame_releaseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8rt_allowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface4ARTMC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA218btA_rel2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA217btA_epiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit;ASTA_switchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lkit9wr_at_stkc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA228stk_joinC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit<aclient_monoC47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4av16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs;ASTA_conseqC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC47Corelib7Classes?RelationClasses;reflexivityC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS3cpsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit4u16sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr6u32arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtK46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_presK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr?u8arr_transportC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses8or_morphC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kitArw_cells_agree_nwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8arr_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees@gen_bitlen_loop1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>GenBitlenModel6gb3_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>GenBitlenModel6gb2_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z>GenBitlenModel6gb1_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame?wr_at_transportC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;Z_trbtA_mid4XP_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA199btB_slotsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS<cps_realizesI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_trbtA_iface=ZA_BUILD_TREEI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface9ZA_FRAMESC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:FRAMES_MAXC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8SEGTOP_AK46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:USTACK_TOPC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBC46Stdlib9micromega8ZifyInst7Inj_Z_ZK47Corelib4Init5Logic4True01C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA117btF_hdrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_drep4dlay00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs4TP_AK47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_trbtA_iface;ZA_BT_STACKC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_trbtA_iface:ZA_BT_COSTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA138BT_RETSMC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8RT_STACKI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Z_trbtA3:Z_PQ_STACKC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:D_libiface6LIB_FPC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_trbtA_iface;ZA_BT_PARTBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA207GB_MSETC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA207GB_PRE2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA187GC_EXITC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA217BT_FLAGC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9Z_trbtA216BT_EPIC56Stdlib6ZArith6BinInt1Z;le_preorder".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Notation WBT L T N dsc lo usp := [(lo%Z, usp%Z); (T%Z, (T + 4 * N)%Z); ((dsc + 8)%Z, (dsc + 12)%Z); (dl_As L + 2976, dl_As L + 5968)] (only parsing).

Lemma stk_join : forall (m : mem) lo mid hi, stk bsegs m lo mid -> stk bsegs m mid hi -> lo <= mid -> stk bsegs m lo hi.
Proof.
  intros m lo mid hi (A0 & A1 & A) (B0 & B1 & B) LM. split; [exact A0|]. split; [exact B1|]. intros a Ha.
  destruct (Z_lt_le_dec a mid); [apply A; lia| apply B; lia].
Qed.

Lemma fs_size_pos : forall k, 0 < fs_size k.
Proof. intros k. unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mul_pos_pos; [lia| apply Z.pow_pos_nonneg; lia]. Qed.

Section BT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM1 : stack_malloc_contract RT 1.

Local Ltac ul := repeat match goal with H : _ \/ _ |- _ => clear H end;
  unfold ZA_BT_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Definition bt_body_post (L : dlay) (s : deflate_state) (t : tree_id) (T N dsc : Z) (m' : mem) : Prop :=
  exists (FC' DL' HP' DP' BC' : arr) (HL' HM' OL' SL' mc' : Z) (hh' g0' g1' g2' g3' g4' : list byte),
    u8arr bsegs m' T (u16s (avct FC' DL' N)) /\ u32arr bsegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr bsegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells bsegs m' (dl_As L + 5300) [C4 (wz HL'); C4 (wz HM')] /\ rw_cells bsegs m' (dl_As L + 5881) (bD_cells L s OL' SL' g0' g1' g2' g3' g4')
    /\ rw_cells bsegs m' dsc [C8 (wz T); C4 (wz mc'); CB 4 hh'; C8 (wz (SDA_A t))] /\ u8arr bsegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ build_tree s t = bt_upd s t FC' DL' HP' HL' HM' DP' BC' OL' SL' mc'
    /\ arr_len FC' = N /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573 /\ arr_len BC' = 16.

Theorem bt_bodyA : forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (s : deflate_state) (t : tree_id) (lo : Z) (hh g0 g1 g2 g3 g4 : list byte),
  let T := dl_As L + toff t in let N := tsize t in let dsc := dl_As L + bt_desc t in
  fdfs_only PMc -> mat_stable PMc -> tp = wz TP_A -> a0 = wz (dl_As L) -> a1 = wz dsc ->
  u8arr bsegs m T (u16s (avct (tree_fc s t) (tree_dl s t) N)) -> u32arr bsegs m (dl_As L + 3008) (av32 (ds_heap s) 573) ->
  u8arr bsegs m (dl_As L + 5308) (av8 (ds_depth s) 573) -> rw_cells bsegs m (dl_As L + 5300) [C4 (wz (ds_heap_len s)); C4 (wz (ds_heap_max s))] ->
  rw_cells bsegs m (dl_As L + 5881) (bD_cells L s (ds_opt_len s) (ds_static_len s) g0 g1 g2 g3 g4) ->
  rw_cells bsegs m dsc [C8 (wz T); C4 (wz (max_code s t)); CB 4 hh; C8 (wz (SDA_A t))] ->
  u8arr bsegs m (dl_As L + 2976) (u16s (av16 (ds_bl_count s) 16)) ->
  arr_len (tree_fc s t) = N -> arr_len (tree_dl s t) = N -> arr_len (ds_heap s) = 573 -> arr_len (ds_depth s) = 573 -> arr_len (ds_bl_count s) = 16 ->
  denvA RT Σ m L (bv_unsigned sp) lo -> dlay_okA haI L -> lo + ZA_BT_STACK <= bv_unsigned sp -> ZA_BT_COST <= rt_credit RT Σ -> bt_safe s t ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_BUILD_TREE m)))
    (fun c => exists Σ' : rts RT,
       ASTA RT Σ' PMc (fun ms => exists (v : word) (m' : mem), ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
           /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
           /\ (forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) -> outside (WBT L T N dsc lo (bv_unsigned sp)) (bv_unsigned a) -> m' a = m a)
           /\ LIB_A m' /\ bt_body_post L s t T N dsc m') c
       /\ za_same RT Σ Σ' ZA_BT_COST).
Proof using AF SM1.
  intros until g4. intros T N dsc FDO MST ETP EA0 EA1 ARR HPA DPA GC GD Gdsc BLC LFC LDL LHP LDP LBC ENV LAY LOR CRED SAFE.
  intros TT c Hc Hk.
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  set (usp := bv_unsigned sp) in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (toff_tsize t) as Rtt. pose proof (toff_mod4 t) as Rt4. pose proof (bt_desc_facts t) as (Rdsc & Rd8). pose proof (RefBuildTree1.elems_range t) as RE. pose proof (RefBuildTree1.tsize_elems t) as EN2.
  pose proof (SDA_A_range t) as RSDA. pose proof (sd_ml_range t) as RML.
  assert (EUS : wz usp = sp) by (subst usp; apply Z_to_bv_bv_unsigned).
  pose proof (bv_unsigned_in_range 64 sp) as USPR. unfold bv_modulus in USPR. change (2 ^ Z.of_N 64) with (2^64) in USPR. fold usp in USPR.
  assert (CC : client_consts m) by (exact (af_client_consts RT AF Σ m HA)).

  assert (PRO : exists (spa : Z),
    (spa = usp - 480 \/ spa = usp - 496) /\ spa mod 32 = 0 /\
    evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (jj jk : list byte),
        ms = entry_st (wz BT_RETSM) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz 96) a1' a2' a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 F fc (e_stack_malloc 1) m1
        /\ munch [(usp - 496, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo spa
        /\ rw_cells bsegs m1 spa [CB 280 jj] /\ rw_cells bsegs m1 (spa + 280) [C8 a0; CB 88 jk]
        /\ (spa + 376 = usp - 104 \/ exists jg, rw_cells bsegs m1 (spa + 376) [CB 16 jg] /\ spa + 392 = usp - 104)
        /\ rw_cells bsegs m1 (usp + -104) (btA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_BUILD_TREE m)).
  { assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - AL; Z.div_mod_to_equations; lia).
    destruct A32 as [A0|A16].
    - exists (usp - 480). split; [left; reflexivity|]. split; [clear - A0; Z.div_mod_to_equations; lia|].
      eapply evt_mono; [eapply (bt_proA0 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m STK); [ul| ul| ul| exact A0| exact CC| exact MI]|].
      intros ms (m1 & a1' & a2' & jj & jk & -> & MU & WM & MI1 & ST1 & FRc & FRk & FRb). exists m1, a1', a2', jj, jk.
      replace (usp + -480) with (usp - 480) in * by lia. replace (usp + -200) with (usp - 480 + 280) in FRk by lia.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FRc|]. split; [exact FRk|].
      split; [left; lia| exact FRb].
    - exists (usp - 496). split; [right; reflexivity|]. split; [clear - A16; Z.div_mod_to_equations; lia|].
      eapply evt_mono; [eapply (bt_proA16 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m STK); [ul| ul| ul| exact A16| exact CC| exact MI]|].
      intros ms (m1 & a1' & a2' & jj & jk & jg & -> & MU & WM & MI1 & ST1 & FRc & FRk & FRg & FRb). exists m1, a1', a2', jj, jk.
      replace (usp + -496) with (usp - 496) in * by lia. replace (usp + -216) with (usp - 496 + 280) in FRk by lia. replace (usp + -120) with (usp - 496 + 376) in FRg by lia.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FRc|]. split; [exact FRk|].
      split; [right; exists jg; split; [exact FRg| lia]| exact FRb]. }
  destruct PRO as (spa & SPAE0 & SPA32 & W).
  assert (SPAE : usp - 496 <= spa <= usp - 480) by (clear - SPAE0; lia). clear SPAE0.

  rewrite <- EUS in Hc. to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & a1' & a2' & jj & jk & -> & MU1 & WM1 & MI1 & ST1 & P280 & PK & GAP & SAV) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1). apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
  assert (EUA : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).

  eapply (cps_realizes bsegs _ _ TT c1).
  { apply (SM1 Σ PMc (wz BT_RETSM) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz 96) a1' a2' a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 F fc m1 lo FDO MST);
      [right; right; reflexivity| rewrite ETP; reflexivity| unfold ZA_FRAMES, FRAMES_MAX in *; lia| unfold ZA_BT_COST in CRED; lia| exact ART1| exact MI1|].
    unfold call_ok. rewrite EUA. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - SPA32. Z.div_mod_to_equations. lia. }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & CR1 & F0' & F64 & FTOP).
  destruct (ASTA_unpack RT Σ1 _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WRF & WRS) & Hc2'). clear Hc2.
  rewrite EUA in ST2, PRES2.
  destruct RS2 as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
  change (fs_size 1) with 128 in WRF, WRS, FTOP. replace (128 - 8) with 120 in WRF by lia. change (128 / 8) with 16 in WRS.

  assert (FIN : In (Fr, 1%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  destruct (af_frames_align RT AF Σ1 m2 Fr 1%nat ART2 FIN) as [_ FSEG].
  destruct (af_frames_range RT AF Σ1 m2 Fr 1%nat ART2 FIN) as (_ & FLO & _ & FLIVE). change (fs_size 1) with 128 in FLO, FLIVE.
  destruct (af_fshadow_apart RT AF Σ1 m2 Fr 1%nat ART2 FIN) as [FSL FSF]. change (fs_size 1) with 128 in FSL, FSF.
  pose proof (af_frames_hi RT AF Σ1 m2 Fr 1%nat ART2 FIN) as FHI. change (fs_size 1) with 128 in FHI.
  rewrite LV1 in FSL, FLIVE. rewrite SP1 in FLO.
  assert (ESH : Z.shiftr Fr 3 + SHB = shad Fr) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ESH16 : shad (Fr + 128) = shad Fr + 16) by (rewrite (shad_add Fr 128) by (clear - F64; Z.div_mod_to_equations; lia); reflexivity).
  rewrite ESH16 in FSL, FSF.
  assert (SEPfA : Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) by (exact (FLIVE _ _ INs)).
  assert (SEPsA : dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) by (rewrite ESH; pose proof (FSL _ _ INs); lia).
  assert (SEPfs : Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) by (rewrite ESH; pose proof (FSF _ _ FIN) as X; change (fs_size 1) with 128 in X; lia).
  assert (FLOlo : Fr + 128 <= lo) by ul.
  assert (SEPf9 : Fr + 128 <= spa) by ul.
  assert (SHLO : shad Fr + 16 <= lo) by (unfold shad, SHB; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, ZA_BT_STACK, RT_STACK in *; clear - FHI FLO LOW LOR SPW SPAE; Z.div_mod_to_equations; lia).
  assert (SEPs9 : Z.shiftr Fr 3 + SHB + 16 <= spa) by (rewrite ESH; clear - SHLO LOR SPAE; unfold ZA_BT_STACK, RT_STACK in *; lia).
  assert (SH0 : 0xc09e0 <= Z.shiftr Fr 3 + SHB) by (rewrite ESH; unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (FH : Fr + 128 < 2^47) by ul. assert (F0 : SEGTOP_A <= Fr) by (exact FSEG).
  assert (LOs : dl_As L + 5968 <= lo) by ul. assert (LOt : SEGTOP_A <= lo) by ul. assert (LO : lo + Z_PQ_STACK <= spa) by (unfold Z_PQ_STACK; ul).
  assert (SP9 : dl_As L + 5968 <= spa) by ul. assert (SPH : spa + 480 <= 2^47) by ul. assert (SP8 : spa mod 8 = 0) by (clear - SPA32; Z.div_mod_to_equations; lia).
  assert (ALT : T mod 4 = 0) by (subst T; clear - Rs Rt4; Z.div_mod_to_equations; lia).

  pose proof (avct_zlength (tree_fc s t) (tree_dl s t) N ltac:(lia)) as LCT. pose proof (av32_zlength (ds_heap s) 573 ltac:(lia)) as L32.
  pose proof (av8_zlength (ds_depth s) 573 ltac:(lia)) as L8. pose proof (av16_zlength (ds_bl_count s) 16 ltac:(lia)) as L16.
  unfold bD_cells in GD.
  lazymatch type of MU1 with munch ?W1 _ _ =>
    apply (u8arr_transport bsegs W1 m m1) in ARR; [| exact MU1| exact WM1| cbn [disjoint_from]; ul];
    apply (u32arr_transport bsegs W1 m m1) in HPA; [| exact MU1| exact WM1| cbn [disjoint_from]; ul];
    apply (u8arr_transport bsegs W1 m m1) in DPA; [| exact MU1| exact WM1| cbn [disjoint_from]; ul];
    apply (u8arr_transport bsegs W1 m m1) in BLC; [| exact MU1| exact WM1| cbn [disjoint_from]; ul];
    apply (rw_cells_transport bsegs W1 m m1) in GC; [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; ul];
    apply (rw_cells_transport bsegs W1 m m1) in GD; [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; ul];
    apply (rw_cells_transport bsegs W1 m m1) in Gdsc; [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; ul] end.
  assert (LIB1 : LIB_A m1).
  { apply (LIB_A_of_munch m m1 _ LIBm MU1). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *. split; [ul| exact I]. }
  assert (AG2 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa x) -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m1 m2).
  { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) spa x) m1 m2); [intros a Ha; exact (PRES2 a Ha)| exact Hl| exact Hh| exact H]. }
  Local Ltac agl2 AG2 INs := apply AG2; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia| lia| lia].
  apply (u8arr_agree bsegs m1 m2) in ARR; [| rewrite (avct_zlength (tree_fc s t) (tree_dl s t) N) by lia; agl2 AG2 INs].
  apply (u32arr_agree bsegs m1 m2) in HPA; [| rewrite av32_length; agl2 AG2 INs].
  apply (u8arr_agree bsegs m1 m2) in DPA; [| rewrite (av8_zlength (ds_depth s) 573) by lia; agl2 AG2 INs].
  apply (u8arr_agree bsegs m1 m2) in BLC; [| rewrite (av16_zlength (ds_bl_count s) 16) by lia; agl2 AG2 INs].
  apply (rw_cells_agree_nw bsegs m1 m2) in GC; [| intros a Ha; apply PRES2; right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia].
  apply (rw_cells_agree_nw bsegs m1 m2) in GD; [| intros a Ha; apply PRES2; right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia].
  apply (rw_cells_agree_nw bsegs m1 m2) in Gdsc; [| intros a Ha; apply PRES2; right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia].
  apply (rw_cells_agree_nw bsegs m1 m2) in P280; [| intros a Ha; apply PRES2; left; cbn [cells_size csize Nat.add] in Ha; ul].
  apply (rw_cells_agree_nw bsegs m1 m2) in PK; [| intros a Ha; apply PRES2; left; cbn [cells_size csize Nat.add] in Ha; ul].
  apply (rw_cells_agree_nw bsegs m1 m2) in SAV; [| intros a Ha; apply PRES2; left; unfold btA_saved in Ha; cbn [cells_size csize Nat.add] in Ha; ul].
  assert (GAP2 : spa + 376 = usp - 104 \/ (exists jg, rw_cells bsegs m2 (spa + 376) [CB 16 jg] /\ spa + 392 = usp - 104)).
  { destruct GAP as [E|(jg & FRg & E)]; [left; exact E| right; exists jg; split; [| exact E]].
    apply (rw_cells_agree_nw bsegs m1 m2) in FRg; [exact FRg| intros a Ha; apply PRES2; left; cbn [cells_size csize Nat.add] in Ha; ul]. }
  clear GAP.
  assert (LIB2 : LIB_A m2).
  { apply (LIB_A_loc m1 m2 LIB1). intros a Ha. apply PRES2. right; left. exact (proj1 (LIB_img _ Ha)). }
  clear LIB1 AG2.

  destruct (wr_at_rw_CB m2 Fr 120 WRF ltac:(lia)) as [jF FRF]. change (Z.to_nat 120) with 120%nat in FRF.
  apply (rw_cells_split_CB bsegs _ _ [] 120 _ [] [24; 8; 32; 56]%nat) in FRF; [| reflexivity]. cbn [mk_CB_cells app] in FRF.
  lazymatch type of FRF with rw_cells _ _ _ [CB _ ?b0; CB _ ?b1; CB _ ?b2; CB _ ?b3] =>
    pose proof (proj1 (rw_cells_app m2 Fr [CB 24 b0] _) FRF) as [HDR FRF1];
    pose proof (proj1 (rw_cells_app m2 _ [CB 8 b1] _) FRF1) as [F24 FRF2];
    pose proof (proj1 (rw_cells_app m2 _ [CB 32 b2] _) FRF2) as [NCJ F64c]; clear FRF FRF1 FRF2 end.
  cbn [cells_size csize Nat.add] in F24, NCJ, F64c.
  replace (Fr + Z.of_nat 24) with (Fr + 24) in F24 by lia. replace (Fr + Z.of_nat 24 + Z.of_nat 8) with (Fr + 32) in NCJ by lia.
  replace (Fr + Z.of_nat 24 + Z.of_nat 8 + Z.of_nat 32) with (Fr + 64) in F64c by lia.
  destruct (wr_at_rw_CB m2 (shad Fr) 16 WRS ltac:(lia)) as [jS SHF]. change (Z.to_nat 16) with 16%nat in SHF.
  apply (rw_cells_split_CB bsegs _ _ [] 16 _ [] [12; 4]%nat) in SHF; [| reflexivity]. cbn [mk_CB_cells app] in SHF. rewrite <- ESH in SHF.
  rewrite <- EUA in P280. rewrite <- EUA in PK. rewrite EA0 in PK.

  assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (INs1 : In (dl_As L, 5968) (rt_live RT Σ1)) by (rewrite LV1; exact INs).
  assert (AM0 : forall m', munch (WFA L T N dsc (wz spa) Fr lo) m2 m' -> wmono bsegs m2 m' -> ART RT Σ1 m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ1 m2 m' _ lo ART2 LOW1 MU WM). rewrite EUA.
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 1%nat; split; [exact FIN| change (fs_size 1) with 128; lia]|].
    apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 1%nat; split; [exact FIN| rewrite ESH16, <- ESH; lia]|].
    apply wclient_cons; [intros x Hx; left; ul|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia| apply wclient_nil]. }

  replace (ret_pc (wz BT_RETSM)) with (wz BT_RETSM) in Hc2' by (symmetry; apply ret_pc_even; [unfold BT_RETSM; lia| reflexivity]).
  lazymatch type of SHF with rw_cells _ _ _ [CB 12 ?js; CB 4 ?js4] =>
  lazymatch type of HDR with rw_cells _ _ _ [CB 24 ?jh] =>
    pose proof (bt_restA RT AF Σ1 L LAY INs1 s t T N dsc Fr lo hh g0 g1 g2 g3 g4 jh js js4 jj jk u0 u1 u2 (wz usp) (wz spa) v1 v2 v3 v4 v5 v6 v7 s3 s4 s5 s6 s7 s8 s9 s10 u3 u4 u5 u6 gp tp F2 fc2 m2
                  ARR HPA DPA GC ltac:(unfold bD_cells; exact GD) Gdsc (sdesc_lib t m2 LIB2) HDR SHF P280 PK ltac:(rewrite EUA; exact ST2) MI2 AM0 SAFE eq_refl eq_refl eq_refl LFC LDL LHP LDP
                  Ks F0 F64 FH SEPfs SEPsA SEPfA SH0 LOs LOt ltac:(rewrite EUA; exact LO) FLOlo ltac:(rewrite ESH; exact SHLO)
                  ltac:(rewrite EUA; exact SPH) ltac:(rewrite EUA; exact SP8)) as W2 end end.
  rewrite <- EA1 in W2.
  to_cps RT AF W2 c2 Hc2' Σ1 MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & POST3 & Hc3'). clear Hc3. unfold btA_mid_post in POST3.
  destruct POST3 as (y5 & y6 & y7 & y12 & y13 & y16 & y17 & y23 & y28 & y29 & y30 & y31 & FC4 & DL4 & HP4 & DP4 & HM & mc & OL & SL & node & k0 & k1 & k2 & k3 & k4 & js4' & j8 & j352 & m3
                    & -> & MU3 & WM3 & MI3 & ST3 & SL3 & HDR3 & SHF3 & ARR3 & HPA3 & DPA3 & GC3 & GD3 & Gdsc3 & LFC4 & LDL4 & LHP4 & LDP4 & RHM & Rh1 & Rmc & RHP7 & RDL4 & RFC4 & RDP4 & ROL & RSL
                    & OK1 & OK23 & LEN15 & EBT).
  rewrite EUA in MU3, ST3, SL3.

  assert (WRSTK : wr_at bsegs m2 spa (usp - spa)).
  { rewrite EUA in P280, PK. pose proof (rw_cells_wr_at bsegs m2 _ _ 280 P280 ltac:(cbn; lia)) as W1.
    pose proof (rw_cells_wr_at bsegs m2 _ _ 96 PK ltac:(cbn; lia)) as W1k.
    pose proof (rw_cells_wr_at bsegs m2 _ _ 104 SAV ltac:(cbn; lia)) as W3.
    assert (W376 : wr_at bsegs m2 spa 376).
    { replace 376 with (280 + 96) by lia. apply (proj2 (Zh_kit.wr_at_app m2 spa 280 96 ltac:(lia) ltac:(lia))). split; [exact W1| exact W1k]. }
    destruct GAP2 as [E|(jg & FRg & E)].
    - replace (usp - spa) with (376 + 104) by lia. apply (proj2 (Zh_kit.wr_at_app m2 spa 376 104 ltac:(lia) ltac:(lia))). split; [exact W376|]. replace (spa + 376) with (usp + -104) by lia. exact W3.
    - pose proof (rw_cells_wr_at bsegs m2 _ _ 16 FRg ltac:(cbn; lia)) as W2.
      replace (usp - spa) with (376 + (16 + 104)) by lia. apply (proj2 (Zh_kit.wr_at_app m2 spa 376 (16 + 104) ltac:(lia) ltac:(lia))). split; [exact W376|].
      apply (proj2 (Zh_kit.wr_at_app m2 (spa + 376) 16 104 ltac:(lia) ltac:(lia))). split; [exact W2|]. replace (spa + 376 + 16) with (usp + -104) by lia. exact W3. }
  clear GAP2.

  assert (NOTF : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> ~ (Fr <= a < Fr + 128) /\ ~ (shad Fr <= a < shad Fr + 16)).
  { intros a [Hs|[Hcs|[(p & n & Hin & Ha)|[(f' & k' & Hin & Ha)|(f' & k' & Hin & Ha)]]]].
    - split; ul.
    - pose proof (client_static_range a Hcs). unfold shad, SHB, SEGTOP_A in *. split; [lia| Z.div_mod_to_equations; lia].
    - pose proof (FLIVE p n Hin) as X1. pose proof (FSL p n Hin) as X2. clear - Ha X1 X2. lia.
    - assert (Hin1 : In (f', k') (rt_frames RT Σ1)) by (rewrite FRS1; right; exact Hin).
      pose proof (af_frames_disj RT AF Σ1 m2 Fr 1%nat f' k' [] (rt_frames RT Σ) ART2 ltac:(rewrite FRS1; reflexivity) Hin) as D1. change (fs_size 1) with 128 in D1.
      pose proof (FSF f' k' Hin1) as D2. pose proof (fs_size_pos k') as X3. clear - Ha D1 D2 X3. lia.
    - assert (Hin1 : In (f', k') (rt_frames RT Σ1)) by (rewrite FRS1; right; exact Hin).
      pose proof (af_frames_disj RT AF Σ1 m2 Fr 1%nat f' k' [] (rt_frames RT Σ) ART2 ltac:(rewrite FRS1; reflexivity) Hin) as D1. change (fs_size 1) with 128 in D1.
      destruct (af_fshadow_apart RT AF Σ1 m2 f' k' ART2 Hin1) as [_ D2]. pose proof (D2 Fr 1%nat FIN) as D3. change (fs_size 1) with 128 in D3.
      pose proof (fs_size_pos k') as X3. clear - Ha D1 D3 X3 F64. unfold shad, SHB in *. split; [lia|]. Z.div_mod_to_equations. lia. }

  pose proof (AM0 m3 ltac:(rewrite EUA; exact MU3) WM3) as ART3.
  lazymatch type of MU3 with munch ?W3 _ _ =>
    apply (u8arr_transport bsegs W3 m2 m3) in BLC; [| exact MU3| exact WM3| cbn [disjoint_from]; clear - L16 SEPfA SEPsA LOs Rtt Rdsc Rs; lia];
    apply (rw_cells_transport bsegs W3 m2 m3) in SAV; [| exact MU3| exact WM3| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPf9 SEPs9 SP9 SPAE Rtt Rdsc Rs; lia];
    apply (rw_cells_transport bsegs W3 m2 m3) in NCJ; [| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfs FLOlo SEPfA Rtt Rdsc Rs; lia];
    apply (wr_at_transport bsegs m2 m3) in WRSTK; [| exact WM3] end.
  clear F24 F64c ST2.
  assert (LIB3 : LIB_A m3).
  { apply (LIB_A_of_munch m2 m3 _ LIB2 MU3). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold shad, SHB, SEGTOP_A in *.
    clear - H F0 ESH LOt Ks Rtt Rdsc Rs SPAE LOR LOW SPW. unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *. Z.div_mod_to_equations. lia. }

  assert (AMp1 : forall m', munch [(dl_As L + 3008, dl_As L + 5308); (bv_unsigned (wz spa) + 280, bv_unsigned (wz spa) + 288); (bv_unsigned (wz spa) + 336, bv_unsigned (wz spa) + 344)] m3 m' ->
                           wmono bsegs m3 m' -> ART RT Σ1 m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ1 m3 m' _ lo ART3 LOW1 MU WM). rewrite EUA.
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; left; ul|].
    apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
  pose proof (gbA_pre1 RT AF Σ1 L LAY INs1 t T N HM dsc mc Fr node HP4 DP4 hh j8 j352 y5 y6 y7 (wz usp) (wz spa) y12 y13 y16 y17 y23 y28 y29 y30 y31 gp tp F2 fc2 m3
                HPA3 DPA3 GC3 Gdsc3 (sdesc_lib t m3 LIB3) ltac:(rewrite EUA; exact SL3) MI3 (shz_or_sdesc RT AF Σ1 t) AMp1 ltac:(lia) ltac:(lia) ltac:(lia) LHP4 RHM Rh1 ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(clear - Rs Rd8; Z.div_mod_to_equations; lia) ltac:(rewrite EUA; clear - RSDA LOW SPW LOR SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia)
                ltac:(clear - Ks RSDA; unfold SEGTOP_A in Ks; lia) ltac:(rewrite EUA; exact SP9) ltac:(rewrite EUA; exact SPH)) as W3.
  unfold al4R in W3. to_cps RT AF W3 c3 Hc3' Σ1 MST. intros c4 Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & (z10 & z13 & m4 & -> & MU4 & WM4 & MI4 & HPA4 & GC4 & SL4 & Gdsc4) & Hc4'). clear Hc4.
  rewrite EUA in MU4, SL4. pose proof (AMp1 m4 ltac:(rewrite EUA; exact MU4) WM4) as ART4.
  lazymatch type of MU4 with munch ?W4 _ _ =>
    apply (u8arr_transport bsegs W4 m3 m4) in ARR3; [| exact MU4| exact WM4| cbn [disjoint_from]; rewrite (avct_zlength FC4 DL4 N) by lia; clear - SP9 Rtt Rs; lia];
    apply (u8arr_transport bsegs W4 m3 m4) in DPA3; [| exact MU4| exact WM4| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - SP9 Rs; lia];
    apply (u8arr_transport bsegs W4 m3 m4) in BLC; [| exact MU4| exact WM4| cbn [disjoint_from]; clear - L16 SP9 Rs; lia];
    apply (rw_cells_transport bsegs W4 m3 m4) in GD3; [| exact MU4| exact WM4| cbn [bD_cells disjoint_from cells_size csize Nat.add]; clear - SP9 Rs; lia];
    apply (rw_cells_transport bsegs W4 m3 m4) in HDR3; [| exact MU4| exact WM4| unfold btF_hdr; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPf9 Rs; lia];
    apply (rw_cells_transport bsegs W4 m3 m4) in SHF3; [| exact MU4| exact WM4| unfold btF_sh0; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPsA SEPs9 Rs; lia];
    apply (rw_cells_transport bsegs W4 m3 m4) in NCJ; [| exact MU4| exact WM4| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPf9 Rs; lia];
    apply (rw_cells_transport bsegs W4 m3 m4) in SAV; [| exact MU4| exact WM4| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SP9 SPAE Rs; lia];
    apply (wr_at_transport bsegs m3 m4) in WRSTK; [| exact WM4];
    apply (stk_transport_disjoint bsegs W4 m3 m4 lo spa) in ST3; [| exact MU4| exact WM4| cbn [disjoint_from]; clear - LOs LO Rs; lia] end.
  assert (LIB4 : LIB_A m4).
  { apply (LIB_A_of_munch m3 m4 _ LIB3 MU4). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *.
    clear - H Ks SP9 Rs SPAE LOR LOW SPW. unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *. lia. }
  clear AMp1 MI3 ART3.
  clear HDR SHF.

  assert (AMm : forall m', munch [(dl_As L + 2976, dl_As L + 3008); (bv_unsigned (wz spa) + 8, bv_unsigned (wz spa) + 328)] m4 m' -> wmono bsegs m4 m' -> ART RT Σ1 m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ1 m4 m' _ lo ART4 LOW1 MU WM). rewrite EUA.
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
  pose proof (gbA_mset RT AF Σ1 L LAY INs1 t T Fr dsc mc (ds_bl_count s) j8 j352 y6 y7 (wz usp) (wz spa) z10 z13 y16 y17 (wz (dl_As L + 3012)) (wz (T + node * 4)) (wz (dl_As L + 3008)) (wz node) y23 (wz node)
                y28 y29 y30 y31 gp tp F2 fc2 m4 BLC ltac:(rewrite EUA; exact SL4) MI4 AMm LBC ltac:(rewrite EUA; exact SP9) ltac:(rewrite EUA; exact SPH)) as W4.
  to_cps RT AF W4 c4 Hc4' Σ1 MST. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (q10 & m5 & -> & MU5 & WM5 & MI5 & BLC5 & SL5) & Hc5'). clear Hc5.
  rewrite EUA in MU5, SL5. pose proof (AMm m5 ltac:(rewrite EUA; exact MU5) WM5) as ART5.
  lazymatch type of MU5 with munch ?W5 _ _ =>
    apply (u8arr_transport bsegs W5 m4 m5) in ARR3; [| exact MU5| exact WM5| cbn [disjoint_from]; rewrite (avct_zlength FC4 DL4 N) by lia; clear - SP9 Rtt Rs; lia];
    apply (u8arr_transport bsegs W5 m4 m5) in DPA3; [| exact MU5| exact WM5| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - SP9 Rs; lia];
    apply (u32arr_transport bsegs W5 m4 m5) in HPA4; [| exact MU5| exact WM5| cbn [disjoint_from]; rewrite av32_length; clear - SP9 Rs; lia];
    apply (rw_cells_transport bsegs W5 m4 m5) in GC4; [| exact MU5| exact WM5| cbn [disjoint_from cells_size csize Nat.add]; clear - SP9 Rs; lia];
    apply (rw_cells_transport bsegs W5 m4 m5) in GD3; [| exact MU5| exact WM5| cbn [bD_cells disjoint_from cells_size csize Nat.add]; clear - SP9 Rs; lia];
    apply (rw_cells_transport bsegs W5 m4 m5) in Gdsc4; [| exact MU5| exact WM5| cbn [disjoint_from cells_size csize Nat.add]; clear - SP9 Rdsc Rs; lia];
    apply (rw_cells_transport bsegs W5 m4 m5) in HDR3; [| exact MU5| exact WM5| unfold btF_hdr; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPf9 Rs; lia];
    apply (rw_cells_transport bsegs W5 m4 m5) in SHF3; [| exact MU5| exact WM5| unfold btF_sh0; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPsA SEPs9 Rs; lia];
    apply (rw_cells_transport bsegs W5 m4 m5) in NCJ; [| exact MU5| exact WM5| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPf9 Rs; lia];
    apply (rw_cells_transport bsegs W5 m4 m5) in SAV; [| exact MU5| exact WM5| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SP9 SPAE Rs; lia];
    apply (wr_at_transport bsegs m4 m5) in WRSTK; [| exact WM5];
    apply (stk_transport_disjoint bsegs W5 m4 m5 lo spa) in ST3; [| exact MU5| exact WM5| cbn [disjoint_from]; clear - LOs LO Rs; lia] end.
  assert (LIB5 : LIB_A m5).
  { apply (LIB_A_of_munch m4 m5 _ LIB4 MU5). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *.
    clear - H Ks SP9 Rs SPAE LOR LOW SPW. unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *. lia. }
  clear AMm ART4 MI4 BLC.

  assert (AMB : forall m', munch [(T, T + 4 * N); (dl_As L + 2976, dl_As L + 3008); (dl_As L + 5881, dl_As L + 5968);
                                  (Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m5 m' -> wmono bsegs m5 m' -> ART RT Σ1 m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ1 m5 m' _ lo ART5 LOW1 MU WM).
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 1%nat; split; [exact FIN| rewrite ESH16, <- ESH; lia]|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 1%nat; split; [exact FIN| change (fs_size 1) with 128; lia]| apply wclient_nil]. }
  lazymatch type of NCJ with rw_cells _ _ _ [CB 32 ?jn] =>
    pose proof (bt_partB2A RT AF Σ1 L LAY INs1 s t T N HM mc Fr OL SL FC4 DL4 HP4 DP4 (ds_bl_count s) k0 k1 k2 k3 k4 js4' jn j352 (build_tree s t)
                  y6 y7 (wz usp) (wz spa) q10 z13 y16 y17 (wz (dl_As L + 3012)) (wz (T + node * 4)) (wz node) y23 (wz node) y28 y29 y30 gp tp F2 fc2 m5
                  ARR3 HPA4 BLC5 GC4 GD3 ltac:(rewrite EUA; exact SL5) NCJ SHF3 MI5 AMB ltac:(lia) ltac:(lia) eq_refl LFC4 LDL4 LHP4 LBC RHM Rh1 Rmc RHP7 RDL4 RFC4 ROL RSL
                  F0' F64 FH SH0 SEPfs SEPsA SEPfA ltac:(rewrite EUA; exact SP9) ltac:(rewrite EUA; exact SPH) ltac:(rewrite EUA; exact SEPf9) ltac:(rewrite EUA; exact SEPs9) ALT
                  OK1 OK23 LEN15 EBT) as W5 end.
  to_cps RT AF W5 c5 Hc5' Σ1 MST. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ1 _ _ c6 Hc6) as (ms6 & POST6 & Hc6'). clear Hc6. unfold bt_partB2A_post in POST6.
  destruct POST6 as (r1 & r5 & r6 & r7 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r22 & r23 & r24 & r25 & r26 & FC6 & DL6 & BC6 & OL6 & SL6 & e0 & e1 & e2 & e3 & e4 & jn6 & m6
                    & -> & MU6 & WM6 & MI6 & ARR6 & HPA6 & BLC6 & GC6 & GD6 & SL6' & NCJ6 & SHF6 & ER6 & LFC6 & LDL6 & LBC6).
  rewrite EUA in SL6'.

  lazymatch type of MU6 with munch ?W6 _ _ =>
    apply (rw_cells_transport bsegs W6 m5 m6) in HDR3; [| exact MU6| exact WM6| unfold btF_hdr; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPfs Rtt Rs; lia];
    apply (rw_cells_transport bsegs W6 m5 m6) in SAV; [| exact MU6| exact WM6| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SP9 SEPf9 SEPs9 SPAE Rtt Rs; lia];
    apply (rw_cells_transport bsegs W6 m5 m6) in Gdsc4; [| exact MU6| exact WM6| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPsA Rtt Rdsc Rs; lia];
    apply (u8arr_transport bsegs W6 m5 m6) in DPA3; [| exact MU6| exact WM6| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - SEPfA SEPsA Rtt Rs; lia];
    apply (wr_at_transport bsegs m5 m6) in WRSTK; [| exact WM6];
    apply (stk_transport_disjoint bsegs W6 m5 m6 lo spa) in ST3; [| exact MU6| exact WM6| cbn [disjoint_from]; clear - FLOlo SHLO ESH LOs LO Rtt Rs; lia] end.
  assert (LIB6 : LIB_A m6).
  { apply (LIB_A_of_munch m5 m6 _ LIB5 MU6). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold shad, SHB, SEGTOP_A in *.
    clear - H F0 ESH Ks Rtt Rs. Z.div_mod_to_equations. lia. }

  pose proof (btA_rel1 L T Fr mc (STP_A t) js4' j352 _ _ r1 r5 r6 r7 (wz usp) (wz spa) r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r22 r23 r24 r25 r26 (wz T) (wz mc) (wz (Fr + 32)) gp tp F2 fc2 m6
                SHF6 ltac:(unfold btF_hdr in HDR3; exact HDR3) ltac:(rewrite EUA; exact SL6') MI6 F0' F64 FH SH0 SEPfs
                ltac:(rewrite EUA; exact SP9) ltac:(rewrite EUA; exact SPH) ltac:(rewrite EUA; exact SEPf9) ltac:(rewrite EUA; exact SEPs9) Ps) as W6.
  to_cps RT AF W6 c6 Hc6' Σ1 MST. intros c7 Hc7.
  destruct (ASTA_unpack RT Σ1 _ _ c7 Hc7) as (ms7 & (r10' & m7 & -> & MU7 & WM7 & MI7 & SL7) & Hc7'). clear Hc7.
  assert (ART7 : ART RT Σ1 m7).
  { apply (ART_of_munch RT AF Σ1 m6 m7 _ lo (AMB m6 MU6 WM6) LOW1 MU7 WM7).
    apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 1%nat; split; [exact FIN| rewrite ESH16, <- ESH; lia]|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 1%nat; split; [exact FIN| change (fs_size 1) with 128; lia]| apply wclient_nil]. }
  lazymatch type of MU7 with munch ?W7 _ _ =>
    apply (rw_cells_transport bsegs W7 m6 m7) in SAV; [| exact MU7| exact WM7| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPf9 SEPs9 SPAE; lia];
    apply (wr_at_transport bsegs m6 m7) in WRSTK; [| exact WM7];
    apply (stk_transport_disjoint bsegs W7 m6 m7 lo spa) in ST3; [| exact MU7| exact WM7| cbn [disjoint_from]; clear - FLOlo SHLO ESH LOR SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia] end.

  destruct (af_frame_release RT AF Σ1 m7 Fr 1%nat (rt_frames RT Σ) ART7 FRS1) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 1) with 128 in FLP. replace (Fr + 128 - 8) with (Fr + 120) in FLP by lia. rewrite SP1 in FLB.
  pose proof (btA_rel2 L fl (Z_to_bv 8 1) T Fr r1 r5 r6 r7 (wz usp) (wz spa) r10' r12 r13 r14 r15 r16 r17 r18 r19 r20 r22 r23 r24 r25 r26 (wz T) (wz mc) (wz (Fr + 32)) gp tp F2 fc2 m7
                FLP FLC MI7 ltac:(ul) F0' FH) as W7.
  to_cps RT AF W7 c7 Hc7' Σ1 MST. intros c8 Hc8.
  destruct (ASTA_unpack RT Σ1 _ _ c8 Hc8) as (ms8 & (m8 & -> & MU8 & WM8 & MI8 & FLC8) & Hc8'). clear Hc8.
  destruct (REL m8 MU8 WM8 FLC8) as (ART8 & FRS8 & LV8 & SP8' & CR8 & AL8 & ARTM8).
  lazymatch type of MU8 with munch ?W8 _ _ =>
    apply (rw_cells_transport bsegs W8 m7 m8) in SAV; [| exact MU8| exact WM8| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - FLB LOW LOR SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia];
    apply (wr_at_transport bsegs m7 m8) in WRSTK; [| exact WM8];
    apply (stk_transport_disjoint bsegs W8 m7 m8 lo spa) in ST3; [| exact MU8| exact WM8| cbn [disjoint_from]; clear - FLB LOW LOR SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia] end.

  pose proof (btA_epi usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r1 (wz spa) r5 r6 r7 (wz spa) (wz fl) (wz Fr) r12 r13 r14 r15 r16 r17 r18 r19 r20 (wz (dl_As L + 2976)) r22 r23 r24 r25 r26
                (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) (wz T) (wz mc) (wz (Fr + 32)) gp tp F2 fc2 m8 SAV MI8 ltac:(ul) ltac:(ul)) as W8.
  to_cps RT AF W8 c8 Hc8' Σ1 MST. intros c9 Hc9.

  apply Hk. exists Σ2. split.
  2:{ unfold za_same. rewrite LV8, LV1, FRS8, SP8', SP1, CR8, CR1. unfold ZA_BT_COST. repeat split; first [reflexivity | lia]. }
  eapply ASTA_conseq; [exact (ASTA_switch RT Σ1 Σ2 _ _ c9 Hc9 AL8 ARTM8)|]. intros ms RSm. exists (wz fl), m8.
  split; [rewrite <- EUS; exact RSm|].
  split.
  { split; [exact ART8|]. split; [exact MI8|]. split.
    - apply (wmono_trans bsegs m m2 m8); [exact (wmono_trans bsegs m m1 m2 WM1 WM2)|].
      apply (wmono_trans bsegs m2 m4 m8); [exact (wmono_trans bsegs m2 m3 m4 WM3 WM4)|].
      apply (wmono_trans bsegs m4 m6 m8); [exact (wmono_trans bsegs m4 m5 m6 WM5 WM6)| exact (wmono_trans bsegs m6 m7 m8 WM7 WM8)].
    - apply (stk_join m8 lo spa usp ST3); [| ul]. pose proof (wr_at_stk m8 spa (usp - spa) WRSTK) as STu. replace (spa + (usp - spa)) with usp in STu by lia. exact STu. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (O1 & O2 & O3 & O4 & _).
    destruct (NOTF _ Ha) as [NF1 NF2]. rewrite <- ESH in NF2.
    assert (Ha1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) spa (bv_unsigned a)).
    { apply (aclient_mono _ _ usp _ _ spa _ Ha); [rewrite LV1; auto| rewrite FRS1; intros e He; right; exact He| ul]. }
    rewrite (MU8 a). 2:{ cbn [outside]. split; [| exact I]. intros Hfl. destruct Ha as [Hs|Hns]; [clear - Hs Hfl FLB LOW LOR; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia|].
         apply FLN. replace fl with (bv_unsigned a) by lia.
         destruct Hns as [H|[H|[H|H]]];
           [ right; left; exact H
           | right; right; left; rewrite LV1; exact H
           | right; right; right; left; destruct H as (f' & k' & Hin & Hx); exists f', k'; split; [rewrite FRS1; right; exact Hin| exact Hx]
           | right; right; right; right; destruct H as (f' & k' & Hin & Hx); exists f', k'; split; [rewrite FRS1; right; exact Hin| exact Hx] ]. }
    rewrite (MU7 a) by (cbn [outside]; clear - NF1 NF2; lia).
    rewrite (MU6 a) by (cbn [outside]; clear - NF1 NF2 O2 O4; lia).
    rewrite (MU5 a) by (cbn [outside]; clear - O1 O4 SPAE LOR; unfold ZA_BT_STACK, RT_STACK in *; lia).
    rewrite (MU4 a) by (cbn [outside]; clear - O1 O4 SPAE LOR; unfold ZA_BT_STACK, RT_STACK in *; lia).
    rewrite (MU3 a) by (cbn [outside]; clear - NF1 NF2 O1 O2 O3 O4 SPAE LOR; unfold ZA_BT_STACK, RT_STACK in *; lia).
    rewrite (PRES2 a ltac:(apply (aclient_mono _ _ usp _ _ spa _ Ha); [auto| auto| ul])). apply (MU1 a). cbn [outside]. clear - O1 SPAE LOR; unfold ZA_BT_STACK, RT_STACK in *. lia. }
  split; [apply (LIB_A_of_munch m6 m8 [(Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (Fr, Fr + 8); (fl, fl + 1)] LIB6);
          [intros a Ha; cbn [outside] in Ha |- *; rewrite (MU8 a ltac:(cbn [outside]; lia)); apply MU7; cbn [outside]; lia
          | intros x Hx; pose proof (LIB_FP_range x Hx) as LR; pose proof (proj1 (LIB_img _ Hx)) as CS; cbn [outside];
            split; [rewrite ESH; unfold shad, SHB; unfold SEGTOP_A in LR, F0; clear - LR F0; Z.div_mod_to_equations; lia|]; split; [unfold SEGTOP_A in *; clear - LR F0; lia|]; split; [| exact I];
            intros Hfl; apply FLN; replace fl with x by lia; right; left; exact CS]|].

  assert (FLs : dl_As L + 5968 <= fl \/ fl + 1 <= dl_As L).
  { destruct (Z_lt_le_dec fl (dl_As L)); [right; lia|]. destruct (Z_lt_le_dec fl (dl_As L + 5968)); [| left; lia].
    exfalso. apply FLN. right; right; left. apply (in_live_of _ _ _ _ INs1). lia. }
  pose proof (avct_zlength FC6 DL6 N ltac:(lia)) as LCT6. pose proof (av16_zlength BC6 16 ltac:(lia)) as L16'.
  lazymatch type of MU7 with munch ?W7 _ _ =>
    apply (u8arr_transport bsegs W7 m6 m7) in ARR6; [| exact MU7| exact WM7| cbn [disjoint_from]; clear - LCT6 SEPfA SEPsA Rtt Rs; lia];
    apply (u32arr_transport bsegs W7 m6 m7) in HPA6; [| exact MU7| exact WM7| cbn [disjoint_from]; rewrite av32_length; clear - SEPfA SEPsA Rs; lia];
    apply (u8arr_transport bsegs W7 m6 m7) in DPA3; [| exact MU7| exact WM7| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - SEPfA SEPsA Rs; lia];
    apply (u8arr_transport bsegs W7 m6 m7) in BLC6; [| exact MU7| exact WM7| cbn [disjoint_from]; clear - L16' SEPfA SEPsA Rs; lia];
    apply (rw_cells_transport bsegs W7 m6 m7) in GC6; [| exact MU7| exact WM7| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPsA Rs; lia];
    apply (rw_cells_transport bsegs W7 m6 m7) in GD6; [| exact MU7| exact WM7| cbn [bD_cells disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPsA Rs; lia];
    apply (rw_cells_transport bsegs W7 m6 m7) in Gdsc4; [| exact MU7| exact WM7| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPsA Rdsc Rs; lia] end.
  lazymatch type of MU8 with munch ?W8 _ _ =>
    apply (u8arr_transport bsegs W8 m7 m8) in ARR6; [| exact MU8| exact WM8| cbn [disjoint_from]; clear - LCT6 FLs Rtt Rs; lia];
    apply (u32arr_transport bsegs W8 m7 m8) in HPA6; [| exact MU8| exact WM8| cbn [disjoint_from]; rewrite av32_length; clear - FLs Rs; lia];
    apply (u8arr_transport bsegs W8 m7 m8) in DPA3; [| exact MU8| exact WM8| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - FLs Rs; lia];
    apply (u8arr_transport bsegs W8 m7 m8) in BLC6; [| exact MU8| exact WM8| cbn [disjoint_from]; clear - L16' FLs Rs; lia];
    apply (rw_cells_transport bsegs W8 m7 m8) in GC6; [| exact MU8| exact WM8| cbn [disjoint_from cells_size csize Nat.add]; clear - FLs Rs; lia];
    apply (rw_cells_transport bsegs W8 m7 m8) in GD6; [| exact MU8| exact WM8| cbn [bD_cells disjoint_from cells_size csize Nat.add]; clear - FLs Rs; lia];
    apply (rw_cells_transport bsegs W8 m7 m8) in Gdsc4; [| exact MU8| exact WM8| cbn [disjoint_from cells_size csize Nat.add]; clear - FLs Rdsc Rs; lia] end.
  unfold bt_body_post. exists FC6, DL6, (arr_set HP4 (HM - 1) (arr_get HP4 1)), DP4, BC6, 1, (HM - 1), OL6, SL6, mc, hh, e0, e1, e2, e3, e4.
  split; [exact ARR6|]. split; [exact HPA6|]. split; [exact DPA3|]. split; [exact GC6|]. split; [exact GD6|]. split; [exact Gdsc4|]. split; [exact BLC6|].
  split; [exact ER6|]. rewrite arr_len_set. repeat split; assumption.
Qed.
End BT.
