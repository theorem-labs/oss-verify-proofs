(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import D_rlkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Z_dresetA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateReset14.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_dresetA2 () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableI47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_dresetA7zs_rawAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z7DeflateAdeflateStateCheckC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_wrapK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leC45stdpp9bitvector;definitions;bv_unsignedI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8entry_stC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_dresetA4rk_WC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env6dpostAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env:denvA_geomC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep7dchunksC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7fs_sizeI47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes3nat02C47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA5LIB_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MStateCZ_to_bv_bv_unsignedC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6st_layI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8dlay_okA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_topC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3mulI47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep:dlay_belowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface<af_sp0_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface?af_frames_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit>fs_size_nonnegC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_SsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8sh_apartC56Stdlib6ZArith6BinInt1Z6moduloK46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit:shad_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadK47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2or01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit;wclient_nilC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<wclient_consC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit7wclientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<ART_of_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env<LIB_FP_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@af_client_constsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_dresetA5rk_w1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6I_lift9asta_evt'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_dresetA9rkA_savedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env>LIB_A_of_munchC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1ZARefDeflateInitLib3RK0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6ret_stC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7aclientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>rw_cells_agreeK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_dresetA5rk_w3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit<aclient_monoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;ASTA_conseqK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS<cps_realizesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4DSTiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5Trees7tr_initC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3DSTI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface7za_sameC46Stdlib9micromega;ZifyClasses5mkappC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsK47Corelib7Numbers7BinNums1Z01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface9ZA_FRAMESC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:FRAMES_MAXC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic4True00K46Stdlib9micromega=RingMicromega3Op201I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dlay00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4TP_AI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_dresetA;ZA_RK_STACKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_dresetA=ZA_DRESETKEEPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPK47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4dsBiK47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout@K_HIGH_SHADOW_hiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface6LIB_FPI47Corelib4Init5Logic5False00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trees_iface:ZA_TR_INITC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trees_iface?ZA_TRINIT_STACKC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA:ZA_ZCALLOCC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA9ZA_ZCFREE".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RK2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRINIT : tr_init_cpsA RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem deflateResetKeep_proofA :
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg dt : word) (p3 : list byte) (adl resv : word) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
  DSTi haI bsegs m L s -> rw_cells bsegs m (dl_S L) (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv) ->
  deflateStateCheck s = false -> 0 <= ds_wrap s <= 1 -> 0 <= ds_level s <= 9 ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_RK_STACK <= bv_unsigned sp ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DRESETKEEP m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (rk_W L lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz 0 /\ rw_cells bsegs m' (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)
                         /\ DST haI bsegs m' L (rk14 s))).
Proof.
  intros until lo. intros FDO MST -> -> ST0i ZS CHK WR LVL ENV DEPTH. intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  destruct ENV as [ART0 MI0 STK0 LOW TOP AL SP0 LV (f & k & INf & Ff1 & Ff2) ZSH FRM LIBm].
  unfold ZA_RK_STACK, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (st_lay _ _ _ _ _ _ ST0i) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 208 <= sp_) by lia.
  assert (BEL : dlay_below L lo sp_) by (unfold dlay_below; repeat split; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FRr1 & _). pose proof (fs_size_nonneg k) as FSZ.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (EU32 : bv_unsigned (wz (sp_ + -32)) = sp_ + -32) by (apply unsigned_lit; lia).

  assert (WC : wclient (rk_W L lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
  { unfold rk_W. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
  assert (AM : forall m', munch (rk_W L lo sp_) m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ m m' _ lo ART0 LOW MU WM WC)).
  assert (LIBW : forall x, in_ranges LIB_FP x -> outside (rk_W L lo sp_) x).
  { intros x Hx. pose proof (LIB_FP_range x Hx). destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in RS, HAs.
    unfold rk_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia. }

  pose proof (rk_w1 RT AF Σ L s lo sp_ ni ai ti no ao to p1 p2 msg dt p3 adl resv gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
                G_LO G_LOS G_SPH LAY BEL LOW LV AM CHK WR LVL ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                STK0 MI0 (af_client_consts RT AF Σ m ART0) ST0i ZS ZSH) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31 & F3 & fc3 & -> & MU3 & WM3 & MI3 & ST3 & FR3 & ZS3 & ZSH3 & DST3 & MT3) & Hc3'). clear Hc3.

  assert (LIB3 : LIB_A m3).
  { apply (LIB_A_of_munch m m3 _ LIBm MU3). exact LIBW. }
  assert (ENV3 : denvA RT Σ m3 L (bv_unsigned (wz (sp_ + -32))) lo).
  { rewrite EU32. constructor; try assumption.
    - exact (AM m3 MU3 WM3).
    - unfold USTACK_TOP in *. lia.
    - clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - lia.
    - exists f, k. split; [exact INf| split; [exact Ff1| exact Ff2]]. }
  eapply (cps_realizes bsegs _ _ T c3).
  { apply (TRINIT Σ PMc (wz 0x87838) (wz (sp_ + -32)) gp (wz TP_A) y5 y6 y7 (wz (dl_As L)) (wz SHB) (wz (dl_As L)) y11 y12 y13 y14 y15 y16 y17
             y18 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 F3 fc3 m3 L (set_gzhead (RK0 s) 0) lo
             FDO MST eq_refl eq_refl DST3 ENV3). rewrite EU32. unfold ZA_TRINIT_STACK, RT_STACK. lia. }
  { exact Hc3'. }
  clear Hc3'. intros c4 (Σ4 & Hc4 & SAME4).
  destruct (ASTA_unpack RT Σ4 _ _ c4 Hc4) as (ms4 & (v4 & m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & DST4) & Hc4'). clear Hc4.
  destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & fc4 & ->).
  rewrite EU32 in ST4, PRES4. rewrite (ret_pc_even 0x87838) in Hc4' by lia.
  pose proof SAME4 as (LV4 & FRS4 & SP4 & CR4).

  assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -32) x /\ outside [(lo, sp_ + -32); (dl_As L, dl_As L + DS_SIZE)] x) (bv_unsigned a) -> m4 a = m3 a)
    by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
  assert (FR4 : rw_cells bsegs m4 (sp_ + -32) (rkA_saved s2 s1 s0 ra)).
  { apply (rw_cells_agree bsegs m3 m4 _ _ FR3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| |].
    - unfold rkA_saved. cbn [cells_size csize Nat.add]. lia.
    - intros x Hx. unfold rkA_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| cbn [outside]; lia]. }
  assert (ZS4 : rw_cells bsegs m4 (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)).
  { apply (rw_cells_agree bsegs m3 m4 _ _ ZS3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| |].
    - unfold zs_rawA, zs_pub. cbn [cells_size csize Nat.add app]. lia.
    - intros x Hx. unfold zs_rawA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
      split; [right; right; right; left; exists f, k; split; [exact INf| lia]| cbn [outside]; lia]. }

  assert (LV4' : forall e, In e (dchunks L) -> In e (rt_live RT Σ4)) by (intros e He; rewrite LV4; apply LV; exact He).
  assert (LOW4 : rt_sp0 RT Σ4 - STACK_WIN <= lo) by (rewrite SP4; exact LOW).
  assert (WC4 : wclient (rk_W L lo sp_) (rt_live RT Σ4) (rt_frames RT Σ4) lo) by (rewrite LV4, FRS4; exact WC).
  assert (AM4 : forall m', munch (rk_W L lo sp_) m4 m' -> wmono bsegs m4 m' -> ART RT Σ4 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ4 m4 m' _ lo ART4 LOW4 MU WM WC4)).
  pose proof (rk_w2 RT AF Σ4 L lo sp_ gp (wz TP_A) s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LOW4 LV4'
                (tr_init (set_gzhead (RK0 s) 0)) (if ds_level (RK0 s) =? 0 then ds_matches (RK0 s) else 0) y18
                w0 w1 w2 v4 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F4 fc4 m4 MI4 AM4 ST4 DST4 MT3) as W.
  walk_cps W c4 Hc4' Σ4 MST. intros c5 Hc5. clear Hc4'.
  destruct (ASTA_unpack RT Σ4 _ _ c5 Hc5) as (ms5 & (m5 & z10 & z12 & -> & MU5 & MUa5 & WM5 & MI5 & ST5 & DST5) & Hc5'). clear Hc5.
  pose proof (AM4 m5 MU5 WM5) as ART5.
  assert (FR5 : rw_cells bsegs m5 (sp_ + -32) (rkA_saved s2 s1 s0 ra)).
  { apply (rw_cells_agree bsegs m4 m5 _ _ FR4). apply (agree_iv_of_munch _ m4 m5 _ _ MUa5); [lia| unfold rkA_saved; cbn [cells_size csize Nat.add]; lia|].
    unfold rkA_saved. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (ZS5 : rw_cells bsegs m5 (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)).
  { apply (rw_cells_agree bsegs m4 m5 _ _ ZS4). apply (agree_iv_of_munch _ m4 m5 _ _ MUa5); [lia| unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    unfold zs_rawA, zs_pub. cbn [cells_size csize Nat.add app disjoint_from]. lia. }

  pose proof (rk_w3 lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH
                (wz 0x87838) w0 w1 w2 (wz (dl_As L)) (wz SHB) z10 z12 d3 d4 d5 d6 d7 y18 w3 w4 w5 w6 ra F4 fc4 m5 MI5 FR5 ST5) as W.
  walk_cps W c5 Hc5' Σ4 MST. intros c6 Hc6. clear Hc5'.
  apply Hk. exists Σ4. split; [| exact SAME4].
  eapply ASTA_conseq; [exact Hc6|]. intros ms (e1 & e2 & e3 & e4 & e5 & e6 & e7 & -> & STK6).
  exists (wz 0), m5. split; [rewrite ESP; unfold ret_st; do 16 eexists; reflexivity|].
  split; [split; [exact ART5| split; [exact MI5| split; [exact (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM4 WM5))| exact STK6]]]|].
  split.
  { intros a Ha Ho. pose proof Ho as Ho'. unfold rk_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & _).
    assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -32) (bv_unsigned a)) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
    rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
    rewrite (PRES4 a); [| exact Ha'| cbn [outside]; repeat split; lia].
    apply MU3. exact Ho. }
  split; [reflexivity|]. split; [exact ZS5| exact DST5].
Qed.
End RK2.
