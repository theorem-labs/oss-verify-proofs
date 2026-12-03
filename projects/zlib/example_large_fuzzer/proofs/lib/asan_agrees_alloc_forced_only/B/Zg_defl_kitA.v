(* reloc-zl14c 614570f76650580062d5a6956c81116e *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_defl_kitA () := "C47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Classes9MorphismsBsubrelation_properC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC46Stdlib5Lists4List2hdK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_wfC47Corelib4Init5Logic3iffC47Corelib7Classes9Morphisms@subrelation_reflC47Corelib7Classes9MorphismsFsubrelation_respectfulC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cells_bytesC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsFreflexive_proper_proxyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells<cells_wf_appC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells?cells_bytes_appC47Corelib4Init5Logic6eq_indC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem<bytes_at_appI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5CellsBcells_bytes_lengthC47Corelib7Classes9MorphismsDiff_impl_subrelationK47Corelib4Init5Logic3and01C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C47Corelib7Program6Basics4implC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsK47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00C47Corelib7Classes>Morphisms_Prop@and_iff_morphismK47Corelib4Init9Datatypes4unit01C47Corelib7Classes?RelationClasses=iff_ReflexiveI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA5LIB_AK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libAILIB_A_configuration_tableK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3mulC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula06I47Corelib4Init5Logic2or00C47Corelib5Lists7ListDef6firstnC47Corelib5Lists7ListDef5skipnc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA=ro_cells_pickC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libAHLIBC_configuration_tableI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes3nat01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA<ZA_CFG_TABLEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_defl_iface?ZA_DEFLATE_SLOWi99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA9defl_ctxG00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_spC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3powI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8dlay_okA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep:dlay_belowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7zlengthI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep7dio_sep00C56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3dinC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0C56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep7dchunksC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7fs_sizeI47Corelib4Init5Logic2ex00C47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_NIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface8in_chunkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_NOC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_tpC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface9ZA_FRAMESC56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:FRAMES_MAXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_defl_iface=ZA_DEFL_STACKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface:Z_NO_FLUSHC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface8Z_FINISHC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7Z_BLOCKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4TP_AI47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA7deflA_WC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_niC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_noC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbK46Stdlib9micromega=RingMicromega5Psatz02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem<bytes_at_nilC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep3zb8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_ioC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_isC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_iwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_ipC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_ihC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_ibC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_iSC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview8agree_ivC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep9din_agreeK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface7za_sameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit7wclientK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7aclientC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit;wclient_nilC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<wclient_consC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env<LIB_FP_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_topC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_wC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_pC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_hC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_bC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6io_imgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface6LIB_FPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8sh_apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_zoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit:shad_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout@K_HIGH_SHADOW_hiK47Corelib7Numbers7BinNums1Z03I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env6de_artC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env6de_lowc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA>deflG_W_clientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<ART_of_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4DREPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4doutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState:cs_out_revI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit3Box00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA;deflA_savedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA8denvG_AMC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env>LIB_A_of_munchK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA;deflG_W_libC46Stdlib6ZArith4Zdiv?Z_mod_plus_fullc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA>za_same_refl0Gc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA<denvG_silentC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells>cells_size_appC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>rw_cells_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA;deflG_W_zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env9denvA_retC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit<aclient_monoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA=za_same_transc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA=cfgA_cell_libC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clxCclient_static_introC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=af_acc_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit:zsh_of_accC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA5DINVAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA9defl_retAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_gpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA?rw_cells_app_r'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit5r_s11C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit5r_s10C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s9C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s7C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s6C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s5C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_raC45stdpp9bitvector;definitions9bv_signedK47Corelib4Init9Datatypes6option01C56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextK4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_pair_eq1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_pair_eq2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@Z_to_bv_lit_selfC56Stdlib6ZArith6BinInt1Z7add_0_rC4ELinuxProcessSemantics5Riscv7Prelude4sextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcK4ELinuxProcessSemantics5Riscv5Instr5instr04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA9defl_dinGC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA3DKEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells5csizeC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells6cbytesC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepK47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize04K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics5Riscv3Sem4core00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Zg_defl_kitA9ctx_geomGK4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv3Sem2w1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA;ZA_DEFL_EPI".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma ro_cells_pick : forall (m : mem) A cs pre c post, ro_cells bsegs m A cs -> cs = pre ++ c :: post ->
  ro_cells bsegs m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A cs pre c post H ->. unfold ro_cells, cells_at in H |- *.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app in H. destruct H as ((W1 & W2) & (B1 & B2)).
  rewrite (cells_bytes_length pre W1) in B2. change (c :: post) with ([c] ++ post) in W2, B2.
  rewrite cells_wf_app in W2. rewrite cells_bytes_app, bytes_at_app in B2. destruct W2 as [W2 _]. destruct B2 as [B2 _].
  split; [exact W2| exact B2].
Qed.

Definition ZA_CFG_TABLE : Z := 0xbe320.

Lemma cfgA_cell_lib : forall (m : mem) lv, LIB_A m -> 4 <= lv <= 9 -> ro_cells bsegs m (ZA_CFG_TABLE + lv * 16 + 8) [C8 (wz ZA_DEFLATE_SLOW)].
Proof.
  intros m lv LB H. pose proof (LIB_A_configuration_table m LB) as T. unfold ZA_CFG_TABLE, ZA_DEFLATE_SLOW.
  assert (C : lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]].
  - exact (ro_cells_pick m 0xbe320 _ (firstn 24 LIBC_configuration_table) _ (skipn 25 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xbe320 _ (firstn 29 LIBC_configuration_table) _ (skipn 30 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xbe320 _ (firstn 34 LIBC_configuration_table) _ (skipn 35 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xbe320 _ (firstn 39 LIBC_configuration_table) _ (skipn 40 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xbe320 _ (firstn 44 LIBC_configuration_table) _ (skipn 45 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xbe320 _ (firstn 49 LIBC_configuration_table) _ (skipn 50 LIBC_configuration_table) T eq_refl).
Qed.

Section KITG.
Variable RT : rt_sig.

Record defl_ctxG (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctxG {
  dg_lo : lo + ZA_DEFL_STACK <= bv_unsigned (r_sp r);
  dg_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dg_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  dg_los : 0x7fff7f800000 <= lo;
  dg_lay : dlay_okA haI L;
  dg_bel : dlay_below L lo (bv_unsigned (r_sp r));
  dg_io : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo;
  dg_din : din bsegs me L inp;
  dg_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  dg_sp0 : bv_unsigned (r_sp r) <= rt_sp0 RT Σ0;
  dg_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ0);
  dg_frame : exists f k, In (f, k) (rt_frames RT Σ0) /\ f <= dl_S L /\ dl_S L + 112 <= f + fs_size k - 8;
  dg_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  dg_inch : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp);
  dg_outch : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0));
  dg_fl : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK;
  dg_credit : 0 <= rt_credit RT Σ0;
  dg_tp : r_tp r = wz TP_A }.

Section CTXG.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -256).
Let DI := DINVA RT Σ0 L rest0 lo r me.
Hypothesis AF : art_facts RT.
Hypothesis CTX : defl_ctxG Σ0 L flush inp rest0 lo r me.

Lemma ctx_geomG :
  lo + 0x10800 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okA haI L /\ dlay_below L lo (bv_unsigned (r_sp r)) /\ dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Proof using CTX.
ltac2:(KReplay.run1 (kr_t_Zg_defl_kitA ()) ["KITG"; "CTXG"] "p'0h04__x1h14FRS0h27__arithh34__ffh47__sat17h58__varmaph65__with74cstrh85cstr0h95cstr1h:2Hah;4__x2h<3BELh=2CRh>3DINh?2FLh@3FRMhA3FRShB3INChC2IOhD3LAYhE2LOhF3LOShG3LOWhH2LVhI3OUChJ3SP0hK4SP16hL3TOPhM2TPhN7__sat18hO7__sat19hP1chQ1dhR1fhS1ki006dg_beli019dg_crediti026dg_dini035dg_fli048dg_framei059dg_framesi067dg_inchi075dg_ioi086dg_layi097dg_livei0:5dg_loi0;6dg_losi0<6dg_lowi0=8dg_outchi0>6dg_sp0i0?7dg_sp16i0@6dg_topi0A5dg_tpp&0p;8p;1p;2p;3p;5p;4p;Bp;<p;7g012gR0k802Tg003Dj10Tg00Vhj16Tg00Unj14Tg00KQR1j22Tg003ij1HTg014Qj1_Tg0162j2\Tg00VLR2j21Tg016\j2UTg0179j2uTg018]j3pTg01:Aj2lTg004Gj1OTg00D\j2MTg00G;R3j1BTg01;aj5eTg00F`j27Tg01=Dj2aTg007Mj35Tg01=dj4^Tg01?Aj2]Tg01@bj2LTg01A?j2KTg01A_j1[Tg01C@j3GTg01CWj2ZTg01E9j4YTg01EYj2XTg01G=j1WTg01HZj1VTg01J<j2JTg01JVj2TTg01JmR4j2STg005Lj1DTg009Kj1ITg01KGk100Tg01Lej3RTg00eDj2CTg01NJj1~Tg01Ohj2}Tg01QLj1tTg00a4j2sTg00^@j2ATg01Rmj4kTg01STj1ETg01T9j2jTg00Y?j2PTg01Tjj1iTg01UHj4hTg00Y]j1gTg00Z;j1fTg00Zfj2NTg01Ufj3@Tg00\Xj1mTg00]^j2dTg00^Zj2cTg00_Fj3bTg00_ej4qTg01VIj2rTg01W1j2QTg01WMj3`Tg01X1j3vTg00J8j4;Tg01XTlBwTg01Y:l<xTg00cYj2yTg00[Ij4zTg00d<j7{Tg00]:j8|Tf0R5#0#0p=>%05#0#0#0#0#0#0#0p=:%65#6#6#6p=9%65#6p>01%05#0#0#0p=?g00nQR6/15p=3g00T1R7P7P7g00QQR8P8P8g01Y_P3P3P3P1g01Z?f4R1f3R9f2R:g01ZbR;f1R<P5MBwp=oP7P8P4P3P2g01\HP1P9P:g01\jR2P<P5M<xp=n1y85p=8P8P<g00ljP5Czp=<P<g00hGR3g00hfR4P4g00iFR=P5g00RaF{p==P9P3P4P4P=P:P<P5G|p=Fp,3CTXp,3Σ0R3p,1LR>p,5flushR?p,3inpR@p,5rest0RAp,2loRBp,1rRCp,2meRDL02P0P3P>P?P@PAPBPCPDg00PlR0#0RE#>RF#0RG#6#0#>#:#4RH,2B%>GRI#HRJ%_C'\RK'1RL%4GRG,2KRM%4ERN%9ERO#4RP'URQ'1RR&010RS#9#9#9#0#9#9#0#>#?#:#:#4RT/1BRUg01^ORV/u>RWAp>BKRXPVP>1l8@RV%HF#ORY/MA#BRZPBDeR['7R\'7R]'7R^'7R_'7P5g01_l,2B/1K1aKGR`=586g01aX,1Mg00OLPDP>P@C^p,2RTRD/]3RMg01c='L/1B11KM1K88RM%[>9GM51ZD3Ra9GM<[]P1K87RMP8P7P<P5CY1XD3Rb3G%W>Rc,1<%?S#4,2c%V5,2<%4F'L'1'7'7XS7,J7XR8,J81MMbRb/T;RM/S2R7%D8%I875@&00>=RaV'C%DY%IY75A%~>=RaZ'Cg01da958?g01fD958?g01ge958?'C'C1}D3#3%OJ%tCg01iE,sJ35PLP_P7%BbR7%B;R_'2RL%B2RJ'1RCPMPLPbP71A87P_1A8_DoPJ1A8JDnf5RLCkRMPC%E2R2%3JRJ%EbRb%37R7%E;R;%3_R_1jKGRD%3K%3G%3`[[R`g00l>R3#IR?%D3R3P81P8:P<%i8Ch%g8Ra%f8RZ1N80R0%0I#?RI#4R>#8%0I#?RI#4RA#85@85@81N8ERE'<,=Z%m4R4%8H9@80/<E,=ZCF1dZ=R=P5P:g00mQREg00n1RY'A1c5:=5EYdAb86<CqRYb3b5b6X08X;812>A,25/1<12<H/1:[^08^;8P5PKPBfGRHO3b2b4b9b8b7b1PRP^PMPCP2PJPbP7P;P_1rNP1Q6N%3P1Q6Q[[%3NR6g01jbR^A`NP<UW:%3Q\^^:6PDP`P?P31P8<R6PaPZ%8G9@80R^%0I#>#?#:#:#:#4RI#8'<,=ZP4%8N%HO5v8,<^,=ZCFP=PYb3b5b6X08125G/1I12<G/1Q[^08P5PKPHO2b2b4bNbOb9b8b7b1PUP]PMPCP2PJPbP7P;P_PDP`P?P3P6PaPZ%8T/<0,=ZRZP4PZCFP=PYb3b5b6X0811T511T<[^08P5PBfDO2b2b4b9b8b7b1PWP\f=R\PXP[f<RBf;R8C;C;C;C;C;WMW=W?WIWBWAW@WHWJWGW>XC[X<XXDWXFUWLWKWEfAf@f?f>P\PBP8f:f9f8f7f6PLP1P9P:P<P5OBn80000000010000001B110:10?10@10;10810010710210<10>10910410510610=10310110AbQo"). Qed.

Lemma defl_dinG : forall m, rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m -> din bsegs m L inp.
Proof using CTX.
  intros m PR. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof IO as I0. io_openA I0. pose proof BEL as B0. below_openA B0. unfold USTACK_TOP in TOP. unfold zlength in *.
  destruct INC as [E|(p & k & INp & P1 & P2)]; [rewrite E; unfold din; cbn [zb8 map]; apply bytes_at_nil; lia|].
  apply (din_agree bsegs me m L inp DIN).
  intros a Ha. unfold zlength in *.
  unfold wa. apply PR.
  - right; right; left. exists p, k. split; [exact INp|]. rewrite unsigned_lit by lia. lia.
  - rewrite unsigned_lit by lia. unfold deflA_W, slow_W. cbn [outside].
    pose proof (io_io _ _ _ _ _ IO) as J0. pose proof (io_is _ _ _ _ _ IO) as J1. pose proof (io_iw _ _ _ _ _ IO) as J2. pose proof (io_ip _ _ _ _ _ IO) as J3.
    pose proof (io_ih _ _ _ _ _ IO) as J4. pose proof (io_ib _ _ _ _ _ IO) as J5. pose proof (io_iS _ _ _ _ _ IO) as J6.
    unfold apart in *. repeat split; lia.
Qed.

Lemma deflG_W_client : forall Σ c, za_same RT Σ0 Σ c -> wclient (deflA_W L rest0 lo r) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof using CTX.
  intros Σ c (LVe & FRe & SPe & _). destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV (f & k & INf & F1 & F2) FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. pose proof BEL as B0. below_openA B0. pose proof IO as I0. io_openA I0. unfold zlength in *.
  unfold deflA_W, slow_W. rewrite LVe, FRe.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [apply LV; do 4 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Aw L), 65536; split; [apply LV; do 3 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ap L), 65536; split; [apply LV; do 2 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ah L), 65536; split; [apply LV; right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ab L), 65536; split; [apply LV; left; reflexivity| lia]|].
  apply wclient_cons; [| apply wclient_nil].
  intros x Hx. destruct OUC as [E|(p & kk & INp & P1 & P2)]; [rewrite E in Hx; cbn in Hx; lia|].
  right; right; left. exists p, kk. split; [exact INp| lia].
Qed.

Lemma deflG_W_lib : forall x, in_ranges LIB_FP x -> outside (deflA_W L rest0 lo r) x.
Proof using CTX.
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  destruct (la_s _ _ LAY) as (_ & _ & _ & Hs). destruct (la_w _ _ LAY) as (_ & _ & _ & Hw). destruct (la_p _ _ LAY) as (_ & _ & _ & Hp).
  destruct (la_h _ _ LAY) as (_ & _ & _ & Hh). destruct (la_b _ _ LAY) as (_ & _ & _ & Hb). destruct (la_S _ _ LAY) as (_ & _ & _ & HS).
  pose proof (io_img _ _ _ _ _ IO) as Ho. cbn [di_top haI] in Hs, Hw, Hp, Hh, Hb, HS, Ho.
  unfold deflA_W, slow_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma deflG_W_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (deflA_W L rest0 lo r) x.
Proof using CTX.
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. pose proof (io_zo _ _ _ _ _ IO) as Z7. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6, Z7.
  pose proof (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold deflA_W, slow_W. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvG_AM : forall Σ c (m : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -256) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM). exact (deflG_W_client Σ c ZS).
Qed.

Lemma dinvG_AM : forall Σ c X spc m, DI Σ c X spc m ->
  forall m', munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c X spc m (_ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvG_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvG_silent : forall Σ c (m m' : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -256) lo -> za_same RT Σ0 Σ c ->
  munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bsegs m' (dl_S L) 14 ->
  denvA RT Σ m' L (bv_unsigned (r_sp r) + -256) lo.
Proof using AF CTX.
  intros Σ c m m' ENV ZS MU WM MI STK ZSH. pose proof (denvG_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  apply (LIB_A_of_munch m m' _ LB MU). exact deflG_W_lib.
Qed.

Lemma za_same_refl0G : za_same RT Σ0 Σ0 0.
Proof. unfold za_same. repeat split; lia. Qed.

Lemma dinvG_intro : forall m' X spc,
  denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  munch (deflA_W L rest0 lo r) me m' -> wmono bsegs me m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bsegs m' (dl_S L) 14 ->
  DREP haI bsegs m' L X -> dout bsegs m' L rest0 (ds_strm X) -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -256) (spc ++ deflA_saved r) ->
  DI Σ0 0 X spc m'.
Proof using AF CTX.
  intros m' X spc ENV MU WM MI STK ZSH DR DO RM FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (deflG_W_client Σ0 0 za_same_refl0G).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -256) with (bv_unsigned (r_sp r) + (-16) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact deflG_W_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact za_same_refl0G].
Qed.

Lemma dinvG_silent : forall Σ c X spc m m' X' spc',
  DI Σ c X spc m -> munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bsegs m' (dl_S L) 14 ->
  DREP haI bsegs m' L X' -> dout bsegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -256) (spc' ++ deflA_saved r) ->
  DI Σ c X' spc' m'.
Proof using AF CTX.
  intros Σ c X spc m m' X' spc' DI0 MU WM MI STK ZSH DR DO RM FR.
  destruct DI0 as (_ & _ & _ & _ & ENV & PR & WM0 & ZS).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - exact (denvG_silent Σ c m m' ENV ZS MU WM MI STK ZSH).
  - split; [| split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma dinvG_call : forall Σ Σ' c cost X spc m m' X' Wc,
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -256) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) Wc m m' ->
  (forall x, outside (deflA_W L rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -256 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREP haI bsegs m' L X' -> dout bsegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  DI Σ' (c + cost) X' spc m'.
Proof using AF CTX.
  intros Σ Σ' c cost X spc m m' X' Wc DI0 SZ RA ZS' PR' HWo HWf DR DO RM.
  destruct DI0 as (_ & _ & _ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split.
  - apply (rw_cells_agree bsegs m m' _ _ FR). pose proof (rw_cells_bound bsegs m _ _ FR) as B.
    rewrite cells_size_app, SZ in B |- *. change (cells_size (deflA_saved r)) with 104%nat in B |- *.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [left; unfold USTACK_TOP; lia| apply HWf; lia].
  - split; [| split; [| split]].
    + apply (denvA_ret RT AF Σ Σ' m m' L _ lo cost Wc ENV); [destruct (la_S _ _ LAY) as (_ & H8 & _); exact H8| exact RA| exact ZS'| exact PR'| |].
      * intros x Hx. apply HWo. exact (deflG_W_zsh x Hx).
      * intros x Hx. apply HWo. exact (deflG_W_lib x Hx).
    + intros a Ha Ho. destruct ZS as (LVe & FRe & SPe & _). rewrite (PR' a); [exact (PR a Ha Ho)| | apply HWo; exact Ho].
      apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r))); [exact Ha| rewrite LVe; auto| rewrite FRe; auto| lia].
    + destruct RA as (_ & _ & WM' & _). exact (wmono_trans _ _ _ _ WM0 WM').
    + exact (za_same_trans _ _ _ _ _ _ ZS ZS').
Qed.

Lemma cfgA_cell : forall Σ (m : mem) lv, ART RT Σ m -> LIB_A m -> 4 <= lv <= 9 ->
  ro_cells bsegs m (ZA_CFG_TABLE + lv * 16 + 8) [C8 (wz ZA_DEFLATE_SLOW)] /\ zsh bsegs m ZA_CFG_TABLE 20.
Proof using AF.
  intros Σ m lv HA LB H. split; [exact (cfgA_cell_lib m lv LB H)|]. unfold ZA_CFG_TABLE.
  apply (zsh_of_acc m 0xbe320 20); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 20) with 160.
  apply (af_acc_static RT AF Σ m 0xbe320 160 HA); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia].
Qed.

Lemma defl_epiG : forall Σ c (dF : deflate_state) (w : word), DKE RT Σ0 L rest0 lo r me Σ c (defl_retA RT Σ0 L inp rest0 lo r me Σ c dF w) w dF.
Proof using AF CTX.
  intros Σ c dF w. unfold DKE. cbv delta [fbw]. intros F0 fc0. intros until m'. intros DI0 SZ. unfold ZA_DEFL_EPI.
  pose proof ctx_geomG as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & _ & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (rw_cells_app_r' m' _ spc _ FR) as FRS'. rewrite SZ in FRS'. change (Z.of_nat 152) with 152 in FRS'. unfold deflA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -256 + 152) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -256)) = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. rewrite cells_size_app, SZ in FR. change (cells_size (deflA_saved r)) with 104%nat in FR.
  replace (bv_unsigned (r_sp r) + -256 + Z.of_nat (152 + 104)) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold defl_retA. do 16 eexists. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS|]. split; [exact DR|]. split; [exact (defl_dinG m' PR)| exact DOUT].
Qed.

End CTXG.
End KITG.
