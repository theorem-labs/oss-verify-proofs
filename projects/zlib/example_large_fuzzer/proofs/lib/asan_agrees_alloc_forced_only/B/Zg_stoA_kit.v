(* reloc-zl14c da436b4493cb0dc80b5165a97a255090 *)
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
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_ifaceA Zg_readbufA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_stoA_kit () := "C46Stdlib5Lists4List2hdK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes3nat02I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dlay00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes3nat01i99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit8sto_ctxB00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1N02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_spC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8dlay_okA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep:dlay_belowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7zlengthI45stdpp9bitvector;definitions2bv00C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep7dio_sep00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3dinC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0C56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep7dchunksC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7fs_sizeI47Corelib4Init5Logic2ex00C47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_NIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface8in_chunkI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_NOC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_tpC45stdpp9bitvector;definitions7Z_to_bvC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init5Logic3and01C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface9ZA_FRAMESC56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:FRAMES_MAXK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B>Zg_defl_ifaceA<ZA_STO_STACKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4TP_AI46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA7deflA_WC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_niC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_noC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbK46Stdlib9micromega=RingMicromega5Psatz02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem<bytes_at_nilC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep3zb8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_ioC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_isC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_iwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_ipC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_ihC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_ibC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_iSC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview8agree_ivC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep9din_agreeK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface7za_sameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit7wclientK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7aclientC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit;wclient_nilC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<wclient_consC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env<LIB_FP_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_topC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_wC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_pC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_hC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_bC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6io_imgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface6LIB_FPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8sh_apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5io_zoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit:shad_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout@K_HIGH_SHADOW_hiK47Corelib7Numbers7BinNums1Z03I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env6de_artC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env6de_lowc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit;stoW_clientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<ART_of_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4DREPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4doutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState:cs_out_revI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit3Box00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit;stoB_spillsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA;deflA_savedC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit8denvB_AMC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA5LIB_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env>LIB_A_of_munchK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit8stoW_libC46Stdlib6ZArith4Zdiv?Z_mod_plus_fullc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit>za_same_refl0Bc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit<denvB_silentC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7cs_emitC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_readbufA9rbB_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3DSTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells>cells_size_appC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>rw_cells_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit8stoW_zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env9denvA_retC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit<aclient_monoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA=za_same_transc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit<sinv_call_rtC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_gpC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA?rw_cells_app_r'c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit@stoB_spills_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit5r_s11K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit5r_s10C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s9C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s7C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s6C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s5C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_raC45stdpp9bitvector;definitions9bv_signedK47Corelib4Init9Datatypes6option01C56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit8sto_retBK4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_pair_eq1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_pair_eq2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@Z_to_bv_lit_selfC56Stdlib6ZArith6BinInt1Z7add_0_rC4ELinuxProcessSemantics5Riscv7Prelude4sextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcK4ELinuxProcessSemantics5Riscv5Instr5instr04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit8sto_dinBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_donec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit4KEPIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells5csizeC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells6cbytesC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepK47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize04K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics5Riscv3Sem4core00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit9ctx_geomBK4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv3Sem2w1c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zg_stoA_kit7STB_EPIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_defl_kitA;cps_of_evtKI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem3Run6config00".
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

Definition STB_BODY : Z := 0x8c1d8.
Definition STB_LATCH : Z := 0x8c1d4.
Definition STB_BREAK0 : Z := 0x8c768.
Definition STB_BREAK : Z := 0x8c76c.
Definition STB_RDOQ : Z := 0x8c5ec.
Definition STB_APP : Z := 0x8c8bc.
Definition STB_UEND : Z := 0x8ca48.
Definition STB_LASTT : Z := 0x8ca68.
Definition STB_FILL : Z := 0x8cb20.
Definition STB_RD2 : Z := 0x8cc80.
Definition STB_HW2 : Z := 0x8cd6c.
Definition STB_FIN : Z := 0x8cd9c.
Definition STB_RETL : Z := 0x8cf64.
Definition STB_EPI : Z := 0x8cf88.
Definition STB_TRAP : Z := 0x8cff4.

Definition STB_TSB1_RA : Z := 0x8c328.
Definition STB_FP1_RA : Z := 0x8c49c.
Definition STB_MC1_RA : Z := 0x8c52c.
Definition STB_RB1_RA : Z := 0x8c628.
Definition STB_MCL_RA : Z := 0x8c850.
Definition STB_MCA_RA : Z := 0x8c93c.
Definition STB_MCS_RA : Z := 0x8ca08.
Definition STB_MC2_RA : Z := 0x8cbf8.
Definition STB_RB2_RA : Z := 0x8cd08.
Definition STB_TSB2_RA : Z := 0x8cf28.
Definition STB_FP2_RA : Z := 0x8cf64.

Definition stoB_spills (L : dlay) (flush ai0 : Z) (j0 : list byte) : list cell :=
  let s := dl_As L in
  [CB 8 j0; C8 (wz 7); C8 (wz 7); C8 (wz (gsh (s + 24))); C8 (wz (s + 24)); C8 (wz ai0); C8 (wz (s + 80)); C8 (wz (gsh (s + 80)));
   C8 (wz (s + 5928)); C8 (wz (s + 96)); C8 (wz 32768); C8 (wz 65534); C8 (wz (s + 5940)); C8 (wz (gsh (s + 5940)));
   C8 (wz flush); C8 (wz (s + 172)); C8 (wz (gsh (s + 172)))].

Lemma stoB_spills_size : forall L flush ai0 j0, cells_size (stoB_spills L flush ai0 j0) = 136%nat.
Proof. intros. reflexivity. Qed.

Section KITB.
Variable RT : rt_sig.

Record sto_ctxB (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkSctxB {
  sc_lo : lo + ZA_STO_STACK <= bv_unsigned (r_sp r);
  sc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  sc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  sc_los : 0x7fff7f800000 <= lo;
  sc_lay : dlay_okA haI L;
  sc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  sc_io : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo;
  sc_din : din bsegs me L inp;
  sc_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  sc_sp0 : bv_unsigned (r_sp r) <= rt_sp0 RT Σ0;
  sc_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ0);
  sc_frame : exists f k, In (f, k) (rt_frames RT Σ0) /\ f <= dl_S L /\ dl_S L + 112 <= f + fs_size k - 8;
  sc_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  sc_inch : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp);
  sc_outch : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0));
  sc_fl : 0 <= flush <= 5;
  sc_credit : 0 <= rt_credit RT Σ0;
  sc_tp : r_tp r = wz TP_A }.

Definition SINV (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (m : mem) : Prop :=
  DREP haI bsegs m L X /\ dout bsegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells bsegs m (bv_unsigned (r_sp r) + -240) (stoB_spills L flush ai0 j0 ++ deflA_saved r)
  /\ denvA RT Σ m L (bv_unsigned (r_sp r) + -240) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m
  /\ wmono bsegs me m /\ za_same RT Σ0 Σ c.

Definition SINVo (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (l : list Z) (m : mem) : Prop :=
  DREP haI bsegs m L X /\ dout bsegs m L rest0 (cs_emit (ds_strm X) l) /\ Box (length (cs_out_rev (ds_strm X)) + length l <= length rest0)%nat
  /\ rw_cells bsegs m (bv_unsigned (r_sp r) + -240) (stoB_spills L flush ai0 j0 ++ deflA_saved r)
  /\ denvA RT Σ m L (bv_unsigned (r_sp r) + -240) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m
  /\ wmono bsegs me m /\ za_same RT Σ0 Σ c.
Definition SINVr (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (l : list Z) (n : Z) (m : mem) : Prop :=
  (exists p1 p2 p3 resv, rw_cells bsegs m (dl_S L) (rbB_cells L X l n p1 p2 p3 resv)) /\ DST haI bsegs m L X
  /\ dout bsegs m L rest0 (cs_emit (ds_strm X) l) /\ Box (length (cs_out_rev (ds_strm X)) + length l <= length rest0)%nat
  /\ rw_cells bsegs m (bv_unsigned (r_sp r) + -240) (stoB_spills L flush ai0 j0 ++ deflA_saved r)
  /\ denvA RT Σ m L (bv_unsigned (r_sp r) + -240) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m
  /\ wmono bsegs me m /\ za_same RT Σ0 Σ c.

Section CTXB.
Variables (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).
Let DI := SINV Σ0 L flush ai0 j0 rest0 lo r me.
Let DIo := SINVo Σ0 L flush ai0 j0 rest0 lo r me.
Let DIr := SINVr Σ0 L flush ai0 j0 rest0 lo r me.

Definition KG (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop)
    (x1 x10 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DI Σ c X m' ->
    evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 x11 x12 x13 y14 y15 y16 y17
                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom bsegs)).

Definition KGo (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop)
    (x1 x10 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 : word) (X : deflate_state) (l : list Z) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DIo Σ c X l m' ->
    evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 x11 x12 x13 y14 y15 y16 y17
                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom bsegs)).
Definition KGr (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop)
    (x1 x10 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 : word) (X : deflate_state) (l : list Z) (n : Z) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DIr Σ c X l n m' ->
    evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 x11 x12 x13 y14 y15 y16 y17
                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom bsegs)).

Definition KEPI (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall x1 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27, KG STB_EPI Σ c Q x1 w x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 X.

Definition sto_retB (Σ : rts RT) (c : Z) (dF : deflate_state) (w : word) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom bsegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREP haI bsegs m' L dF /\ din bsegs m' L inp /\ dout bsegs m' L rest0 (ds_strm dF).

Hypothesis AF : art_facts RT.
Hypothesis CTX : sto_ctxB Σ0 L flush inp rest0 lo r me.

Lemma ctx_geomB :
  lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okA haI L /\ dlay_below L lo (bv_unsigned (r_sp r)) /\ dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Proof using CTX.
  destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP]. unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact LAY|]. split; [exact BEL| exact IO].
Qed.

Lemma sto_dinB : forall m, rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m -> din bsegs m L inp.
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

Lemma stoW_client : forall Σ c, za_same RT Σ0 Σ c -> wclient (deflA_W L rest0 lo r) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof using CTX.
  intros Σ c (LVe & FRe & SPe & _). destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV (f & k & INf & F1 & F2) FRS INC OUC FL CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. pose proof BEL as B0. below_openA B0. pose proof IO as I0. io_openA I0. unfold zlength in *.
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

Lemma stoW_lib : forall x, in_ranges LIB_FP x -> outside (deflA_W L rest0 lo r) x.
Proof using CTX.
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  destruct (la_s _ _ LAY) as (_ & _ & _ & Hs). destruct (la_w _ _ LAY) as (_ & _ & _ & Hw). destruct (la_p _ _ LAY) as (_ & _ & _ & Hp).
  destruct (la_h _ _ LAY) as (_ & _ & _ & Hh). destruct (la_b _ _ LAY) as (_ & _ & _ & Hb). destruct (la_S _ _ LAY) as (_ & _ & _ & HS).
  pose proof (io_img _ _ _ _ _ IO) as Ho. cbn [di_top haI] in Hs, Hw, Hp, Hh, Hb, HS, Ho.
  unfold deflA_W, slow_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma stoW_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (deflA_W L rest0 lo r) x.
Proof using CTX.
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. pose proof (io_zo _ _ _ _ _ IO) as Z7. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6, Z7.
  pose proof (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold deflA_W, slow_W. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvB_AM : forall Σ c (m : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -240) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM). exact (stoW_client Σ c ZS).
Qed.

Lemma sinv_AM : forall Σ c X m, DI Σ c X m ->
  forall m', munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c X m (_ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvB_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvB_silent : forall Σ c (m m' : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -240) lo -> za_same RT Σ0 Σ c ->
  munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -240) -> zsh bsegs m' (dl_S L) 14 ->
  denvA RT Σ m' L (bv_unsigned (r_sp r) + -240) lo.
Proof using AF CTX.
  intros Σ c m m' ENV ZS MU WM MI STK ZSH. pose proof (denvB_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  apply (LIB_A_of_munch m m' _ LB MU). exact stoW_lib.
Qed.

Lemma za_same_refl0B : za_same RT Σ0 Σ0 0.
Proof. unfold za_same. repeat split; lia. Qed.

Lemma sinv_intro : forall m' X,
  denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  munch (deflA_W L rest0 lo r) me m' -> wmono bsegs me m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -240) -> zsh bsegs m' (dl_S L) 14 ->
  DREP haI bsegs m' L X -> dout bsegs m' L rest0 (ds_strm X) -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -240) (stoB_spills L flush ai0 j0 ++ deflA_saved r) ->
  DI Σ0 0 X m'.
Proof using AF CTX.
  intros m' X ENV MU WM MI STK ZSH DR DO RM FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (stoW_client Σ0 0 za_same_refl0B).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -240) with (bv_unsigned (r_sp r) + (-15) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact stoW_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact za_same_refl0B].
Qed.

Lemma sinv_silent : forall Σ c X m m' X',
  DI Σ c X m -> munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -240) -> zsh bsegs m' (dl_S L) 14 ->
  DREP haI bsegs m' L X' -> dout bsegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -240) (stoB_spills L flush ai0 j0 ++ deflA_saved r) ->
  DI Σ c X' m'.
Proof using AF CTX.
  intros Σ c X m m' X' DI0 MU WM MI STK ZSH DR DO RM FR.
  destruct DI0 as (_ & _ & _ & _ & ENV & PR & WM0 & ZS).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - exact (denvB_silent Σ c m m' ENV ZS MU WM MI STK ZSH).
  - split; [| split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma sinv_rebuild : forall Σ c m m' X',
  denvA RT Σ m L (bv_unsigned (r_sp r) + -240) lo ->
  rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m -> za_same RT Σ0 Σ c ->
  munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> wmono bsegs me m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -240) -> zsh bsegs m' (dl_S L) 14 ->
  DREP haI bsegs m' L X' -> dout bsegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -240) (stoB_spills L flush ai0 j0 ++ deflA_saved r) ->
  DI Σ c X' m'.
Proof using AF CTX.
  intros Σ c m m' X' ENV PR ZS MU WM WMt MI STK ZSH DR DO RM FR.
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - exact (denvB_silent Σ c m m' ENV ZS MU WM MI STK ZSH).
  - split; [| split; [exact WMt| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma sinvo_AM : forall Σ c X l m, DIo Σ c X l m ->
  forall m', munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c X l m (_ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvB_AM Σ c m ENV ZS m' MU WM).
Qed.
Lemma sinvr_AM : forall Σ c X l n m, DIr Σ c X l n m ->
  forall m', munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c X l n m (_ & _ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvB_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma sinv_call_rt : forall Σ Σ' c cost X m m' Wc,
  DI Σ c X m ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -240) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) Wc m m' ->
  (forall x, outside (deflA_W L rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -240 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -240) (stoB_spills L flush ai0 j0 ++ deflA_saved r)
  /\ denvA RT Σ' m' L (bv_unsigned (r_sp r) + -240) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m'
  /\ wmono bsegs me m' /\ za_same RT Σ0 Σ' (c + cost).
Proof using AF CTX.
  intros Σ Σ' c cost X m m' Wc DI0 RA ZS' PR' HWo HWf.
  destruct DI0 as (_ & _ & _ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split.
  - apply (rw_cells_agree bsegs m m' _ _ FR). pose proof (rw_cells_bound bsegs m _ _ FR) as B.
    rewrite cells_size_app in B |- *. change (cells_size (stoB_spills L flush ai0 j0)) with 136%nat in B |- *. change (cells_size (deflA_saved r)) with 104%nat in B |- *.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [left; unfold USTACK_TOP; lia| apply HWf; lia].
  - split; [| split; [| split]].
    + apply (denvA_ret RT AF Σ Σ' m m' L _ lo cost Wc ENV); [destruct (la_S _ _ LAY) as (_ & H8 & _); exact H8| exact RA| exact ZS'| exact PR'| |].
      * intros x Hx. apply HWo. exact (stoW_zsh x Hx).
      * intros x Hx. apply HWo. exact (stoW_lib x Hx).
    + intros a Ha Ho. destruct ZS as (LVe & FRe & SPe & _). rewrite (PR' a); [exact (PR a Ha Ho)| | apply HWo; exact Ho].
      apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r))); [exact Ha| rewrite LVe; auto| rewrite FRe; auto| lia].
    + destruct RA as (_ & _ & WM' & _). exact (wmono_trans _ _ _ _ WM0 WM').
    + exact (za_same_trans _ _ _ _ _ _ ZS ZS').
Qed.

Lemma sinv_call : forall Σ Σ' c cost X m m' X' Wc,
  DI Σ c X m ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -240) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) Wc m m' ->
  (forall x, outside (deflA_W L rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -240 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREP haI bsegs m' L X' -> dout bsegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  DI Σ' (c + cost) X' m'.
Proof using AF CTX.
  intros Σ Σ' c cost X m m' X' Wc DI0 RA ZS' PR' HWo HWf DR DO RM.
  destruct (sinv_call_rt Σ Σ' c cost X m m' Wc DI0 RA ZS' PR' HWo HWf) as (FR & ENV & PR & WM & ZS).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split; [exact ENV|]. split; [exact PR|]. split; [exact WM| exact ZS].
Qed.

Lemma sto_epiB : forall Σ c (dF : deflate_state) (w : word), KEPI Σ c (sto_retB Σ c dF w) w dF.
Proof using AF CTX.
  intros Σ c dF w. unfold KEPI, KG. cbv delta [fbw]. intros until m'. intros DI0. unfold STB_EPI.
  pose proof ctx_geomB as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & _ & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (rw_cells_app_r' m' _ (stoB_spills L flush ai0 j0) _ FR) as FRS'. rewrite stoB_spills_size in FRS'. change (Z.of_nat 136) with 136 in FRS'. unfold deflA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -240 + 136) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. rewrite cells_size_app, stoB_spills_size in FR. change (cells_size (deflA_saved r)) with 104%nat in FR.
  replace (bv_unsigned (r_sp r) + -240 + Z.of_nat (136 + 104)) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold sto_retB. do 16 eexists. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS|]. split; [exact DR|]. split; [exact (sto_dinB m' PR)| exact DOUT].
Qed.

(* 1.4: the two `s->bi_used = 8` arms (finish_done at LASTT2, finish_started after the last
   flush_pending) reach EPI with s2 = s + 5944, the store's address, so their epilogue state leaves s2 free. *)
Definition KEPI2 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (x1 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 w18 : word) (F : bvmap 5 word) (fc : bv 32)
         (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DI Σ c X m' ->
    evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) w x11 x12 x13 y14 y15 y16 y17
                         w18 x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 y28 y29 y30 y31)
                    F (wz STB_EPI) fc None m' (seg_rom bsegs)).

Lemma sto_epiB2 : forall Σ c (dF : deflate_state) (w : word), KEPI2 Σ c (sto_retB Σ c dF w) w dF.
Proof using AF CTX. assert (MBR : 507 <= 32768 <= 32768) by lia.
  intros Σ c dF w. unfold KEPI2. cbv delta [fbw]. intros until m'. intros DI0. unfold STB_EPI.
  pose proof ctx_geomB as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & _ & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (rw_cells_app_r' m' _ (stoB_spills L flush ai0 j0) _ FR) as FRS'. rewrite stoB_spills_size in FRS'. change (Z.of_nat 136) with 136 in FRS'. unfold deflA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -240 + 136) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. rewrite cells_size_app, stoB_spills_size in FR. change (cells_size (deflA_saved r)) with 104%nat in FR.
  replace (bv_unsigned (r_sp r) + -240 + Z.of_nat (136 + 104)) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold sto_retB. do 16 eexists. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS|]. split; [exact DR|]. split; [exact (sto_dinB m' PR)| exact DOUT].
Qed.

Lemma kepi_of_kepi2 : forall Σ c Q w X, KEPI2 Σ c Q w X -> KEPI Σ c Q w X.
Proof. intros Σ c Q w X H. unfold KEPI, KG. intros. apply H. assumption. Qed.

Lemma cps_of_evtB : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt bsegs (fun ms' => cps bsegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps bsegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF. intros Σ PMc Qc ms MST W. exact (cps_of_evtK RT AF Σ PMc Qc ms MST W). Qed.

End CTXB.
End KITB.
Arguments KG : clear implicits.
Arguments KGo : clear implicits.
Arguments KGr : clear implicits.
Arguments KEPI : clear implicits.
Arguments KEPI2 : clear implicits.
Arguments sto_retB : clear implicits.
