(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 GenBitlenModel GenCodesModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zh_kit Zlib_iface L_libA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA ZA_trkit Z_trbtA_iface Z_trbtA2 Z_trbtA_mid Z_trbtA22.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trbtA23 () := "C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=ds_l_max_codeK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02K47Corelib4Init9Datatypes3nat02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5di_slK47Corelib4Init9Datatypes4list01K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5di_sdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_sblC47Corelib4Init9Datatypes3appK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dlay00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trbtA_iface7bt_descC45stdpp9bitvector;definitions;bv_unsignedI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z>GenBitlenModel7bt_safeI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3dsAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3dsBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3dsCC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3dsDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3dltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3ddtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3dbtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4dblcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5dheapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4ddepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4dwinC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5dprevC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5dheadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5dpendI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dlens00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8dlay_okA00I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep9dsD_cellsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA23@dsB_cells_splitAC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit<rw_cells_appC47Corelib4Init5Logic5proj1I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep<dlayA_rangesC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_topC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep7dchunksC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7fs_sizeC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA5LIB_AK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_swC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_spC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_shC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_sbC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=af_live_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6ret_stC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z9TreeModel4toffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z9TreeModel5tsizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7tree_fcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7tree_dlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4avctC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trbtA28bD_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState8max_codeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_trbtA_mid5SDA_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep6ln_ltfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep6ln_ltdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep7ln_heapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep6ln_depC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep6ln_blcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA228bt_bodyAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7aclientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega6VarMap1t01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula01C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview3av8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview8agree_ivC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowI47Corelib4Init5Logic2or00K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init5Logic3and01K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep9dsA_agreeC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC46Stdlib9micromega;ZifyClasses9and_morphC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit8agree_onC47Corelib4Init5Logic5proj2K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep9ddt_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep9dbt_agreeC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep:dwin_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep;dprev_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep;dhead_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep;dpend_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState>ds_pending_bufK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dlens01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;ASTA_conseqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:cps_conseqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep6ln_dtfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep6ln_dtdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep9dlt_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep6ln_btfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep6ln_btdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trbtA_iface?build_tree_cpsAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep3DSTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8entry_stC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5Trees:build_treeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env6dpostAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep9dsB_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA22<bt_body_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface7za_sameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit4u16sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr6u32arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_lenC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z>BuildTreeModel6bt_updC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit:in_live_ofK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02C46Stdlib9micromega;ZifyClasses5mkappC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kitArw_cells_agree_nwK46Stdlib9micromega5Tauto8GFormula06K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4DSTx01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trbtA_iface=ZA_BUILD_TREEI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trbtA_iface:ZA_BT_COSTI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface9ZA_FRAMESC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:FRAMES_MAXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7tree_id01I47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leK46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic4True00K46Stdlib9micromega:ZMicromega;ZArithProof01I46Stdlib9micromega:ZMicromega;ZArithProof00K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7tree_id02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7tree_id03I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7tree_id00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4TP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trbtA_iface;ZA_BT_STACKI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4DSTx00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA:ZA_SL_DESCC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA:ZA_SD_DESCC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA;ZA_SBL_DESCC46Stdlib9micromega8ZifyInst7Inj_Z_Z".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section BTP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM1 : stack_malloc_contract RT 1.

Local Ltac ul := unfold ZA_BT_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma dsB_cells_splitA : forall L s h1 h2 h3,
  dsB_cells haI L s h1 h2 h3
  = [C8 (wz (dl_As L + 212)); C4 (wz (ds_l_max_code s)); CB 4 h1; C8 (wz (di_sl haI))]
    ++ [C8 (wz (dl_As L + 2504)); C4 (wz (ds_d_max_code s)); CB 4 h2; C8 (wz (di_sd haI))]
    ++ [C8 (wz (dl_As L + 2748)); C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 (wz (di_sbl haI))].
Proof. intros. reflexivity. Qed.

Ltac agc AG IN Bs LOW LOR := apply AG; [intros x Hx; split; [right; right; left; apply (in_live_of _ _ _ _ IN); lia| cbn [outside]; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]| lia| lia].

Theorem build_tree_proofA : build_tree_cpsA RT.
Proof using AF SM1.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s t lo FDO MST ETP EA0 EA1 ST ENV LOR CRED SAFE.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY].
  destruct GB as (h1 & h2 & h3 & GB). destruct GD as (g0 & g1 & g2 & g3 & g4 & GD).
  rewrite dsB_cells_splitA in GB.
  destruct (proj1 (Zh_kit.rw_cells_app _ _ _ _) GB) as [GBl GB23]. destruct (proj1 (Zh_kit.rw_cells_app _ _ _ _) GB23) as [GBd GBb]. clear GB GB23.
  cbn [cells_size csize Nat.add] in GBd, GBb. change (Z.of_nat 24) with 24 in GBd, GBb.
  replace (dl_As L + 2904 + 24 + 24) with (dl_As L + 2952) in GBb by lia. replace (dl_As L + 2904 + 24) with (dl_As L + 2928) in GBd by lia.
  unfold dsC, dsC_cells in GC. change (dsD_cells L s g0 g1 g2 g3 g4) with (bD_cells L s (ds_opt_len s) (ds_static_len s) g0 g1 g2 g3 g4) in GD.
  unfold dblc, u16arr in Gblc. unfold dheap in Gheap. unfold ddep in Gdep.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  assert (INp : In (dl_Ap L, 65536) (rt_live RT Σ)) by (apply LV; do 2 right; left; reflexivity).
  assert (INw : In (dl_Aw L, 65536) (rt_live RT Σ)) by (apply LV; do 3 right; left; reflexivity).
  pose proof (la_sw _ _ LAY) as SEPw. pose proof (la_sp _ _ LAY) as SEPp. pose proof (la_sh _ _ LAY) as SEPh. pose proof (la_sb _ _ LAY) as SEPb.
  unfold apart in SEPw, SEPp, SEPh, SEPb.
  pose proof (bv_unsigned_in_range 64 sp) as USPR. unfold bv_modulus in USPR. change (2 ^ Z.of_N 64) with (2^64) in USPR.
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (af_live_range RT AF Σ m _ _ HA INw) as (_ & Bw & _). pose proof (af_live_range RT AF Σ m _ _ HA INp) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA INh) as (_ & Bh & _). pose proof (af_live_range RT AF Σ m _ _ HA INb) as (_ & Bb & _).
  destruct t.
  -
    unfold dlt, u16arr in Glt.
    eapply (cps_conseq bsegs).
    { eapply (bt_bodyA RT AF SM1 Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s TL lo h1 g0 g1 g2 g3 g4
                FDO MST ETP EA0 EA1); cbn [toff tsize bt_desc tree_fc tree_dl max_code SDA_A].
      1:{ exact Glt. } 1:{ exact Gheap. } 1:{ exact Gdep. } 1:{ exact GC. } 1:{ exact GD. } 1:{ exact GBl. } 1:{ exact Gblc. }
      1:{ exact (ln_ltf _ LENS). } 1:{ exact (ln_ltd _ LENS). } 1:{ exact (ln_heap _ LENS). } 1:{ exact (ln_dep _ LENS). } 1:{ exact (ln_blc _ LENS). }
      1:{ exact ENV. } 1:{ exact LAY. } 1:{ exact LOR. } 1:{ exact CRED. } exact SAFE. }
    { intros cx Hx; exact Hx. }
    intros c' (Σ' & HQ & SAME). exists Σ'. split; [| exact SAME].
    eapply ASTA_conseq; [exact HQ|]. cbn [toff tsize bt_desc SDA_A]. intros ms (v & m' & RSm & AFT & PRES & LIB' & BP). exists v, m'.
    split; [exact RSm|]. split; [exact AFT|]. split.
    { intros a Ha Ho. apply (PRES a Ha). cbn [outside] in Ho |- *. lia. }
    destruct BP as (FC' & DL' & HP' & DP' & BC' & HL' & HM' & OL' & SL' & mc' & hh' & k0 & k1 & k2 & k3 & k4 & ARR' & HPA' & DPA' & GC' & GD' & Gdsc' & BLC' & EBT & LFC' & LDL' & LHP' & LDP' & LBC').
    assert (AG : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
                                     /\ outside [(lo, bv_unsigned sp); (dl_As L + 212, dl_As L + 212 + 4 * 573); (dl_As L + 2904 + 8, dl_As L + 2904 + 12); (dl_As L + 2976, dl_As L + 5968)] x) ->
                 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m m').
    { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
               /\ outside [(lo, bv_unsigned sp); (dl_As L + 212, dl_As L + 212 + 4 * 573); (dl_As L + 2904 + 8, dl_As L + 2904 + 12); (dl_As L + 2976, dl_As L + 5968)] x) m m');
        [intros a [Ha Ho]; exact (PRES a Ha Ho)| exact Hl| exact Hh| exact H]. }
    rewrite EBT. constructor.
    + apply (dsA_agree bsegs m m' L s GA). agc AG INs Bs LOW LOR.
    + exists hh', h2, h3. rewrite dsB_cells_splitA. cbn -[Z.add rw_cells app wz].
      apply (proj2 (Zh_kit.rw_cells_app m' _ _ _)). split; [exact Gdsc'|]. cbn [cells_size csize Nat.add]. replace (dl_As L + 2904 + Z.of_nat 24) with (dl_As L + 2928) by lia.
      apply (proj2 (Zh_kit.rw_cells_app m' _ _ _)). split; [apply (rw_cells_agree_nw bsegs m m' _ _ GBd); intros a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]|]. cbn [cells_size csize Nat.add]. replace (dl_As L + 2928 + Z.of_nat 24) with (dl_As L + 2952) by lia.
      apply (rw_cells_agree_nw bsegs m m' _ _ GBb); intros a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia].
    + exact GC'.
    + exists k0, k1, k2, k3, k4. exact GD'.
    + exact ARR'.
    + apply (ddt_agree bsegs m m' L s Gdt); agc AG INs Bs LOW LOR.
    + apply (dbt_agree bsegs m m' L s Gbt); agc AG INs Bs LOW LOR.
    + exact BLC'.
    + exact HPA'.
    + exact DPA'.
    + apply (dwin_agree bsegs m m' L s Gwin). agc AG INw Bs LOW LOR.
    + apply (dprev_agree bsegs m m' L s Gprev). agc AG INp Bs LOW LOR.
    + apply (dhead_agree bsegs m m' L s Ghead). agc AG INh Bs LOW LOR.
    + apply (dpend_agree bsegs m m' L s Gpend). agc AG INb Bs LOW LOR.
    + destruct LENS; constructor; cbn -[arr_len Z.add]; assumption.
    + exact LAY.
  -
    unfold ddt, u16arr in Gdt.
    eapply (cps_conseq bsegs).
    { eapply (bt_bodyA RT AF SM1 Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s TD lo h2 g0 g1 g2 g3 g4
                FDO MST ETP EA0 EA1); cbn [toff tsize bt_desc tree_fc tree_dl max_code SDA_A].
      1:{ exact Gdt. } 1:{ exact Gheap. } 1:{ exact Gdep. } 1:{ exact GC. } 1:{ exact GD. } 1:{ exact GBd. } 1:{ exact Gblc. }
      1:{ exact (ln_dtf _ LENS). } 1:{ exact (ln_dtd _ LENS). } 1:{ exact (ln_heap _ LENS). } 1:{ exact (ln_dep _ LENS). } 1:{ exact (ln_blc _ LENS). }
      1:{ exact ENV. } 1:{ exact LAY. } 1:{ exact LOR. } 1:{ exact CRED. } exact SAFE. }
    { intros cx Hx; exact Hx. }
    intros c' (Σ' & HQ & SAME). exists Σ'. split; [| exact SAME].
    eapply ASTA_conseq; [exact HQ|]. cbn [toff tsize bt_desc SDA_A]. intros ms (v & m' & RSm & AFT & PRES & LIB' & BP). exists v, m'.
    split; [exact RSm|]. split; [exact AFT|]. split.
    { intros a Ha Ho. apply (PRES a Ha). cbn [outside] in Ho |- *. lia. }
    destruct BP as (FC' & DL' & HP' & DP' & BC' & HL' & HM' & OL' & SL' & mc' & hh' & k0 & k1 & k2 & k3 & k4 & ARR' & HPA' & DPA' & GC' & GD' & Gdsc' & BLC' & EBT & LFC' & LDL' & LHP' & LDP' & LBC').
    assert (AG : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
                                     /\ outside [(lo, bv_unsigned sp); (dl_As L + 2504, dl_As L + 2504 + 4 * 61); (dl_As L + 2928 + 8, dl_As L + 2928 + 12); (dl_As L + 2976, dl_As L + 5968)] x) ->
                 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m m').
    { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
               /\ outside [(lo, bv_unsigned sp); (dl_As L + 2504, dl_As L + 2504 + 4 * 61); (dl_As L + 2928 + 8, dl_As L + 2928 + 12); (dl_As L + 2976, dl_As L + 5968)] x) m m');
        [intros a [Ha Ho]; exact (PRES a Ha Ho)| exact Hl| exact Hh| exact H]. }
    rewrite EBT. constructor.
    + apply (dsA_agree bsegs m m' L s GA). agc AG INs Bs LOW LOR.
    + exists h1, hh', h3. rewrite dsB_cells_splitA. cbn -[Z.add rw_cells app wz].
      apply (proj2 (Zh_kit.rw_cells_app m' _ _ _)). split; [apply (rw_cells_agree_nw bsegs m m' _ _ GBl); intros a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]|]. cbn [cells_size csize Nat.add]. replace (dl_As L + 2904 + Z.of_nat 24) with (dl_As L + 2928) by lia.
      apply (proj2 (Zh_kit.rw_cells_app m' _ _ _)). split; [exact Gdsc'|]. cbn [cells_size csize Nat.add]. replace (dl_As L + 2928 + Z.of_nat 24) with (dl_As L + 2952) by lia.
      apply (rw_cells_agree_nw bsegs m m' _ _ GBb); intros a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia].
    + exact GC'.
    + exists k0, k1, k2, k3, k4. exact GD'.
    + apply (dlt_agree bsegs m m' L s Glt); agc AG INs Bs LOW LOR.
    + exact ARR'.
    + apply (dbt_agree bsegs m m' L s Gbt); agc AG INs Bs LOW LOR.
    + exact BLC'.
    + exact HPA'.
    + exact DPA'.
    + apply (dwin_agree bsegs m m' L s Gwin). agc AG INw Bs LOW LOR.
    + apply (dprev_agree bsegs m m' L s Gprev). agc AG INp Bs LOW LOR.
    + apply (dhead_agree bsegs m m' L s Ghead). agc AG INh Bs LOW LOR.
    + apply (dpend_agree bsegs m m' L s Gpend). agc AG INb Bs LOW LOR.
    + destruct LENS; constructor; cbn -[arr_len Z.add]; assumption.
    + exact LAY.
  -
    unfold dbt, u16arr in Gbt.
    eapply (cps_conseq bsegs).
    { eapply (bt_bodyA RT AF SM1 Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s TB lo h3 g0 g1 g2 g3 g4
                FDO MST ETP EA0 EA1); cbn [toff tsize bt_desc tree_fc tree_dl max_code SDA_A].
      1:{ exact Gbt. } 1:{ exact Gheap. } 1:{ exact Gdep. } 1:{ exact GC. } 1:{ exact GD. } 1:{ exact GBb. } 1:{ exact Gblc. }
      1:{ exact (ln_btf _ LENS). } 1:{ exact (ln_btd _ LENS). } 1:{ exact (ln_heap _ LENS). } 1:{ exact (ln_dep _ LENS). } 1:{ exact (ln_blc _ LENS). }
      1:{ exact ENV. } 1:{ exact LAY. } 1:{ exact LOR. } 1:{ exact CRED. } exact SAFE. }
    { intros cx Hx; exact Hx. }
    intros c' (Σ' & HQ & SAME). exists Σ'. split; [| exact SAME].
    eapply ASTA_conseq; [exact HQ|]. cbn [toff tsize bt_desc SDA_A]. intros ms (v & m' & RSm & AFT & PRES & LIB' & BP). exists v, m'.
    split; [exact RSm|]. split; [exact AFT|]. split.
    { intros a Ha Ho. apply (PRES a Ha). cbn [outside] in Ho |- *. lia. }
    destruct BP as (FC' & DL' & HP' & DP' & BC' & HL' & HM' & OL' & SL' & mc' & hh' & k0 & k1 & k2 & k3 & k4 & ARR' & HPA' & DPA' & GC' & GD' & Gdsc' & BLC' & EBT & LFC' & LDL' & LHP' & LDP' & LBC').
    assert (AG : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
                                     /\ outside [(lo, bv_unsigned sp); (dl_As L + 2748, dl_As L + 2748 + 4 * 39); (dl_As L + 2952 + 8, dl_As L + 2952 + 12); (dl_As L + 2976, dl_As L + 5968)] x) ->
                 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m m').
    { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
               /\ outside [(lo, bv_unsigned sp); (dl_As L + 2748, dl_As L + 2748 + 4 * 39); (dl_As L + 2952 + 8, dl_As L + 2952 + 12); (dl_As L + 2976, dl_As L + 5968)] x) m m');
        [intros a [Ha Ho]; exact (PRES a Ha Ho)| exact Hl| exact Hh| exact H]. }
    rewrite EBT. constructor.
    + apply (dsA_agree bsegs m m' L s GA). agc AG INs Bs LOW LOR.
    + exists h1, h2, hh'. rewrite dsB_cells_splitA. cbn -[Z.add rw_cells app wz].
      apply (proj2 (Zh_kit.rw_cells_app m' _ _ _)). split; [apply (rw_cells_agree_nw bsegs m m' _ _ GBl); intros a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]|]. cbn [cells_size csize Nat.add]. replace (dl_As L + 2904 + Z.of_nat 24) with (dl_As L + 2928) by lia.
      apply (proj2 (Zh_kit.rw_cells_app m' _ _ _)). split; [apply (rw_cells_agree_nw bsegs m m' _ _ GBd); intros a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]|]. cbn [cells_size csize Nat.add]. replace (dl_As L + 2928 + Z.of_nat 24) with (dl_As L + 2952) by lia.
      exact Gdsc'.
    + exact GC'.
    + exists k0, k1, k2, k3, k4. exact GD'.
    + apply (dlt_agree bsegs m m' L s Glt); agc AG INs Bs LOW LOR.
    + apply (ddt_agree bsegs m m' L s Gdt); agc AG INs Bs LOW LOR.
    + exact ARR'.
    + exact BLC'.
    + exact HPA'.
    + exact DPA'.
    + apply (dwin_agree bsegs m m' L s Gwin). agc AG INw Bs LOW LOR.
    + apply (dprev_agree bsegs m m' L s Gprev). agc AG INp Bs LOW LOR.
    + apply (dhead_agree bsegs m m' L s Ghead). agc AG INh Bs LOW LOR.
    + apply (dpend_agree bsegs m m' L s Gpend). agc AG INb Bs LOW LOR.
    + destruct LENS; constructor; cbn -[arr_len Z.add]; assumption.
    + exact LAY.
Qed.
End BTP.
