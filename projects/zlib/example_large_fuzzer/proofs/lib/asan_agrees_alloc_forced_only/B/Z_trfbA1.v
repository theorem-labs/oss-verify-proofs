(* reloc-zl14c e23d67a51f1fdaaece881a8fa67a8e0e *)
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
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreeModel SendModel FillWinModel FlushBlockModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_trbtA_iface Z_trscA1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trfbA1 () := "C46Stdlib5Lists4List2hdC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface7za_sameI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC56Stdlib6ZArith6BinInt1Z3addI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr04K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic3and01C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z2leK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes3nat00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega7EnvRing5PExpr01i99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA18tfb_ctxA00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums1N02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_spC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3powI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8dlay_okA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep:dlay_belowK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep7dchunksC46Stdlib5Lists4List2InK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7fs_sizeI47Corelib4Init5Logic2ex00C47Corelib4Init9Datatypes6lengthC47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00I45stdpp9bitvector;definitions2bv00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_tpC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trees_iface9fb_buf_okC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface9ZA_FRAMESC56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:FRAMES_MAXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trees_iface=ZA_TRFB_STACKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_trees_iface<ZA_TRFB_COSTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4TP_AI47Corelib4Init5Logic4True00K46Stdlib9micromega=RingMicromega3Op205c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA13tfWC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit7wclientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowI47Corelib4Init5Logic2or00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit;wclient_nilC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<wclient_consC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env<LIB_FP_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_topC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_bC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4la_SC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface6LIB_FPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AI47Corelib4Init5Logic5False00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8sh_apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep5la_zSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit:shad_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout@K_HIGH_SHADOW_hiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromI47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env6de_artC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env6de_lowc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA1:tfW_clientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<ART_of_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep4DREPK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA19tfA_savedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA18denvA_AMI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA5LIB_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit9zsh_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env>LIB_A_of_munchK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env5denvA01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA1<tfW_zsh_disjc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA17tfW_libc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA1=za_same_refl0K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib6ZArith4Zdiv?Z_mod_plus_fullC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7aclientK46Stdlib9micromega=RingMicromega3Op201c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA1<denvA_silentC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>agree_iv_of_pwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>rw_cells_agreec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA17tfW_zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_env9denvA_retC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit<aclient_monoc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA1=za_same_transC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6I_lift9asta_evt'I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS7cps_seqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA15TINVAc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA18tfb_retAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_gpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit<rw_cells_appC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit5r_s11K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit5r_s10C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s9C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s7C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s6C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s5C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_s0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit4r_raC45stdpp9bitvector;definitions9bv_signedK47Corelib4Init9Datatypes6option01C56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextK4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_pair_eq1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_pair_eq2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@Z_to_bv_lit_selfC56Stdlib6ZArith6BinInt1Z7add_0_rC4ELinuxProcessSemantics5Riscv7Prelude4sextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_donec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA16TK_FINC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells5csizeC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells6cbytesC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepK47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize04K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics5Riscv3Sem4core00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA19tctx_geomK4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv3Sem2w1c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_trfbA17TFB_EPI".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.

Definition ZA_TR_STORED_BLOCK : Z := 0x957fc.
Definition TFB_TRAP : Z := 0x97a24.
Definition TFB_DET : Z := 0x9683c.
Definition TFB_LO : Z := 0x968f8.
Definition TFB_SC : Z := 0x969b8.
Definition TFB_MB : Z := 0x96a0c.
Definition TFB_DEC : Z := 0x96e3c.
Definition TFB_STO : Z := 0x96e48.
Definition TFB_NS : Z := 0x96ea8.
Definition TFB_STA : Z := 0x96ec4.
Definition TFB_DYN : Z := 0x97030.
Definition TFB_WIND : Z := 0x96e68.
Definition TFB_EPI : Z := 0x979e8.

Definition TFB_R1 : Z := 0x969ac.
Definition TFB_R2 : Z := 0x969b8.
Definition TFB_RS1 : Z := 0x969dc.
Definition TFB_RS2 : Z := 0x96a00.
Definition TFB_R3 : Z := 0x96a0c.
Definition TFB_RS : Z := 0x96e5c.
Definition TFB_RI1 : Z := 0x96e64.
Definition TFB_RI2 : Z := 0x971f0.
Definition TFB_RI3 : Z := 0x979e4.

Definition TFB_RC1 : Z := 0x971e8.
Definition TFB_RC2 : Z := 0x979dc.
Definition TFB_RT1 : Z := 0x979b0.
Definition TFB_RT2 : Z := 0x979cc.

Definition buf_ptrA (L : dlay) (buf : option Z) : Z := match buf with Some off => dl_Aw L + off | None => 0 end.

Definition tfA_saved (r : sregs) : list cell :=
  [C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition tfW (L : dlay) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)].

Definition ZA_TSB_STACK : Z := 80 + RT_STACK.

Section KIT.
Variable RT : rt_sig.

Definition tr_stored_block_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (s : deflate_state) (buf : option Z) (len last lo : Z),
  fdfs_only PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (dl_As L) -> a1 = wz (buf_ptrA L buf) -> a2 = wz len -> a3 = wz last ->
  DST haI bsegs m L s -> denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_TSB_STACK <= bv_unsigned sp ->
  BINV 65536 s -> ds_pending (tr_stored_block s buf len last) <= 65536 -> (len <> 0 -> buf <> None) ->
  fb_buf_ok buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_TR_STORED_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] 0 m
            (fun _ m' => DST haI bsegs m' L (tr_stored_block s buf len last))).

Record tfb_ctxA (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) : Prop := mkTctxA {
  tc_lo : lo + ZA_TRFB_STACK <= bv_unsigned (r_sp r);
  tc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  tc_los : 0x7fff7f800000 <= lo;
  tc_lay : dlay_okA haI L;
  tc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  tc_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  tc_sp0 : bv_unsigned (r_sp r) <= rt_sp0 RT Σ0;
  tc_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ0);
  tc_frame : exists f k, In (f, k) (rt_frames RT Σ0) /\ f <= dl_S L /\ dl_S L + 112 <= f + fs_size k - 8;
  tc_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  tc_credit : ZA_TRFB_COST <= rt_credit RT Σ0;
  tc_tp : r_tp r = wz TP_A;
  tc_bok : fb_buf_ok buf len;
  tc_len : 0 <= len < 2^64;
  tc_last : 0 <= last <= 1 }.

Definition TINVA (Σ0 : rts RT) (L : dlay) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (j : list byte) (m : mem) : Prop :=
  DREP haI bsegs m L X
  /\ rw_cells bsegs m (bv_unsigned (r_sp r) + -128) (CB 24 j :: tfA_saved r)
  /\ denvA RT Σ m L (bv_unsigned (r_sp r) + -128) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (tfW L lo r) me m
  /\ wmono bsegs me m /\ za_same RT Σ0 Σ c.

Lemma za_same_trans : forall Σ0 Σ Σ' c cost, za_same RT Σ0 Σ c -> za_same RT Σ Σ' cost -> za_same RT Σ0 Σ' (c + cost).
Proof. intros Σ0 Σ Σ' c cost (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4). unfold za_same. rewrite B1, B2, B3. repeat split; try assumption. lia. Qed.

Lemma za_same_refl0 : forall Σ0, za_same RT Σ0 Σ0 0.
Proof. intros. unfold za_same. repeat split; lia. Qed.

Definition TK_DET (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L + 5912)) (wz (dl_As L + 2750))
                         (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DET) fc None m' (seg_rom bsegs)).

Definition TK_BT (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (t : tree_id) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (dl_As L + bt_desc t)) x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_BUILD_TREE) fc None m' (seg_rom bsegs)).

Definition TK_R (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz rret) fc None m' (seg_rom bsegs)).

Definition TK_SCT (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (t : tree_id) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (dl_As L + toff t)) (wz (max_code X t)) x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZB_SCAN_TREE) fc None m' (seg_rom bsegs)).

Definition TK_DEC (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (mb SL OL : Z) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x13 x14 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 (wz SL) (wz OL) x13 x14 (wz mb) x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DEC) fc None m' (seg_rom bsegs)).

Definition TK_STA (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x11 x12 x13 x14 x15 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 (wz (ds_bi_valid X)) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 x15
                         (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_STA) fc None m' (seg_rom bsegs)).

Definition TK_DYN (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (mb : Z) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x11 x12 x13 x14 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 (wz (ds_bi_valid X)) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 (wz mb)
                         (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_DYN) fc None m' (seg_rom bsegs)).

Definition TK_TSB (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz TFB_RS) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) (wz (buf_ptrA L buf)) (wz len) (wz last) x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_TR_STORED_BLOCK) fc None m' (seg_rom bsegs)).

Definition TK_RS (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz TFB_RS) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) (wz len) (wz (buf_ptrA L buf)) (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz TFB_RS) fc None m' (seg_rom bsegs)).

Definition TK_IB (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz ZA_INIT_BLOCK) fc None m' (seg_rom bsegs)).

Definition TK_RI (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (rret : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR (wz rret) (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz rret) fc None m' (seg_rom bsegs)).

Definition TK_FIN (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (pcx : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (j : list byte) (m' : mem),
    TINVA Σ0 L lo r me Σ c X j m' ->
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz last) x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz pcx) fc None m' (seg_rom bsegs)).

Definition tfb_retA (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem) (Σ : rts RT) (c : Z) (Rfin : deflate_state) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) a0 a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom bsegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (tfW L lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREP haI bsegs m' L Rfin.

Section CTX.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Let spw : word := wz (bv_unsigned (r_sp r) + -128).
Let TI := TINVA Σ0 L lo r me.

Hypothesis AF : art_facts RT.
Hypothesis CTX : tfb_ctxA Σ0 L buf len last lo r me.

Lemma tctx_geom :
  lo + 1024 + 0x10000 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okA haI L /\ dlay_below L lo (bv_unsigned (r_sp r)) /\ bv_unsigned spw = bv_unsigned (r_sp r) + -128.
Proof using CTX.
ltac2:(KReplay.run1 (kr_t_Z_trfbA1 ()) ["KIT"; "CTX"] "p'0h04__x1h14FRS0h22Hah37__arithh44__ffh57__sat17h67__sat18h77__sat19h88__varmaph95__with:4__x2h;4cstrh<5cstr0h=5cstr1h>3BELh?3BOKh@2CRhA3FRMhB3FRShC3LAYhD2LOhE3LOShF3LOWhG2LVhH2RLhI3RLAhJ3SP0hK4SP16hL3TOPhM2TPhN7__sat20hO7__sat21hP1chQ1fhR1khS1ti006tc_beli016tc_boki029tc_crediti038tc_framei049tc_framesi057tc_lasti066tc_layi076tc_leni087tc_livei095tc_loi0:6tc_losi0;6tc_lowi0<6tc_sp0i0=7tc_sp16i0>6tc_topi0?5tc_tpp&0p;8p;1p;2p;3p;4p;7p;Bp;<g00TaR0k805Tg00DYj11Tg00VFj14Tg00<6R1j22Tg00Vdj1OTg00WBj1iTg00Xcj2UTg00JRR2j20Tg00YMj2HTg00Yjk204Tg00[Nj3{Tg00]2j1yTg0073j3BTg00<Sj25Tg00]Pj2pTg0091j2oTg00J5j2NTg004Qj2MTg00^0j1hTg00_Qj3CTg005Qj2eTg00_hj4cTg007Mj2bTg00`Hj1aTg00aej1`Tg00cGj2KTg00caj2_Tg00dAj2^Tg00dXR3j2]Tg00:Rj2\Tg00e2j1[Tg00eUj1ZTg00g6j2XTg00g\j2WTg00iEj2>Tg00iaR4j1GTg00Fej2@Tg00jAk401Tg00jhj1FTg00kMj2TTg00l5j3ITg00lYj2xTg00?Kj1wTg0051j1vTg00@Kj2QTg00@ij1uTg00AGj4tTg00Aej1rTg00BCj1qTg00CSj2PTg00E>j1nTg00FCj2kTg00G?j2jTg00Gkj3lTg00HJj4mTg00mJj3JTg00<nj1DTg00=Mj2ETg00>6j3LTg00>_j2gTg00?kj3sTg00T>j2RTg00Jnj4STg00mmj7dTg00nQj2zTg00I<j4=Tg00Bnj1;Tg0108lB|Tg010^l<}Tg00E`j3~Tg00KYj7VTg00L=k800Tf0R5#1#1p=9%15#1#1#1p=A%;5#;#;#;p=<%;5#;p=Y%15#1#1#1#1#1#1#1p=?g00S`R6/05p=3g00OeR7P7P7g00LaR8P8P8g011CP4P4P4P1g011cf4R1f3R9f2R:g012FR;f1R<P5MB|p>03P7P8P3P4P2g013lP1P9P:g014NR2P<P5M<}p>021R85p=8A~8<5p=7P:g00MfR4g00NER3P3g00NeR=P8P<g00M?P5CSg00OER>FVp=6P9P4P3P3P=P:P<P5L00p=:P<P4P3P3P=P5P>FVp=fp,3CTXp,3Σ0R>p,1LR?p,3bufR@p,3lenRAp,4lastRBp,2loRCp,1rRDp,2meREL05P0P>P?P@PAPBPCPDPEg00R;RE#1R0#9RF#1RG#9RH#1RI#1#9RJ#4RK,2C%9J#ARJ#4RL'2%OHRM%iD'URN'0RO%4GRG,2NRP%40RQ%<0RR#4RS'HRT'0RU%YERV#<#<#<#1#<#<#1#9#A#?#?#4RW/0CRXg0163004?RYA{?CNRZp,3spw,UM%yIRI,2NR[5B8R\'5R]'5R^'5R_'5R`'5P5g017P,2C/0N1pNGRa=B86g019=,0Pp,2RTRP/o>Rbg01:b'N/0C10Nb1M88Rb%h?9Cb51eP>9Cb<[]P1M87RbP8P7P<P5Cc1bP>Rc3C%a?R?,0<%AV#4,2?%`5,2<%4F'N'0'5'5XR7,K7XQ8,K81_bcRc/^;Rb/]2R7g01<F1\P>'0%[M%ZDg01>2,XM3B1W@A%3A%4HRH,HQR@,>A'5%3B%4E,0B'5POP`P7%GcR7%G;R`'2RO%G2RB'0RAPbPOPcP71@87P`1@8`I03PB1@8BI02f5ROH01RbPA%F2R2%3BRB%FcRc%37R7%F;R;%3`R`1TQHRD1>6QRP%3H1>6@[[R>%3QRFg01?OR?AIQH<UW2RH%3@\?^2FRV1xNGRd%3N%3G%3a[[Rag00PDRe#wRf%veRgP81Q8:P<%u8CtRh%r8Ri%q8Rj1P8ERE%8KRk%8LRl'7Rm'71P80R056j%n3Rn17Ek/7l=6j0C:1kj=RlP5P:g00R`Rkg00S@Ro'@1j5:=BkodAl86<CmRob4b8b9X08X:812KLRk,25/0<12<K/2L/0:[^08^:8P5PNPCfGRLO3b3b5b6b7b=b<b;b1PUP_PbPAP2PBPcP7P;P`1TQS%3S1>6T[\PAIQS<V?X2F%3T\?^2FPDP>PHPVPdPaPfPg1Q8<RFPiPj%8G,7ER?%1J#9#A#?#?#?#4RJ#856jRSPn%8QRQ%OR5J896j?C:PlPob4b8b9X08125G/0J12<GRG/0T[^08P5PNPLO2b3b5b6b7bNbOb=b<b;b1PXP^PbPAP2PBPcP7P;P`PDP>PHPVPdPaPfPgPFPiPj%8WRF=6jER^PnP^C:PlPob4b8b9X0810W510W<RW[^08P5PCfDR^O2b3b5b6b7b=b<b;b1PYP]f;R]PZP\f:RTPbPAP2PBPcP7P;P`PDP>PHPVPdPag00Q0Ra#DRd#D#D,E81E8d1E8a5L85L8g00QO'g=sefPgPhPiPjA6jF0PnPjPSPnPj170m=6jEPnPjP4P3P3P=1R86%8I,7ERE56jP8PEg01?kAJ8QMCS,fjFdC:C:C:PlPob4b8b9X08X:810GJ129k/0:129IRI#31>I@'5[[\W^08^:8P5PCPNP^fEPLO5b3b5b6b7b=b<b;b1,z[P\eC=C=C=C=C=WIWHW?WMW@WBWAWGWJWFX>ZXCYXEXWLWKWDf?f>f=f<P]PTf9f8f7f6POP1P9P:P<P5O@n80000000010000101@110910=10>10:10610010;10<10810310410210?101107105bSo"). Qed.

Lemma tfW_client : forall Σ c, za_same RT Σ0 Σ c -> wclient (tfW L lo r) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof using CTX.
  intros Σ c (LVe & FRe & SPe & _). destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV (f & k & INf & F1 & F2) FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. pose proof BEL as B0. below_openA B0.
  unfold tfW. rewrite LVe, FRe.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [apply LV; do 4 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ab L), 65536; split; [apply LV; left; reflexivity| lia]|].
  apply wclient_nil.
Qed.

Lemma tfW_lib : forall x, in_ranges LIB_FP x -> outside (tfW L lo r) x.
Proof using CTX.
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  destruct (la_s _ _ LAY) as (_ & _ & _ & Hs). destruct (la_b _ _ LAY) as (_ & _ & _ & Hb). destruct (la_S _ _ LAY) as (_ & _ & _ & HS).
  cbn [di_top haI] in Hs, Hb, HS.
  unfold tfW. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma tfW_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (tfW L lo r) x.
Proof using CTX.
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z5, Z6.
  pose proof (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold tfW. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma tfW_zsh_disj : disjoint_from (tfW L lo r) (shad (dl_S L)) 14.
Proof using CTX.
  destruct CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z5, Z6.
  pose proof (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold tfW. cbn [disjoint_from]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvA_AM : forall Σ c (m : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -128) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (tfW L lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM). exact (tfW_client Σ c ZS).
Qed.

Lemma tinvA_AM : forall Σ c X j m, TI Σ c X j m ->
  forall m', munch (tfW L lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c X j m (_ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvA_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvA_silent : forall Σ c (m m' : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -128) lo -> za_same RT Σ0 Σ c ->
  munch (tfW L lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -128) ->
  denvA RT Σ m' L (bv_unsigned (r_sp r) + -128) lo.
Proof using AF CTX.
  intros Σ c m m' ENV ZS MU WM MI STK. pose proof (denvA_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  - exact (zsh_munch bsegs _ m m' (dl_S L) 14 ZSH0 MU tfW_zsh_disj).
  - apply (LIB_A_of_munch m m' _ LB MU). exact tfW_lib.
Qed.

Lemma tinvA_intro : forall m' X j,
  denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  munch (tfW L lo r) me m' -> wmono bsegs me m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -128) ->
  DREP haI bsegs m' L X ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -128) (CB 24 j :: tfA_saved r) ->
  TI Σ0 0 X j m'.
Proof using AF CTX.
  intros m' X j ENV MU WM MI STK DR FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (tfW_client Σ0 0 (za_same_refl0 Σ0)).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -128) with (bv_unsigned (r_sp r) + (-8) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + exact (zsh_munch bsegs _ me m' (dl_S L) 14 ZSH0 MU tfW_zsh_disj).
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact tfW_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact (za_same_refl0 Σ0)].
Qed.

Lemma tinvA_silent : forall Σ c X j m m' X' j',
  TI Σ c X j m -> munch (tfW L lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -128) ->
  DREP haI bsegs m' L X' ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -128) (CB 24 j' :: tfA_saved r) ->
  TI Σ c X' j' m'.
Proof using AF CTX.
  intros Σ c X j m m' X' j' TI0 MU WM MI STK DR FR.
  destruct TI0 as (_ & _ & ENV & PR & WM0 & ZS).
  split; [exact DR|]. split; [exact FR|]. split.
  - exact (denvA_silent Σ c m m' ENV ZS MU WM MI STK).
  - split; [| split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma tinvA_call : forall Σ Σ' c cost X j m m' X' Wc,
  TI Σ c X j m ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -128) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -128) Wc m m' ->
  (forall x, outside (tfW L lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -128 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREP haI bsegs m' L X' ->
  TI Σ' (c + cost) X' j m'.
Proof using AF CTX.
  intros Σ Σ' c cost X j m m' X' Wc TI0 RA ZS' PR' HWo HWf DR.
  destruct TI0 as (_ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  unfold ZA_TRFB_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -128) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split; [exact DR|]. split.
  - apply (rw_cells_agree bsegs m m' _ _ FR). pose proof (rw_cells_bound bsegs m _ _ FR) as B.
    change (cells_size (CB 24 j :: tfA_saved r)) with 128%nat in B |- *.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [left; unfold USTACK_TOP; lia| apply HWf; lia].
  - split; [| split; [| split]].
    + apply (denvA_ret RT AF Σ Σ' m m' L _ lo cost Wc ENV); [destruct (la_S _ _ LAY) as (_ & H8 & _); exact H8| exact RA| exact ZS'| exact PR'| |].
      * intros x Hx. apply HWo. exact (tfW_zsh x Hx).
      * intros x Hx. apply HWo. exact (tfW_lib x Hx).
    + intros a Ha Ho. destruct ZS as (LVe & FRe & SPe & _). rewrite (PR' a); [exact (PR a Ha Ho)| | apply HWo; exact Ho].
      apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r))); [exact Ha| rewrite LVe; auto| rewrite FRe; auto| lia].
    + destruct RA as (_ & _ & WM' & _). exact (wmono_trans _ _ _ _ WM0 WM').
    + exact (za_same_trans _ _ _ _ _ ZS ZS').
Qed.

Lemma cps_of_evtK : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt bsegs (fun ms' => cps bsegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps bsegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF.
  intros Σ PMc Qc ms MST W. eapply cps_seq.
  - apply (asta_evt' RT AF Σ PMc (eq ms) (fun ms' => cps bsegs (ASTA RT Σ PMc (eq ms')) Qc) MST). intros ms0 <-. exact W.
  - intros T c HA Hk. destruct (ASTA_unpack RT Σ _ _ c HA) as (ms1 & Q1 & HA1). exact (Q1 T c HA1 Hk).
Qed.

Lemma tfb_epiA : forall Σ c (Rfin : deflate_state), TK_FIN Σ0 L buf len last lo r me TFB_EPI Σ c (tfb_retA Σ0 L buf len last lo r me Σ c Rfin) Rfin.
Proof using AF CTX.
  intros Σ c Rfin. unfold TK_FIN. cbv delta [spw]. intros F0 fc0. intros until m'. intros TI0. unfold TFB_EPI.
  pose proof tctx_geom as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (proj1 (Zh_kit.rw_cells_app m' _ [CB 24 j] (tfA_saved r)) FR) as [_ FRS']. cbn [cells_size csize Nat.add] in FRS'. unfold tfA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -128 + Z.of_nat 24) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. change (cells_size (CB 24 j :: tfA_saved r)) with 128%nat in FR.
  replace (bv_unsigned (r_sp r) + -128 + Z.of_nat 128) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold tfb_retA. do 17 eexists. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS| exact DR].
Qed.

End CTX.
End KIT.
