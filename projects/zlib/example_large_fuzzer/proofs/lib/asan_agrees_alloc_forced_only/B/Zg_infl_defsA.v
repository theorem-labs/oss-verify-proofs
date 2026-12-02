(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_infl_defsA () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface@arr_get_set_sameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIfaceAarr_get_set_otherc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA4PATGC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3ixPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P<Zg_infl_defs4PATGK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState8is_flagsK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_modeI47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_inputC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_defs3ISRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_defs4OBYTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Z_zriA5bk_okI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState8ic_inputC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_wrapK47Corelib4Init5Logic3and01I47Corelib4Init5Logic2or00C47Corelib4Init5Logic3notK47Corelib4Init5Logic2or01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7and_indK47Corelib4Init5Logic2or02C47Corelib4Init5Logic6or_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_defs7ix_haswC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_cC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_defs8ix_inputC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_defs8ix_rest0I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_headC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_putC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_leftC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=is_window_blkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA7ix_haswC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_rest0C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState9ic_outbufI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4HEADC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3BADC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5FLAGSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4HCRCI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ictx00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5icall00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5iregs00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z5ZProg3blkI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4PATIK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Peano2le00K47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04I47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState9is_windowC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_defs6NOPUTbK47Corelib4Init9Datatypes4bool02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA=PATG_step_outC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_setK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201C47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2AMc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA9arm_stmtgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_flushC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA9arm_entryI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_ok00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3IΣC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeD4WINVC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z@RefInflateSafeTY3ATYC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface7za_sameI47Corelib4Init5Logic2ex00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6I_lift9asta_evt'I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0K46Stdlib9micromega7EnvRing5PExpr04K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS<cps_realizesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA8arm_cpsgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5IPOSTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z@RefInflateSafeTY3wofI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA?IPOSTJ_of_IPOSTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;ASTA_conseqc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA9arm_cpsJgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6IPOSTJI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4ares00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA4NBGhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ILEAVEc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA4NBGkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ILOOPhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA6ILOOPkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA@ILOOPk_of_ILOOPhK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4ares01K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4ares02I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5iscrh00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA5IMEMKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA7iframeKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6isavedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ifakeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_loC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ix_spbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ix_LC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep4il_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3iinC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ioutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2CPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_m0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_retc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA5IMEMFc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA7iframeFC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5ir_inC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA<iframe_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep4IREPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_iimgA4haIIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeH6pulledC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P<Zg_infl_defs:pulled_eqsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zg_infl_defsA9PATG_regsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4IMEMC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_nextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA9IMEM_regsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA:IMEMK_regsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA;ILOOPk_regsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sig00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeD4REGSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_bitsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z@RefInflateArmLib5pullrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_haveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_holdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeD2HBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P<Zg_infl_defs;REGS_hold64K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02C47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeH;pulled_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P<Zg_infl_defs9pull_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P<Zg_infl_defs<nbG_r1_factsC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z9land_onesK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeD4COREC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeD2MFC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeD2WF".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition PATG (X : ictx) (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  is_wrap s = 5 /\ is_wbits s = 15 /\ is_head s = 0
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_put r = 0 /\ ir_out r = ir_left r))
  /\ ~ (FLAGS <= is_mode s <= HCRC)
  /\ (is_window_blk s <> None -> ix_hasw X = true)
  /\ ic_input (w_c w) = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ ISR s
  /\ OBYT X w
  /\ bk_ok s.

Lemma PATG_P : forall X w, PATG X w -> Zg_infl_defs.PATG (ixP X) w.
Proof. intros X [s c r] H. unfold PATG, Zg_infl_defs.PATG in *. cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in *. tauto. Qed.
Lemma PATG_of_P : forall X w, Zg_infl_defs.PATG (ixP X) w -> bk_ok (w_s w) -> PATG X w.
Proof. intros X [s c r] H B. unfold PATG, Zg_infl_defs.PATG in *. cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in *. tauto. Qed.
Lemma PATG_bk : forall X s c r, PATG X (mkW s c r) -> bk_ok s.
Proof. intros X s c r (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H). exact H. Qed.

(* PATG_of_PATI not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
Lemma PATG_regs : forall X s c r r1, PATG X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r -> PATG X (mkW s c r1).
Proof. intros X s c r r1 H E1 E2 E3. unfold PATG, Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3. exact H. Qed.

(* PATG_noput not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
(* PATG_bufs not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
Lemma PATG_step_out : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = 0 ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & _ & _ & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & _ & _ & P16) & P17) E1 E2 E3 E4 NG E6 E7 E8 E9 E10 HO HN HI HBK.
  unfold PATG, Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E6, E7, E8, E10. rewrite E9 in *.
  repeat (split; [first [assumption | left; assumption]|]). split; [|exact (HBK P17)]. repeat (split; [assumption|]). assumption.
Qed.

Lemma PATG_step : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = 0 ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' HP E1 E2 E3 E4 NG E6 E7 E8 E9 E10 E11 E12 HN HI HBK.
  eapply PATG_step_out; try eassumption. rewrite E9, E11, E12.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & H & _) & _). exact H.
Qed.

Lemma PATG_step_put : forall X s c r s' c' r' v, PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = 0 ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = arr_set (ic_outbuf c) (ir_put r) v -> 0 <= v < 256 -> 0 <= ir_put r < arr_len (ic_outbuf c) ->
  ir_put r' = ir_put r + 1 -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' v (P1 & P2 & P3 & _ & _ & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & _ & _ & P16) & PBK) E1 E2 E3 E4 NG E6 E7 E8 Hv Hp E9 E10 HO HN HI HBK.
  unfold PATG, Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E6, E7, E8, E9, E10. rewrite E9 in HO. rewrite arr_len_set.
  repeat (split; [first [assumption | left; assumption]|]).
  split; [|exact (HBK PBK)].
  split; [|split; [exact P13| split; [exact HO| split; [rewrite <- E9; exact HN| exact P16]]]].
  intros i Hi. destruct (Z.eq_dec i (ir_put r)) as [->|NE].
  - rewrite arr_get_set_same by lia. exact Hv.
  - rewrite arr_get_set_other by lia. apply P12. lia.
Qed.

Lemma PATG_step_bad : forall X s c r s' c' r', PATG X (mkW s c r) -> is_mode s = HEAD ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s ->
  is_mode s' = BAD -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & P14 & P15 & P16) & P17) HM E1 E2 E3 E4 EM E6 E7 E8 E9 E10 E11 E12 HI HBK.
  specialize (HBK P17).
  unfold PATG, Z_infl_defs.OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E4, E6, E7, E8, E9, E10, E11, E12, EM.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split. { destruct P4 as [F0|(F1 & _ & F3 & F4)]; [left; exact F0| right; split; [exact F1|]; split; [right; reflexivity|]; split; assumption]. }
  split; [unfold BAD, FLAGS, HCRC; lia|]. split; [exact P6|]. split; [exact P7|]. split; [exact P8|]. split; [exact P9|]. split; [exact P10|].
  split; [exact HI|]. split; [|exact HBK]. split; [exact P12|]. split; [exact P13|]. split; [exact P14|]. split; [reflexivity| exact P16].
Qed.

Lemma PATG_bufsA : forall X s c r, PATG X (mkW s c r) ->
  ic_input c = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31.
Proof.
  intros X s c r (_ & _ & _ & _ & _ & _ & P7 & P8 & P9 & P10 & _).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in *. repeat split; assumption.
Qed.

(* PATG_flags0 not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
Section StatesG.
Variable RT : rt_sig.

Definition arm_stmtg (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm w) ms' /\ PATG X (wof (arm w))) ms.

Definition arm_cpsg (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  fdfs_only PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOST RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Definition arm_cpsJg (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  fdfs_only PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (arm w) ms' /\ PATG X (wof (arm w))) cf).

Hypothesis AF : art_facts RT.

Lemma arm_cpsg_of_stmtg : forall flush M PC arm, arm_stmtg flush M PC arm -> arm_cpsg flush M PC arm 0.
Proof.
  intros flush M PC arm H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM _ T cf Hcf Hk.
  pose proof (H X w Σ x11 x12 ms EF HL XO HS HW HT HP HM) as W.
  apply (cps_realizes bsegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : ms = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hcf).
  intros cf' H'. apply Hk. exists Σ. split; [| exact H']. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| lia].
Qed.

Lemma arm_cpsJg_of_cpsg : forall flush M PC arm cost, arm_cpsg flush M PC arm cost -> arm_cpsJg flush M PC arm cost.
Proof.
  intros flush M PC arm cost H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM HC T cf Hcf Hk.
  apply (H X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM HC T cf Hcf).
  intros cf' (Σ' & ZS & HA'). apply Hk. exists Σ'. split; [exact ZS|].
  eapply ASTA_conseq; [exact HA'|]. intros ms' HH. destruct HH as [H1 H2]. split; [exact (IPOSTJ_of_IPOST _ _ _ _ _ _ H1)| exact H2].
Qed.

Definition NBGk (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPk RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition NBGh (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPh RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition NBGq (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r0 : iregs) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPh RT X (mkW s c r0) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').

(* NBGk_of_NBGh not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
Definition iframeF (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j8 j16 j232 j320 j544 j552, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells bsegs m (ix_spb X) (iframe_cells X r0 (wz (ir_ret r0)) j0 j8 j16 j232 j320 j544 j552).
Definition IMEMF := IMEMg iframeF.
Definition IMEMF_intro := IMEMg_intro iframeF.

(* IMEMF_of_IMEMK not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
End StatesG.

Lemma PATG_pulledA : forall X s c r r1, PATG X (mkW s c r) -> pulled r r1 -> PATG X (mkW s c r1).
Proof. intros X s c r r1 HP HQ. destruct (Zg_infl_defs.pulled_eqs _ _ HQ) as (E1 & E2 & _ & E4 & _). eapply PATG_regs; [exact HP| assumption..]. Qed.
Definition PATG_pulled := PATG_pulledA.

(* IMEM_pulledA not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
(* IMEMK_pulledA not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
(* ILOOPk_pulledA not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
Lemma nbG_r1_factsJ : forall c r r1 n, REGS c r -> arr_len (ic_input c) < 2^31 -> n <= 32 ->
  ((r1 = r /\ n <= ir_bits r) \/ (r1 = RefInflateArmLib.pullr c r /\ 0 < ir_have r /\ ir_bits r < n <= ir_bits r + 8)) ->
  ir_in r1 = ir_in r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_put r1 = ir_put r /\ ir_left r1 = ir_left r
  /\ n <= ir_bits r1 <= 63 /\ 0 <= ir_hold r1 < 2^64 /\ 0 <= ir_have r1 < 2^32 /\ 0 <= ir_next r1.
Proof.
  intros c r r1 n HR Hin Hn HR1.
  pose proof HR as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo). pose proof (Zg_infl_defs.REGS_hold64 c r HR) as RH64.
  destruct HR1 as [[-> Hb]|(-> & Hh & Hb)].
  - repeat split; lia.
  - destruct (Zg_infl_defs.pull_step c r r HR (proj1 RB) (pulled_refl r Rh (conj RB RH)) Hh ltac:(lia)) as (HR1 & HPL & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    exact (Zg_infl_defs.nbG_r1_facts c r _ n HR1 HPL ltac:(rewrite E6; lia)).
Qed.

(* pulled_of_J not carried (large-only 1.3.1 replay; no text cites it, substrings and replay tables included) *)
Lemma stub_zx32 : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x H. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. change (2^32) with 4294967296. lia. Qed.
Lemma stub_shl3 : forall x, Z.shiftl x 3 = 8 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8. lia. Qed.

Lemma put_rangeG : forall X w, WINV w -> PATG X w -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)).
Proof.
  intros X [s c r] (_ & HR & _) HP. destruct HR as (_ & _ & _ & Rp & Rl & Rpl & _).
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & Ho & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_rest0] in *. lia.
Qed.

