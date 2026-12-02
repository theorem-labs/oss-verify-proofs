(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_infl_c_kitA () := "C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_ok00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3IΣI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA7ix_liveI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA9ix_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ix_sp0I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ix_LK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_NIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_NOC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5xo_sfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_sfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_skC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ix_cfrC56Stdlib6ZArith6BinInt1Z3subC46Stdlib5Lists4List2InC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6xo_layC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep4il_SC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_loC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_AsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep8sh_apartC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_FrK47Corelib4Init9Datatypes4prod01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@af_fshadow_apartC47Corelib4Init5Logic5proj1C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit9shad_monoC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr04K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3divK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit8shad_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA7xo_nichC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA7xo_nochC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_rest0C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init5Logic3and01C47Corelib4Init9Datatypes6lengthI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_inputC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7fs_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5apartK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega5Psatz06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA7ix_haswC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_AwI47Corelib4Init5Logic2ex00K46Stdlib9micromega5Tauto8GFormula06I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ictx00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic5False00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA6ix_WfTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit7wclientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8xo_stateC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ix_WfSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowC47Corelib4Init5Logic5proj2K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA;wclient_WfSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit<wclient_consC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6xo_winC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8xo_stackC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ix_spbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_spC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINI47Corelib4Init5Logic4True00C47Corelib4Init5Logic7and_indC47Corelib4Init5Logic6or_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4IMEMC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6iframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6isavedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ifakeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_cC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3iinC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_putC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ioutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2CPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_m0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA5IMEMKc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA7iframeKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA<iframe_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5ir_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_retC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_leftC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep4IREPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_iimgA4haIIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5iregs00K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5icall00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_gpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_tpK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5iscrh01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA6ILOOPkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h5C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h6C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h7C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h10C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h11C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h12C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h13C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h14C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h15C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h17C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h19C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h21C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h22C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h23C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h24C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h26C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h28C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h29C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h30C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h31C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2hFC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3hfcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ILOOPhc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA=IMEMK_of_IMEMI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5iscrh00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ILOOPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA?ILOOPh_of_ILOOPc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA@ILOOPk_of_ILOOPhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5hhomec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA:IMEMK_regs".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac with_regs tac :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
  lazymatch R with
  | TNode
      (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x31) TEmpty) (Some ?x15) TEmpty) (Some ?x7) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x3)
                (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?x11) (TNode TEmpty (Some ?x27) TEmpty)))
         (Some ?x1) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x21) TEmpty)) (Some ?x5)
                       (TNode (TNode TEmpty (Some ?x20) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x29) TEmpty))))
      None
      (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x23) TEmpty)) (Some ?x4)
                    (TNode (TNode TEmpty (Some ?x24) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x28) TEmpty))) (Some ?x2)
         (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?x22) TEmpty)) (Some ?x6)
                (TNode (TNode TEmpty (Some ?x26) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x30) TEmpty))))
    => tac x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31
  | mkR ?x1 ?x2 ?x3 ?x4 ?x5 ?x6 ?x7 ?x8 ?x9 ?x10 ?x11 ?x12 ?x13 ?x14 ?x15 ?x16 ?x17 ?x18 ?x19 ?x24 ?x20 ?x26 ?x25 ?x23 ?x21 ?x22 ?x27 ?x28 ?x29 ?x30 ?x31
    => tac x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31
  end end.

Section KIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ix_zsh_apart : forall X Σ (m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m ->
  (shad (il_S (ix_L X)) + 14 <= il_NI (ix_L X) \/ il_NI (ix_L X) + arr_len (ix_input X) <= shad (il_S (ix_L X)))
  /\ (shad (il_S (ix_L X)) + 14 <= il_NO (ix_L X) \/ il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= shad (il_S (ix_L X))).
Proof using AF.
  intros X Σ m XO (LV & FRS & SP0) HA. destruct (xo_sf _ XO) as (INf & F1 & F2). pose proof (xo_lay _ XO) as (S0 & S8 & _).
  assert (INf' : In (ix_sf X, ix_sk X) (rt_frames RT Σ)) by (rewrite FRS; right; exact INf).
  pose proof (proj1 (af_fshadow_apart RT AF Σ m _ _ HA INf')) as FS. rewrite LV in FS.
  pose proof (shad_mono (ix_sf X) (il_S (ix_L X)) F1) as M1.
  pose proof (shad_mono (il_S (ix_L X) + 112) (ix_sf X + fs_size (ix_sk X)) ltac:(lia)) as M2.
  rewrite (shad_add (il_S (ix_L X)) 112) in M2 by lia. change (112 / 8) with 14 in M2.
  destruct (xo_nich _ XO) as (p & k & INp & P1 & P2 & _). destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _).
  pose proof (FS p k INp). pose proof (FS q l INq). split; lia.
Qed.

Definition ix_WfT (X : ictx) : list ivl := (il_As (ix_L X) + 7160, il_As (ix_L X) + 7176) :: ix_WfS X.
Lemma wclient_WfT : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ix_WfT X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO HS. pose proof HS as (LV & FRS & SP0). pose proof (xo_state _ XO) as XAs. unfold ix_WfT.
  apply wclient_cons; [| exact (wclient_WfS RT X Σ XO HS)].
  intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

Lemma ix_win_live : forall X Σ, ix_ok X -> IΣ RT X Σ -> ix_hasw X = true -> In (il_Aw (ix_L X), ZI_WIN) (rt_live RT Σ).
Proof. intros X Σ XO (LV & _ & _) HW. rewrite LV. exact (proj1 (proj2 (proj2 (proj2 (xo_win _ XO HW))))). Qed.
End KIT.

Lemma xo_stack' : forall X, ix_ok X ->
  ix_lo X + 0x10200 <= ix_spb X /\ 0x7fff7f800000 <= ix_lo X /\ bv_unsigned (ix_sp X) + 16 <= 2^47 /\ bv_unsigned (ix_sp X) mod 16 = 0
  /\ ix_spb X + 672 <= bv_unsigned (ix_sp X) <= ix_spb X + 688 /\ ix_spb X mod 32 = 0 /\ bv_unsigned (ix_sp X) <= ix_sp0 X /\ ix_sp0 X - STACK_WIN <= ix_lo X.
Proof. intros X XO. pose proof (xo_stack _ XO). lia. Qed.
Lemma xo_lay' : forall X, ix_ok X -> 0 < il_S (ix_L X) /\ il_S (ix_L X) mod 8 = 0 /\ il_S (ix_L X) + 112 <= ix_lo X /\ 0x5f9a00 <= il_S (ix_L X).
Proof. intros X XO. pose proof (xo_lay _ XO). tauto. Qed.
Lemma xo_laysep : forall X, ix_ok X ->
  (il_S (ix_L X) + 112 <= il_As (ix_L X) \/ il_As (ix_L X) + ZI_SIZE <= il_S (ix_L X))
  /\ (il_As (ix_L X) + ZI_SIZE <= shad (il_S (ix_L X)) \/ shad (il_S (ix_L X)) + 14 <= il_As (ix_L X))
  /\ (il_S (ix_L X) + 112 <= shad (il_S (ix_L X)) \/ shad (il_S (ix_L X)) + 14 <= il_S (ix_L X)).
Proof. intros X XO. pose proof (xo_lay _ XO) as H. unfold apart, sh_apart in H. change (112 / 8) with 14 in H. tauto. Qed.
Lemma xo_win' : forall X, ix_ok X -> ix_hasw X = true ->
  0 < il_Aw (ix_L X) /\ il_Aw (ix_L X) mod 16 = 0 /\ il_Aw (ix_L X) + ZI_WIN <= ix_lo X /\ In (il_Aw (ix_L X), ZI_WIN) (ix_live X).
Proof. intros X XO HW. pose proof (xo_win _ XO HW). tauto. Qed.
Ltac ix_openk XO :=
  let a := fresh "XSt" in let b := fresh "XAs" in let c := fresh "XNi" in let d := fresh "XNo" in let e := fresh "XLay" in
  pose proof (xo_stack' _ XO) as a; pose proof (xo_state _ XO) as b; pose proof (xo_ni _ XO) as c; pose proof (xo_no _ XO) as d;
  pose proof (xo_lay' _ XO) as e.
Ltac ix_sepS XO := let H := fresh "XSEP" in pose proof (xo_laysep _ XO) as H.

Ltac maW_cases :=
  let lo := fresh "lo" in let hi := fresh "hi" in let Hin := fresh "Hin" in
  intros lo hi Hin; cbn [In] in Hin; repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [ .. | destruct Hin ].
Ltac maW_cases3 x R :=
  let lo := fresh "lo" in let hi := fresh "hi" in let Hin := fresh "Hin" in
  intros lo hi x Hin R; cbn [In] in Hin; repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [ .. | destruct Hin ].

Ltac ma_close_common RT AF X Σ m m1 MU WM XO HS HA intro_lemma frame_tac :=
  let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in let XSEP := fresh "XSEP" in
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
  pose proof (xo_laysep _ XO) as XSEP;
  itr_groupsA MU WM;
  apply intro_lemma; ired;
  [ frame_tac
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ => clear - XSt XLay XAs XNo; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in let FSL := fresh "FSL" in let FRL := fresh "FRL" in
    let q := fresh "q" in let l := fresh "l" in let INq := fresh "INq" in let Q1 := fresh "Q" in let Q2 := fresh "Q" in let H1 := fresh "FS" in let H2 := fresh "FS" in
    pose proof (xo_fr _ XO) as XFr; unfold apart, sh_apart in XFr;
    pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF; unfold SHB, K_HIGH_SHADOW_hi in SRF;
    pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FRL);
    destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _); pose proof (FSL q l INq) as H1; pose proof (FRL q l INq) as H2;
    eapply ifake_munch; [eassumption| exact MU| exact WM|];
    maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ =>
      clear - XSt XLay XAs XNo XFr SRF FSS FSA Q1 Q2 H1 H2; lia end
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells bsegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; close_cells ZS end
          | lazymatch goal with ZS : izs _ bsegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        lazymatch goal with GA : rw_cells bsegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption | lazymatch goal with GT : rw_cells bsegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | assumption| assumption| assumption
                      | first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | assumption
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia] ] end
  | assumption ].

Ltac ma_close_imem RT AF m c :=
  lazymatch goal with |- IMEM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 8 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end)
  end end.

Definition iframeK (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j8 j16 j232 j320 j544 j552, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r /\ ir_left r0 = ir_left r)
    /\ rw_cells bsegs m (ix_spb X) (iframe_cells X r0 (wz (ir_ret r0)) j0 j8 j16 j232 j320 j544 j552).
Definition IMEMK := IMEMg iframeK.
Definition IMEMK_intro := IMEMg_intro iframeK.

Lemma IMEMK_of_IMEM : forall X w m, IMEM X w m -> IMEMK X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR]. destruct HF as (j0 & j8 & j16 & j232 & j320 & j544 & j552 & HF).
  exists (w_r w), j0, j8, j16, j232, j320, j544, j552. split; [repeat split; reflexivity| exact HF].
Qed.

Lemma IMEMK_regs : forall X s c r r' m, IMEMK X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ir_left r' = ir_left r -> IMEMK X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E1 E2 E3 E4 E5. unfold IMEMK, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (F1 & F2 & F3 & F4 & F5) & HF). exists r0, j0, j8, j16, j232, j320, j544, j552.
  rewrite E1, E2, E3, E4, E5. split; [repeat split; assumption| exact HF].
Qed.

Section K.
Variable RT : rt_sig.

Definition ILOOPk (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (h25 q) (h26 q) (wz (ix_Fr X)) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom bsegs)
    /\ IMEMK X w m /\ ART RT Σ m.

Lemma ILOOPk_intro : forall X w Σ pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x21 = wz SHB -> x27 = wz (ix_Fr X) ->
  IMEMK X w m -> ART RT Σ m ->
  ILOOPk X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILOOPk. eexists. split; [reflexivity| split; assumption]. Qed.

Lemma ILOOPk_of_ILOOPh : forall X w Σ pc q ms, ILOOPh RT X w Σ pc q ms -> ILOOPk X w Σ pc q ms.
Proof.
  (* by hand (the 1.3.1 replay named the old record's h21); IMEM gives IMEMK *)
  intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E|]. split; [exact (IMEMK_of_IMEM X w m HM)| exact HA].
Qed.
(* large's own lemma at the 1.4 ILOOP (x26 / h26 for the 1.3.1 x22 / h22, as B/Z_infl_defsA's ILOOPh_of_ILOOP) *)
Lemma ILOOPk_of_ILOOP : forall X w Σ pc x10 x11 x12 x26 x29 ms, ILOOP RT X w Σ pc x10 x11 x12 x26 x29 ms ->
  exists q, ILOOPk X w Σ pc q ms /\ h10 q = x10 /\ h11 q = x11 /\ h12 q = x12 /\ h26 q = x26 /\ h29 q = x29 /\ hhome X (w_r w) q.
Proof.
  (* by hand, through ILOOPh_of_ILOOP (the 1.4 ILOOP's 4th dispatch home is x26) *)
  intros X w Σ pc x10 x11 x12 x26 x29 ms H.
  destruct (ILOOPh_of_ILOOP RT X w Σ pc x10 x11 x12 x26 x29 ms H) as (q & Hq & R).
  exists q. split; [exact (ILOOPk_of_ILOOPh X w Σ pc q ms Hq)| exact R].
Qed.
Lemma ILOOPk_regs : forall X s c r r' Σ pc q ms, ILOOPk X (mkW s c r) Σ pc q ms ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ir_left r' = ir_left r -> ILOOPk X (mkW s c r') Σ pc q ms.
Proof.
  intros X s c r r' Σ pc q ms (m & E & HM & HA) E1 E2 E3 E4 E5. exists m. split; [exact E|]. split; [| exact HA].
  eapply IMEMK_regs; [exact HM| assumption..].
Qed.

Definition NBJk (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (n : Z) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, NEEDBITS n (mkW s c r) = ARun tt (mkW s c r1)
                  /\ ((r1 = r /\ n <= ir_bits r) \/ (r1 = pullr c r /\ 0 < ir_have r /\ ir_bits r < n <= ir_bits r + 8))
                  /\ ILOOPk X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, NEEDBITS n (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ r1 = pullr c r) /\ ILEAVE RT X (mkW s c r1) Σ ms').
End K.

Ltac iarm_openk HL :=
  let m := fresh "m" in let r0 := fresh "r0" in
  let j0 := fresh "j0" in let j8 := fresh "j8" in let j16 := fresh "j16" in let j232 := fresh "j232" in let j320 := fresh "j320" in let j544 := fresh "j544" in let j552 := fresh "j552" in
  let F1 := fresh "Fin" in let F2 := fresh "Fout" in let F3 := fresh "Fput" in let F4 := fresh "Fret" in let F5 := fresh "Fleft" in
  let FRM := fresh "FRM" in let SAV := fresh "SAV" in let FAK := fresh "FAK" in let STK := fresh "STK" in let ZS := fresh "ZS" in let ST := fresh "ST" in
  let ZSH := fresh "ZSH" in let IN := fresh "IN" in let OUT := fresh "OUT" in let MI := fresh "MI" in let CPA := fresh "CPA" in let WM0 := fresh "WM0" in let HA := fresh "HA" in
  destruct HL as (m & -> & ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (F1 & F2 & F3 & F4 & F5) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0) & HA);
  unfold iframe_cells, islots in FRM; cbv zeta in FRM; rewrite F1, F2, F3, F4, F5 in FRM; clear F1 F2 F3 F4 F5;
  unfold iout in OUT; cbn [w_s w_c w_r] in *.

Ltac ma_close_imemk RT AF m c :=
  lazymatch goal with |- IMEMK ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMK_intro
    ltac:(idtac; lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 7 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end)
  (* 1.4 B's iframeK has 7 junk lists (j0 j8 j16 j232 j320 j544 j552), so 7 eexists
     reach the (Fin .. Fleft) /\ FRM split; 1.3.1's 8 split FRM instead (in the 1.3.1 Z_infl_a_lenextA). *)
  end end.
