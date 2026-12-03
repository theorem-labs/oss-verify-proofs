(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist Z_infl_a_lenlens1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN RefInflateA_TABLE RefInflateSafeOK3 RefInflateA_LENLENS1 RefInflateA_LENLENS2 RefInflateA_CODELENS1 RefInflateA_CODELENS11 RefInflateSafeA5.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Z_bkit ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_ifaceA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_t_kitA Z_infl_a_tableA Z_infl_a_lenlens1A Z_infl_a_lenlensA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_infl_a_codelens1A () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes3nat02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_nextc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BCZ_infl_a_codelens1A7islotsCK47Corelib4Init5Logic2eq01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep4ilay00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5iregs00K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00K47Corelib4Init9Datatypes3nat01I47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6islotsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atI47Corelib4Init5Logic3and00C47Corelib4Init9Datatypes6lengthK47Corelib4Init5Logic3and01C47Corelib4Init5Logic7and_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem:length_le8C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep4il_SK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_AsK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5ir_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_outC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_NOC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_putC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_leftC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_NIK47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit?rw_cells_recastC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z6shiftrK47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes3nat00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BCZ_infl_a_codelens1A5IMEMcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_rc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BCZ_infl_a_codelens1A7iframeCC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6isavedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ifakeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_loC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ix_spbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ix_LC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_cC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3iinC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_rest0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ioutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2CPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_m0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_retC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_flushC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_FrI47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep4IREPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_iimgA4haIII99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ictx00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5icall00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA<iframe_cellsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BCZ_infl_a_codelens1A>islotsC_recastC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4IMEMC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6iframec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BCZ_infl_a_codelens1A;iframe_of_CC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5IMEMLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA7iframeLC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic8eq_transc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BCZ_infl_a_codelens1A<iframeL_of_CC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA5IMEMKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_kitA7iframeKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState:irset_nextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_gpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_tpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_spC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5iscrh01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BCZ_infl_a_codelens1A6ILOOPcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h5C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h6C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h7C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h10C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h11C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h12C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h13C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h14C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h15C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h17C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h19C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h21C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h22C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h23C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h24C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h26C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h28C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h29C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h30C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h31C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2hFC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3hfcI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1BCZ_infl_a_codelens1A:IMEMc_regsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5iscrh00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_tabA=code_lo_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_tabA7code_loC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z:InffastMem>code_val_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState8code_valC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z7add_0_rK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z9div_smallK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z9div_add_lC56Stdlib6ZArith6BinInt1Z8mul_commC56Stdlib6ZArith6BinInt1Z8add_commC56Stdlib6ZArith6BinInt1Z7div_divC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Z_infl_c_tabA6code_wC56Stdlib6ZArith6BinInt1Z2leK46Stdlib9micromega5Tauto8GFormula04K47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState9code_bitsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z:InffastMem=code_op_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7code_opC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z:InffastMem?code_bits_rangeC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z7div_mulK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z7mod_addC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z9land_onesK46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega:ZMicromega;ZArithProof01".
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
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Opaque inflate_table.

Local Ltac shpc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac pc | |- _ => idtac "no-evt" end.
Local Ltac shregs := lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => idtac pc R | |- _ => idtac "no-evt" end.

(* the CODELENS frame at 1.4 B (0x9fab0..0x9fabc `sd t0,320; sd a2,8; sd a4,16;
   sd t1,232`): shadow(&nlen) at 8, shadow(&ndist) at 16, ndist at 232, bits at 320 (1.3.1: 16, 24, 240, 328); the
   1.4 islots of Z_infl_defsA with those cells pinned and 3 junk lists. *)
Definition islotsC (L : ilay) (flush Fr : Z) (r : iregs) (retw v512 : word) (c8 c16 c232 c320 : cell) (nx : Z) (j0 j544 j552 : list byte) : list cell :=
  let st := il_As L in let sm := il_S L in
  [CB 8 j0; c8; c16; C8 (wz (sm + 32)); C8 (wz (st + 32)); C8 (wz (st + 68));
   C8 (wz (st + 680)); C8 (wz (st + 80)); C8 (wz (st + 88)); C8 (wz (st + 7168)); C8 (wz (st + 7160)); C8 (wz (st + 1384));
   C8 (wz (st + 808)); C8 (wz (st + 160)); C8 (wz (st + 24)); C8 (wz (st + 144)); C8 (wz (st + 140)); C8 (wz (st + 76));
   C8 (wz (st + 152)); C8 (wz (st + 148)); C8 (wz (Fr + 32)); C8 (wz (st + 116)); C8 (wz (flush + -5)); C8 (wz (st + 112));
   C8 (wz (st + 136)); C8 (wz (st + 120)); C8 (wz (st + 128)); C8 (wz (st + 7164)); C8 (wz (sm + 48)); c232;
   C8 (wz (sm + 40)); C8 (wz (st + 72)); C8 (wz (st + 96)); C8 retw; C8 (wz (st + 48)); C8 (wz (Z.shiftr (sm + 32) 3 + SHB));
   C8 (wz (Z.shiftr (sm + 8) 3 + SHB)); C8 (wz (Z.shiftr (st + 96) 3 + SHB)); C8 (wz (Z.shiftr sm 3 + SHB)); C8 (wz (sm + 24)); c320; C8 (wz (sm + 96));
   C8 (wz (st + 12)); C8 (wz (ir_in r)); C8 (wz (st + 40)); C8 (wz st); C8 (wz flush); C8 (wz (Z.shiftr (st + 104) 3 + SHB));
   C8 (wz (st + 104)); C8 (wz (sm + 8)); C8 (wz (st + 16)); C8 (wz Fr); C8 (wz (Z.shiftr (sm + 24) 3 + SHB)); C8 (wz (ir_out r));
   C8 (wz (st + 156)); C8 (wz 18446744073709535436); C8 (wz (st + 28)); C8 (wz (-1 - (st + 168))); C8 (wz (il_NO L + ir_put r)); C8 (wz (st + 168));
   C8 (wz (st + 8)); C8 (wz 16209); C8 (wz (ir_left r)); C8 (wz (Z.shiftr (st + 8) 3 + SHB)); C8 v512; C8 (wz (st + 108));
   C8 (wz (st + 56)); C8 (wz (il_NI L + nx)); CB 8 j544; CB 8 j552; C8 (wz Fr)].

(* islots_C not carried (large-only 1.3.1 replay of the 8-junk frame; no text cites it (replay tables included)) *)
Lemma islotsC_recast : forall L fl Fr r retw v512 a b n d j0 j544 j552 (m : mem) A,
  rw_cells bsegs m A (islotsC L fl Fr r retw v512 (C8 a) (C8 b) (C8 n) (C8 d) (ir_next r) j0 j544 j552) ->
  rw_cells bsegs m A (islots L fl Fr r retw v512 j0 (le8 a) (le8 b) (le8 n) (le8 d) j544 j552).
Proof.
  intros L fl Fr r retw v512 a b n d j0 j544 j552 m A H. apply (rw_cells_recast m A _ _ H).
  - destruct H as [[W _] _]. revert W. unfold islots, islotsC. cbv zeta. cbn [cells_wf cell_wf]. rewrite !length_le8. tauto.
  - unfold islots, islotsC. cbv zeta. reflexivity.
Qed.

Definition iframeC (nl b nx : Z) (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j544 j552,
    (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r /\ ir_left r0 = ir_left r)
    /\ rw_cells bsegs m (ix_spb X)
         (islotsC (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3))
            (C8 (wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB))) (C8 (wz (Z.shiftr (il_As (ix_L X) + 148) 3 + SHB))) (C8 (wz nl)) (C8 (wz b))
            nx j0 j544 j552).
Definition IMEMc (nl b nx : Z) := IMEMg (iframeC nl b nx).
Definition IMEMc_intro (nl b nx : Z) := IMEMg_intro (iframeC nl b nx).

(* IMEMc_regs not carried (large-only 1.3.1 replay of the 8-junk frame; no text cites it (replay tables included)) *)
Lemma iframe_of_C : forall X r r0 nx a b n d j0 j544 j552 (m : mem),
  ir_in r0 = ir_in r -> ir_out r0 = ir_out r -> ir_put r0 = ir_put r -> ir_ret r0 = ir_ret r -> ir_left r0 = ir_left r -> nx = ir_next r ->
  rw_cells bsegs m (ix_spb X) (islotsC (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3))
                                (C8 a) (C8 b) (C8 n) (C8 d) nx j0 j544 j552) -> iframe X r m.
Proof.
  intros X r r0 nx a b n d j0 j544 j552 m E1 E2 E3 E4 E5 E6 H. exists j0, (le8 a), (le8 b), (le8 n), (le8 d), j544, j552. unfold iframe_cells.
  apply islotsC_recast. unfold islotsC in *. cbv zeta in H. cbv zeta. rewrite <- E1, <- E2, <- E3, <- E4, <- E5, <- E6. exact H.
Qed.
Lemma iframeL_of_C : forall X r r0 nx retw v512 a b n d j0 j544 j552 (m : mem),
  ir_in r0 = ir_in r -> ir_out r0 = ir_out r -> ir_put r0 = ir_put r -> ir_left r0 = ir_left r -> nx = ir_next r ->
  rw_cells bsegs m (ix_spb X) (islotsC (ix_L X) (ix_flush X) (ix_Fr X) r0 retw v512 (C8 a) (C8 b) (C8 n) (C8 d) nx j0 j544 j552) ->
  iframeL X r m.
Proof.
  intros X r r0 nx retw v512 a b n d j0 j544 j552 m E1 E2 E3 E5 E6 H. exists retw, v512, j0, (le8 a), (le8 b), (le8 n), (le8 d), j544, j552.
  apply islotsC_recast. unfold islotsC in *. cbv zeta in H. cbv zeta. rewrite <- E1, <- E2, <- E3, <- E5, <- E6. exact H.
Qed.

(* IMEM_of_IMEMc not carried (large-only 1.3.1 replay of the 8-junk frame; no text cites it (replay tables included)) *)
(* IMEML_of_IMEMc not carried (large-only 1.3.1 replay of the 8-junk frame; no text cites it (replay tables included)) *)
Lemma IMEMK_of_IMEMc : forall nl b nx X s c r m, IMEMc nl b nx X (mkW s c r) m -> IMEMK X (mkW s c r) m.
Proof.
  intros nl b nx X s c r m (HF & HR). split; [| exact HR]. destruct HF as (r0 & j0 & j544 & j552 & (F1 & F2 & F3 & F4 & F5) & HF). cbn [w_r] in *. exists (irset_next r0 nx), j0, (le8 (wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB))), (le8 (wz (Z.shiftr (il_As (ix_L X) + 148) 3 + SHB))), (le8 (wz nl)), (le8 (wz b)), j544, j552.
  split; [ired; repeat split; assumption|]. unfold iframe_cells. apply islotsC_recast. unfold islotsC in *. cbv zeta in HF. cbv zeta. ired. exact HF.
Qed.

Section KC.
Variable RT : rt_sig.

Definition ILOOPc (nl b nx : Z) (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (h25 q) (h26 q) (wz (ix_Fr X)) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom bsegs)
    /\ IMEMc nl b nx X w m /\ ART RT Σ m.

Lemma ILOOPc_intro : forall nl b nx X w Σ pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x21 = wz SHB -> x27 = wz (ix_Fr X) ->
  IMEMc nl b nx X w m -> ART RT Σ m ->
  ILOOPc nl b nx X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILOOPc. eexists. split; [reflexivity| split; assumption]. Qed.

(* ILOOPc_regs not carried (large-only 1.3.1 replay of the 8-junk frame; no text cites it (replay tables included)) *)
End KC.

Ltac iarm_openc HL :=
  let m := fresh "m" in let j0 := fresh "j0" in let j544 := fresh "j544" in let j552 := fresh "j552" in
  let FRM := fresh "FRM" in let SAV := fresh "SAV" in let FAK := fresh "FAK" in let STK := fresh "STK" in let ZS := fresh "ZS" in let ST := fresh "ST" in
  let ZSH := fresh "ZSH" in let IN := fresh "IN" in let OUT := fresh "OUT" in let MI := fresh "MI" in let CPA := fresh "CPA" in let WM0 := fresh "WM0" in let HA := fresh "HA" in
  let r0 := fresh "r0" in let F1 := fresh "Fin" in let F2 := fresh "Fout" in let F3 := fresh "Fput" in let F4 := fresh "Fret" in let F5 := fresh "Fleft" in
  destruct HL as (m & -> & ((r0 & j0 & j544 & j552 & (F1 & F2 & F3 & F4 & F5) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0) & HA);
  unfold islotsC in FRM; cbv zeta in FRM; rewrite F1, F2, F3, F4, F5 in FRM; clear F1 F2 F3 F4 F5 r0; unfold iout in OUT; cbn [w_s w_c w_r] in *.

Ltac ma_close_imemc RT AF m c :=
  lazymatch goal with |- IMEMc ?nl ?b ?nx ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA (IMEMc_intro nl b nx)
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) ?cs |- iframeC _ _ _ _ ?r' _ =>
            first [ solve [ exists r'; do 3 eexists; split; [repeat split; reflexivity | unfold islotsC; cbv zeta; ired; close_cells FRM] ]
                  | lazymatch cs with context [C8 (wz (ir_in ?rr))] =>
                      exists rr; do 3 eexists; split; [ired; rewrite ?pullr_in, ?pullr_out, ?pullr_put, ?pullr_left, ?pullr_ret; repeat split; first [reflexivity| assumption| congruence| lia] | unfold islotsC; cbv zeta; ired; close_cells FRM] end ] end)
  end end.

Ltac ma_close_imem_C RT AF m c :=
  lazymatch goal with |- IMEM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) ?cs |- _ =>
            lazymatch goal with |- iframe _ ?r' _ =>
            first [ solve [ eapply (iframe_of_C X r' r'); [reflexivity .. | unfold islotsC; cbv zeta; ired; close_cells FRM] ]
                  | lazymatch cs with context [C8 (wz (ir_in ?rr))] =>
                      eapply (iframe_of_C X _ rr); [ired; rewrite ?pullr_in, ?pullr_out, ?pullr_put, ?pullr_left, ?pullr_ret, ?pullr_next; first [reflexivity| assumption| congruence| lia] .. | unfold islotsC; cbv zeta; ired; close_cells FRM] end ] end end)
  end end.

Ltac ma_close_imeml_C RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) ?cs |- _ =>
            lazymatch goal with |- iframeL _ ?r' _ =>
            first [ solve [ eapply (iframeL_of_C X r' r'); [reflexivity .. | unfold islotsC; cbv zeta; ired; close_cells FRM] ]
                  | lazymatch cs with context [C8 (wz (ir_in ?rr))] =>
                      eapply (iframeL_of_C X _ rr); [ired; rewrite ?pullr_in, ?pullr_out, ?pullr_put, ?pullr_left, ?pullr_ret, ?pullr_next; first [reflexivity| assumption| congruence| lia] .. | unfold islotsC; cbv zeta; ired; close_cells FRM] end ] end end)
  end end.

Definition PC_CL_B : Z := 0x9faf8.
Definition PC_CL_P1 : Z := 0x9fbcc.
Definition PC_CL_J : Z := 0x9fc48.
Definition PC_CL_X : Z := 0xa001c.

Lemma code_w_sh20 : forall v, code_w v ≫ 20 = code_val v ≫ 4.
Proof.
  intros v. unfold code_w. pose proof (code_lo_range v) as RL. pose proof (code_val_range v) as RV.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 20) with (65536 * 16). change (2 ^ 4) with 16.
  rewrite <- Z.div_div by lia. rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite (Z.div_small (code_lo v)) by lia.
  rewrite Z.add_0_r. reflexivity.
Qed.
Lemma code_w_sl48 : forall v, Z.land (code_w v ≪ 48) 18446744073709551615 ≫ 56 = code_bits v.
Proof.
  intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  unfold code_w, code_lo. pose proof (code_op_range v) as RO. pose proof (code_bits_range v) as RB. pose proof (code_val_range v) as RV.
  replace ((code_op v + 256 * code_bits v + 65536 * code_val v) * 2 ^ 48) with ((code_op v + 256 * code_bits v) * 2 ^ 48 + code_val v * 2 ^ 64)
    by (change (2 ^ 64) with (65536 * 2 ^ 48); lia).
  rewrite Z.mod_add by lia. rewrite Z.mod_small by (change (2 ^ 64) with (65536 * 2 ^ 48); lia).
  change (2 ^ 56) with (2 ^ 48 * 2 ^ 8). rewrite <- Z.div_div by lia. rewrite Z.div_mul by lia. change (2 ^ 8) with 256.
  rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.

Section A_CL1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition CLK (X : ictx) (s : inflate_state) (q : iscrh) : Prop :=
  h5 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h7 q = wz (Z.ones (is_lenbits s)) /\ h12 q = wz (is_lenbits s)
  /\ h15 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h17 q = wz (is_nlen s + is_ndist s) /\ h1 q = wz (ix_Fr X).

Definition CLB (X : ictx) (s : inflate_state) (r : iregs) (hv : Z) (q : iscrh) : Prop :=
  CLK X s q /\ h16 q = wz hv /\ h19 q = wz (ir_have r) /\ h23 q = wz (ir_hold r) /\ h28 q = wz (il_NI (ix_L X) + ir_next r).

Definition CLX (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h26 q = wz (ir_have r) /\ h23 q = wz (ir_hold r) /\ h1 q = wz (ix_Fr X).

Definition DECJc (nl : Z) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (p : codeptr) (index need : Z -> Z) (pcj : Z)
    (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, DECODE_k 8 p index need (mkW s c r) = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ dchk 8 c index need (ctab_size p) (code_at s p) r = Some r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31))
                  /\ ILOOPc RT nl (ir_bits r) (ir_next r1) X (mkW s c r) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, DECODE_k 8 p index need (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31)) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition cl_QJ (X : ictx) (s : inflate_state) (r1 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h13 q = wz (code_w e) /\ h20 q = wz (code_w e ≫ 8) /\ h14 q = wz (code_bits e)
  /\ h31 q = wz (ir_bits r1) /\ h29 q = wz (ir_bits r1) /\ h25 q = wz (- ir_bits r1) /\ h23 q = wz (ir_hold r1)
  /\ h30 q = wz (ir_have r1) /\ h26 q = wz (ir_have r1) /\ h11 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h16 q = wz (is_have s) /\ CLK X s q.

Definition PC_CL_N16 : Z := 0x9fe9c.
Definition PC_CL_N17 : Z := 0x9fe68.
Definition PC_CL_N18 : Z := 0x9ff1c.
Definition PC_CL_P16 : Z := 0x9fdac.
Definition PC_CL_P17 : Z := 0x9fd30.
Definition PC_CL_P18 : Z := 0x9fe28.
Definition cl_pcx (val : Z) : Z := if val =? 16 then PC_CL_N16 else if val =? 17 then PC_CL_N17 else PC_CL_N18.

Definition NBJc (nl b nx : Z) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r r1 : iregs) (n pcx : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r2 q', NEEDBITS n (mkW s c r1) = ARun tt (mkW s c r2)
                   /\ ((r2 = r1 /\ n <= ir_bits r1) \/ (r2 = pullr c r1 /\ 0 < ir_have r1 /\ ir_bits r1 < n <= ir_bits r1 + 8))
                   /\ ILOOPc RT nl b nx X (mkW s c r) Σ pcx q' ms' /\ Q r2 q')
    \/ (exists r2, NEEDBITS n (mkW s c r1) = ALeave (mkW s c r2) /\ (r2 = r1 \/ r2 = pullr c r1) /\ ILEAVE RT X (mkW s c r2) Σ ms').

Definition cl_QN (X : ictx) (s : inflate_state) (r1 r2 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h28 q = wz (il_NI (ix_L X) + ir_next r2) /\ h29 q = wz (ir_bits r2) /\ h26 q = wz (ir_have r2) /\ h23 q = wz (ir_hold r2)
  /\ h14 q = wz (code_bits e) /\ h20 q = wz (code_w e ≫ 8) /\ h16 q = wz (is_have s) /\ CLK X s q.

Local Ltac nb_site_tac X c r r1 m PCP HMEM HA AM MU WM Pin BYTE GRAN RH FRM OUT EP p n i e :=
  let K := fresh "K" in let K2 := fresh "K" in let K3 := fresh "K" in
  zs; zstep; br_cases K;
  [
    zs; zs; apply evt_done; left; eexists r1, _; split; [apply nb_enough; lia|]; split; [left; split; [reflexivity| lia]|];
    split; [eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]|];
    unfold cl_QN, CLK; hred; fold p n i e; repeat split; try reflexivity; ireg
  | zs; zstep; br_cases K2;
    [
      let H1 := fresh "H1" in let b := fresh "b" in let RD := fresh "RD" in let BB := fresh "BB" in let SHOK := fresh "SHOK" in let REST := fresh "REST" in
      assert (H1 : ir_have r1 = 1) by lia;
      destruct (GRAN H1) as (b & RD & BB & SHOK); specialize (BYTE H1);
      zs; zs; zs; br_true; zs; zs; br_true; zs; zs; zs; zs; rewrite (sxb_small b) by lia; clear RD;
      with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
        lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
          assert (REST : forall y26 y28 : word,
            evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 y26 x23 x24 x25 x26 x27 y28 x29 x30 x31) F (wz PCP) fc rv mm ro)) end);
      [ intros y26 y28; unfold PCP;
        pose proof BYTE as RD; zs; clear RD; zs; zs; zs; zs; zs; rewrite !pull_shift by lia; zs; zs; zs;
        zstep; br_cases K3;
        [
          zstep; br_false; do 11 zs; if_true;
          rewrite H1 in FRM |- *;
          apply evt_done; right; exists (pullr c r1); split; [apply nb_pull_dry; lia|]; split; [right; reflexivity|];
          unfold hide in RH; rewrite <- EP in OUT; eapply ILEAVE_intro; pullr_rw c r1; ired; try reflexivity; [try rewrite H1; ireg .. | | exact (AM _ MU WM)];
          [ma_close_imeml_C RT AF m c| ..]; pullr_rw c r1; try rewrite H1; ireg
        | zs; apply evt_done; left; eexists (pullr c r1), _; split; [apply nb_pull_ok; lia|]; split; [right; split; [reflexivity| lia]|];
          split; [eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]|];
          unfold hide in RH; unfold cl_QN, CLK; hred; fold p n i e; pullr_rw c r1; rewrite H1; change (1 - 1) with 0;
          repeat split; try reflexivity; ireg ]
      | zs; destruct SHOK as [G0 | (G1 & G2)];
        [ rewrite G0; if_false; apply REST
        | ifT; zs; zs;
          replace (Z.land (il_NI (ix_L X) + ir_next r1) 7) with ((il_NI (ix_L X) + ir_next r1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
          ifT_s; apply REST ] ]
    |
      let H0 := fresh "H0" in assert (H0 : ir_have r1 = 0) by lia;
      do 11 zs; if_true;
      rewrite H0 in FRM |- *; rewrite ?Z.add_0_r in FRM |- *;
      apply evt_done; right; exists r1; split; [apply nb_dry; lia|]; split; [left; reflexivity|];
      rewrite <- EP in OUT; eapply ILEAVE_intro; ired; try reflexivity; [try rewrite H0; ireg .. | | exact (AM _ MU WM)];
      [ma_close_imeml_C RT AF m c| ..]; try rewrite H0; ireg ] ].

End A_CL1.
