
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Mem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_c_tab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_DIST1 InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_infl_c_tabA () := "C47Corelib7Classes?RelationClasses9ReflexiveC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List:firstn_nilK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4av32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr4u32sK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic9False_indC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image:ro_bytes_bC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image@ro_bytes_b_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem;ro_bytes_atK47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_iimgA9ZA_LENFIXC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8lenfix_aI46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_iimgA:ZA_DISTFIXC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9distfix_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C47Corelib4Init3Nat3addK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Peano2le00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr:u32s_splitK47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes3appI47Corelib4Init5Logic2ex00C47Corelib4Init3Nat3mulC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega6VarMap1t02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnC47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega7EnvRing5PExpr04C46Stdlib5Lists4List9app_nil_rC46Stdlib5Lists4List8firstn_0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le4C46Stdlib5Lists4List<length_skipnC46Stdlib5Lists4List:firstn_appC46Stdlib5Lists4List9skipn_appC46Stdlib5Lists4List:skipn_all2C35stdpp7tactics<f_equal_helpC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@bytes_at_ov_readI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2or00K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leK46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxK47Corelib4Init9Datatypes3nat01C46Stdlib9micromega8ZifyInst7Inj_Z_ZK46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep6icodesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P<Z_infl_c_tab9cp_ofs_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateOkb9ctab_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_irep7cp_addrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7code_atC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7codeptr01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep5il_AsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8is_codesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview8av32_nthc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA>u32s_read_subGc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA;rod_lenfixAc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA<rod_distfixAI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_irep4ilay00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7codeptr00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_iimgA4haIIK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7codeptr02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7codeptr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9code_bitsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA8code_rdAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P<Z_infl_c_tab=le4_code_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7code_opC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P<Z_infl_c_tab;le4_code_opC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8code_valC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P<Z_infl_c_tab<le4_code_valC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;af_acc_litsI47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3accI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallK47Corelib4Init9Datatypes4prod01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit:zsh_of_accC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8ACC_LITSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit6shz_rdc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA:zsh_lenfixC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit7shz_rdSc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA;zsh_distfixC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z9land_onesc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA;land255_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA=land65535_modC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z:InffastMem=code_op_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z:InffastMem?code_bits_rangec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA7code_loc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA=code_lo_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z:InffastMem>code_val_rangec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA6code_wC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA<code_bits_eqc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA:code_op_eqK46Stdlib9micromega5Tauto8GFormula07C45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions5bv_eqC56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitions@Z_to_bv_unsignedC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA:code_lo_eqI47Corelib7Numbers7BinNums1N00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA;le4_code_loC56Stdlib6ZArith6BinInt1Z3lorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P<Z_infl_pure29lor_hi_loC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith6BinInt1Z9mod_smallC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z9land_commC56Stdlib6ZArith6BinInt1Z:land_assocc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA:code_w_sh8c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA8land_lo8c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA?code_w_sh8_landC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib5Lists7ListDef3seqC46Stdlib5Lists4List7forallbC47Corelib4Init5Logic3iffC47Corelib7Classes9MorphismsDiff_impl_subrelationC46Stdlib5Lists4List>forallb_forallC47Corelib4Init5Peano2ltC46Stdlib5Lists4List6in_seqC56Stdlib6ZArith4Znat5Z2Nat2idC56Stdlib6ZArith6BinInt1Z6eqb_eqC56Stdlib6ZArith4Znat5Nat2Z6inj_ltc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabAAbyte_lt64_land192c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA<land31_smallc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA<code_w_rangeC56Stdlib6ZArith6BinInt1Z8land_0_rc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabAAbyte_lt32_land224C56Stdlib6ZArith6BinInt1Z;shiftr_landC56Stdlib6ZArith6BinInt1Z;land_nonnegc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA9code_w_orC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_ikit;land_ones64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7ir_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7ir_holdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:irset_holdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState:irset_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState5ir_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState6ir_retC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState6ir_putC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7ir_leftC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7ir_haveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7ir_nextK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState5iregs01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P<Z_infl_c_tab9shiftr_leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface9wrap32_idC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefInflateOkb5ddropI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState5iregs00C56Stdlib6ZArith6BinInt1Z7div_mulC56Stdlib6ZArith6BinInt1Z9mul_assocc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=Z_infl_c_tabA9code_w_opC56Stdlib6ZArith6BinInt1Z3oppC45stdpp9bitvector;definitions8bv_swrapK46Stdlib9micromega7EnvRing5PExpr06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_dkit=bv_swrap32_idC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC46Stdlib6ZArith4Zdiv:Z_mod_multC56Stdlib6ZArith6BinInt1Z6mod_eqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P6Z_ikit>bv_swrap32_eqmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7swrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:wrap32_modC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview:le4_wz_mod".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import Z_infl_c_tab.

Lemma rod_lenfixA : forall m, mem_inv bsegs m -> bytes_at bsegs m ZA_LENFIX (u32s (av32 lenfix_a 512)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZA_LENFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
Lemma rod_distfixA : forall m, mem_inv bsegs m -> bytes_at bsegs m ZA_DISTFIX (u32s (av32 distfix_a 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZA_DISTFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Section Segs.
Variable segs : list Segment.
Lemma u32s_read_subG : forall m A ws (i : Z) w (o n : nat) a,
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> (o + n <= 4)%nat -> a = wa (A + 4 * i + Z.of_nat o) ->
  ov_read_bytes segs m a n = Some (firstn n (skipn o (le4 w))).
Proof.
  intros m A ws i w o n a Hb Hn Hi Hon ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (A + 4 * i + Z.of_nat o) with (A + Z.of_nat (4 * Z.to_nat i + o)) by lia.
  rewrite (bytes_at_ov_read segs m A (u32s ws) (4 * Z.to_nat i + o) n Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  f_equal. rewrite Eu, skipn_app, Hlu. rewrite skipn_all2 by (rewrite Hlu; lia). cbn [app].
  replace (4 * Z.to_nat i + o - 4 * Z.to_nat i)%nat with o by lia.
  rewrite skipn_app, firstn_app. rewrite length_skipn, length_le4.
  replace (n - (4 - o))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
End Segs.

Lemma code_rdA : forall m L s p i (o n : nat) a,
  mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p -> (o + n <= 4)%nat ->
  a = wa (cp_addr haII L p + 4 * i + Z.of_nat o) ->
  ov_read_bytes bsegs m a n = Some (firstn n (skipn o (le4 (wz (code_at s p i))))).
Proof.
  intros m L s p i o n a MI GC HP Hi Hon ->. destruct p as [ofs| |]; cbn [cp_addr code_at ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *.
  - destruct GC as [GB _].
    apply (u32s_read_subG bsegs m (il_As L + 1384) (av32 (is_codes s) 1444) (ofs + i) _ o n); [exact GB| apply av32_nth; lia| lia| exact Hon| f_equal; lia].
  - apply (u32s_read_subG bsegs m ZA_LENFIX (av32 lenfix_a 512) i _ o n); [exact (rod_lenfixA m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
  - apply (u32s_read_subG bsegs m ZA_DISTFIX (av32 distfix_a 32) i _ o n); [exact (rod_distfixA m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
Qed.

Lemma code_rd_bitsA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 1) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (code_bits (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_bits. apply (code_rdA m L s p i 1 1); try assumption; [lia| reflexivity]. Qed.
Lemma code_rd_opA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (code_op (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_op. apply (code_rdA m L s p i 0 1); try assumption; [lia| f_equal; cbn; lia]. Qed.
Lemma code_rd_valA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 2) -> ov_read_bytes bsegs m a 2 = Some (le2 (wz (code_val (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_val. apply (code_rdA m L s p i 2 2); try assumption; [lia| reflexivity]. Qed.

Section G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma zsh_lenfix : forall Σ (m : mem), ART RT Σ m -> zsh bsegs m ZA_LENFIX 256.
Proof.
  intros Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L.
  pose proof (proj1 (Forall_forall _ _) L (ZA_LENFIX, 2048) ltac:(unfold ACC_LITS, ZA_LENFIX; cbn; repeat (first [left; reflexivity| right]))) as A1.
  cbn [fst snd] in A1. apply (zsh_of_acc m ZA_LENFIX 256); [reflexivity| unfold ZA_LENFIX; lia| unfold ZA_LENFIX; cbn; lia| exact A1].
Qed.
Lemma zsh_distfix : forall Σ (m : mem), ART RT Σ m -> zsh bsegs m ZA_DISTFIX 16.
Proof.
  intros Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L.
  pose proof (proj1 (Forall_forall _ _) L (ZA_DISTFIX, 128) ltac:(unfold ACC_LITS, ZA_DISTFIX; cbn; repeat (first [left; reflexivity| right]))) as A1.
  cbn [fst snd] in A1. apply (zsh_of_acc m ZA_DISTFIX 16); [reflexivity| unfold ZA_DISTFIX; lia| unfold ZA_DISTFIX; cbn; lia| exact A1].
Qed.

Lemma code_granule0 : forall Σ (m : mem) L p i (o : Z) E,
  ART RT Σ m -> In (il_As L, ZI_SIZE) (rt_live RT Σ) -> il_As L mod 8 = 0 -> cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 <= o <= 3 ->
  E = cp_addr haII L p + 4 * i + o -> ov_read_bytes bsegs m (wz (Z.shiftr E 3 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros Σ m L p i o E HA INs HAs HP Hi Ho ->. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *.
  - apply (shz_rd RT AF Σ m (il_As L) ZI_SIZE (il_As L + 1384 + 4 * ofs + 4 * i + o)); [exact HA| exact INs| exact HAs| reflexivity| lia| reflexivity].
  - apply (shz_rdS bsegs m ZA_LENFIX 256 (ZA_LENFIX + 4 * i + o) _ (zsh_lenfix Σ m HA)); [reflexivity| unfold ZA_LENFIX; lia| unfold ZA_LENFIX; cbn; lia| reflexivity].
  - apply (shz_rdS bsegs m ZA_DISTFIX 16 (ZA_DISTFIX + 4 * i + o) _ (zsh_distfix Σ m HA)); [reflexivity| unfold ZA_DISTFIX; lia| unfold ZA_DISTFIX; cbn; lia| reflexivity].
Qed.

Lemma cp_addr_bnd : forall L p i, cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 < il_As L ->
  0 < cp_addr haII L p /\ cp_addr haII L p + 4 * i + 4 <= Z.max (il_As L + 7160) 0x24b60.   
Proof.
  intros L p i HP Hi HA. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *; unfold ZA_LENFIX, ZA_DISTFIX in *; lia.
Qed.

Lemma cp_addr_rngA : forall L p i, cp_ofs_ok p -> 0 <= i < ctab_size p ->
  (cp_addr haII L p + 4 * i = il_As L + 1384 + 4 * (match p with CDyn ofs => ofs | _ => 0 end + i) /\ match p with CDyn _ => True | _ => False end)
  \/ (0x240e0 <= cp_addr haII L p + 4 * i /\ cp_addr haII L p + 4 * i + 4 <= 0x24b60).
Proof.
  
  intros L p i HP Hi.
  destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *; unfold ZA_LENFIX, ZA_DISTFIX in *;
    first [left; split; [lia| exact I] | right; lia].
Qed.
End G.

Ltac ma_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

Definition code_lo (v : Z) : Z := code_op v + 256 * code_bits v.
Definition code_w (v : Z) : Z := code_lo v + 65536 * code_val v.

Lemma land255_mod : forall a, Z.land a 255 = a mod 256.
Proof. intros a. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land65535_mod : forall a, Z.land a 65535 = a mod 65536.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_infl_c_tabA ()) [] "h07__arithh14__ffh28__varmaph35__with41ah51zp;1p;2p;3p;4p;7p;6g0026j11Tg005Yj12Tg00Cnj27Tg02CMj23Tg00?Oj34Tg00>Ij25Tg02OVj1>Tg02P4j2<Tg008ij1;Tg009Ij18Tg009ij19Tg00:Gj1:Tg00:ej1GTg00;Pj26Tg00<Xj4FTg00=Cj7ETg00=gj2DTg00>cj2BTg00?ij3?Tg00@Hj4@Tg00A:j2ATg02PRj3=Tg0019j6CTf0R0#1#1p=0g00N_R1P1g00I0#1R2#2%12#0R2#2R3'7,30f1R4%02#0#0#0#0#0#2R2'39410X511302,51%>3,<0g00N3R2#;%82%91%:1%G1R2g00O=g00O\R5P5g00P<R5P1g00P\R6,61g00Q:1613CFg00QaFE1D25P0f2R5g00RAR2g00RaR7'51B05=427dA?164C@b1b2b31A63P0b09=03ECW4o"). Qed.
Lemma code_op_eq : forall v, code_op v = v mod 256.
Proof. intros v. unfold code_op. apply land255_mod. Qed.
Lemma code_bits_eq : forall v, code_bits v = (v / 256) mod 256.
Proof. intros v. unfold code_bits. rewrite land255_mod, Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma code_val_eq : forall v, code_val v = (v / 65536) mod 65536.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_infl_c_tabA ()) [] "h01zh17__arithh24__ffh38__varmaph45__with51vp;1p;2p;3p;4p;7p;6g0026j12Tg005Yj14Tg02MCj2>Tg02CMj25Tg02R\j27Tg00?Oj33Tg00Cnj2BTg00>Ij29Tg008ij1?Tg009Ij1=Tg009ij1<Tg00:Gj1;Tg00:ej1LTg00;Pj2:Tg00<Xj4KTg00=Cj7JTg00=gj2ITg00>cj2FTg00?ij3ETg00@Hj4DTg00A:j2CTg02S9j3ATg0019j68Tg00<3j16Tg02P4j2@Tg02Sbj1GTg01nPj1HTf0R0#2#2p=0%60#6p=1g00N_R1P1g00I0R2#2R3#2#0R4#4R5,>0R6%04#0#0#0#0#0#4R4'5f1R7/74/54R89310X01P1%43/B5,701504=318X011704/54R4,91P6g00N3R8#?%=8%<1%;1%L1R8g00O=g00O\R3P3g00P<R3P1g00P\R9,:1g00Q:1:15CKg00QaFJ1I83P0f2R3g00RAR8g00RaR:'91F03=38:dAE197CDb2b3b41C95P0b19A05E8%62#1#1#1#1#1#1#1#4,@6%G6E8%H0=314eW5o"). Qed.
Lemma code_lo_range : forall v, 0 <= code_lo v < 65536.
Proof. intros v. unfold code_lo. pose proof (code_op_range v). pose proof (code_bits_range v). lia. Qed.
Lemma code_w_range : forall v, 0 <= code_w v < 4294967296.
Proof. intros v. unfold code_w. pose proof (code_lo_range v). pose proof (code_val_range v). lia. Qed.

Lemma code_lo_eq : forall v, code_lo v = v mod 65536.
Proof.
  intros v. unfold code_lo. rewrite code_op_eq, code_bits_eq.
  Z.div_mod_to_equations. lia.
Qed.

Lemma le4_code_lo : forall v, firstn 2 (skipn 0 (le4 (wz v))) = le2 (wz (code_lo v)).
Proof.
  intros v. rewrite code_lo_eq. unfold le4, le2. cbn [Z_to_le_bytes firstn skipn]. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  rewrite ?Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  f_equal; [|f_equal]; apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
    Z.div_mod_to_equations; lia.
Qed.

Lemma code_rd_loA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i) -> ov_read_bytes bsegs m a 2 = Some (le2 (wz (code_lo (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_lo. apply (code_rdA m L s p i 0 2); try assumption; try lia. f_equal; cbn; lia. Qed.

Lemma code_w_or : forall v, Z.lor (code_val v ≪ 16) (code_lo v) = code_w v.
Proof.
  intros v. pose proof (code_lo_range v) as R. pose proof (code_val_range v) as RV. unfold code_w.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite lor_hi_lo by (try lia; change (2^16) with 65536; lia). change (2^16) with 65536. lia.
Qed.
Lemma code_w_sh8 : forall v, code_w v ≫ 8 = code_bits v + 256 * code_val v.
Proof.
  intros v. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_op : forall v, Z.land (code_w v) 255 = code_op v.
Proof.
  intros v. rewrite land255_mod. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_val : forall v, code_w v ≫ 16 = code_val v.
Proof.
  intros v. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.

Lemma land_lo8 : forall x msk, 0 <= msk < 256 -> Z.land x msk = Z.land (x mod 256) msk.
Proof.
  intros x msk Hm. rewrite <- land255_mod. rewrite <- Z.land_assoc. f_equal.
  rewrite Z.land_comm. rewrite land255_mod. symmetry. apply Z.mod_small. lia.
Qed.
Lemma code_w_sh8_land : forall v msk, 0 <= msk < 256 -> Z.land (code_w v ≫ 8) msk = Z.land (code_bits v) msk.
Proof.
  intros v msk Hm. rewrite (land_lo8 _ msk Hm). rewrite code_w_sh8. f_equal.
  pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_bits : forall v, Z.land (code_w v ≫ 8) 255 = code_bits v.
Proof. intros v. rewrite code_w_sh8_land by lia. rewrite land255_mod. apply Z.mod_small. apply code_bits_range. Qed.

Lemma byte_lt64_land192 : forall b, 0 <= b < 64 -> Z.land b 192 = 0.
Proof.
  intros b Hb.
  assert (H : forallb (fun i : nat => Z.land (Z.of_nat i) 192 =? 0) (seq 0 64) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia. apply Z.eqb_eq in H. exact H.
Qed.
Lemma byte_lt32_land224 : forall b, 0 <= b < 32 -> Z.land b 224 = 0.
Proof.
  intros b Hb.
  assert (H : forallb (fun i : nat => Z.land (Z.of_nat i) 224 =? 0) (seq 0 32) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia. apply Z.eqb_eq in H. exact H.
Qed.
Lemma land31_small : forall b, 0 <= b < 32 -> Z.land b 31 = b.
Proof. intros b Hb. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma code_w_g192 : forall v, code_bits v < 64 -> Z.land (code_w v ≫ 8) 192 = 0.
Proof. intros v H. rewrite code_w_sh8_land by lia. apply byte_lt64_land192. pose proof (code_bits_range v). lia. Qed.
Lemma code_w_g31 : forall v, code_bits v < 32 -> Z.land (code_w v ≫ 8) 31 = code_bits v.
Proof. intros v H. rewrite code_w_sh8_land by lia. apply land31_small. pose proof (code_bits_range v). lia. Qed.
Lemma code_w_g63 : forall v, code_bits v < 64 -> Z.land (code_w v ≫ 8) 63 = code_bits v.
Proof. intros v H. rewrite code_w_sh8_land by lia. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. apply Z.mod_small. pose proof (code_bits_range v). lia. Qed.

Lemma code_w_ge000 : forall v, code_bits v < 32 -> Z.land (code_w v) 57344 = 0.
Proof.
  intros v H. pose proof (code_w_range v) as R.
  assert (LO : Z.land (Z.land (code_w v) 57344) 255 = 0).
  { rewrite <- Z.land_assoc. change (Z.land 57344 255) with 0. apply Z.land_0_r. }
  assert (HI : (Z.land (code_w v) 57344) ≫ 8 = 0).
  { rewrite Z.shiftr_land. change (57344 ≫ 8) with 224. rewrite code_w_sh8_land by lia. apply byte_lt32_land224. pose proof (code_bits_range v). lia. }
  assert (NN : 0 <= Z.land (code_w v) 57344) by (apply Z.land_nonneg; lia).
  rewrite land255_mod in LO. rewrite Z.shiftr_div_pow2 in HI by lia. change (2^8) with 256 in HI.
  Z.div_mod_to_equations. lia.
Qed.

Lemma code_w_or_step : forall v,
  Z.lor (Z.land (Z.land (code_val v) 18446744073709551615 ≪ 16) 18446744073709551615) (Z.land (code_lo v) 18446744073709551615) = code_w v.
Proof.
  intros v. pose proof (code_val_range v) as RV. pose proof (code_lo_range v) as RL.
  rewrite (land_ones64 (code_val v)) by lia. rewrite (land_ones64 (code_lo v)) by lia.
  rewrite (land_ones64 (code_val v ≪ 16)) by (rewrite Z.shiftl_mul_pow2 by lia; change (2^16) with 65536; lia).
  apply code_w_or.
Qed.

Lemma ddrop_facts' : forall r n, 0 <= n <= ir_bits r -> ir_bits r <= 63 -> 0 <= ir_hold r < 2^64 ->
  ir_in (ddrop r n) = ir_in r /\ ir_out (ddrop r n) = ir_out r /\ ir_ret (ddrop r n) = ir_ret r /\ ir_put (ddrop r n) = ir_put r
  /\ ir_left (ddrop r n) = ir_left r /\ ir_bits (ddrop r n) = ir_bits r - n /\ 0 <= ir_hold (ddrop r n) < 2^64
  /\ ir_have (ddrop r n) = ir_have r /\ ir_next (ddrop r n) = ir_next r.
Proof.
  intros r n Hn Hb Hh. unfold ddrop. destruct r; cbn in *. rewrite wrap32_id by lia.
  pose proof (shiftr_le ir_hold n ltac:(lia) ltac:(lia)). repeat split; try reflexivity; lia.
Qed.

Lemma shl32_shr29 : forall h, 0 <= h < 4294967296 -> Z.land (h ≪ 32) 18446744073709551615 ≫ 29 = 8 * h.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. rewrite land_ones64 by (change (2^32) with 4294967296; lia).
  change (2^32) with (8 * 2^29). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma shl32_shr32 : forall h, 0 <= h < 4294967296 -> (h ≪ 32) ≫ 32 = h.
Proof. intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. apply Z.div_mul. lia. Qed.

Lemma code_w_land15 : forall v, Z.land (code_w v) 15 = Z.land (code_op v) 15.
Proof. intros v. rewrite (land_lo8 (code_w v) 15) by lia. rewrite <- land255_mod, code_w_op. reflexivity. Qed.
Lemma land15_small : forall b, 0 <= b < 16 -> Z.land b 15 = b.
Proof. intros b Hb. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma addw_land64 : forall a b, - 2^31 <= a + b < 2^31 -> bv_swrap 32 (Z.land a 18446744073709551615 + b) = a + b.
Proof.
  intros a b H. rewrite (bv_swrap32_eqm _ (a + b)); [apply bv_swrap32_id; lia|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (Z.mod_eq a (2^64)) by lia.
  replace (a - 2 ^ 64 * (a / 2 ^ 64) + b - (a + b)) with ((- (2^32 * (a / 2^64))) * 2^32) by lia.
  apply Z_mod_mult.
Qed.
Lemma subw_land64 : forall a b, - 2^31 <= a - b < 2^31 -> bv_swrap 32 (a - Z.land b 18446744073709551615) = a - b.
Proof.
  intros a b H. rewrite (bv_swrap32_eqm _ (a - b)); [apply bv_swrap32_id; lia|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (Z.mod_eq b (2^64)) by lia.
  replace (a - (b - 2 ^ 64 * (b / 2 ^ 64)) - (a - b)) with ((2^32 * (b / 2^64)) * 2^32) by lia.
  apply Z_mod_mult.
Qed.

Lemma le4_swrap32_r : forall x, le4 (wz x) = le4 (wz (swrap32 x)).
Proof.
  intros x. apply le4_wz_mod. rewrite Z_to_bv_unsigned. unfold swrap32, two31. rewrite wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.
