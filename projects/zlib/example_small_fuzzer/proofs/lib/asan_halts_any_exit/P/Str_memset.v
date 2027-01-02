(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Str_memset.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 11 of its 1256 lines of code are new or changed and 11 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)





From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Str_memset () := "I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C45stdpp9bitvector;definitions;bv_unsignedC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs3NOBC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs7A_boundC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_addiC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3subC45stdpp9bitvector;definitions9bv_signedK47Corelib7Numbers7BinNums8positive01K45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1I47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image5psegsC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr;memchr_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics5Riscv5Instr5instr00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C4ELinuxProcessSemantics5Riscv3Sem2w0C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtK47Corelib4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge6zr_litC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z6eqb_eqC45stdpp9bitvector;definitions6bv_andC45stdpp9bitvector;definitions6bv_notC4ELinuxProcessSemantics5Riscv3Sem2w1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec9b_addsextK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6StrFun:memchr_resC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC47Corelib7Program6Basics4flipC47Corelib7Program6Basics4implI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses>flip_ReflexiveC47Corelib7Classes?RelationClasses>impl_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI4ELinuxProcessSemantics5Riscv7Prelude4tree00C47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes?RelationClasses<eq_SymmetricC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs8res_noneK46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec8evt_doneK47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3ivlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_atK47Corelib4Init5Logic3and01C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs;memchr_tailC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C47Corelib4Init5Logic3iffC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C47Corelib4Init5Logic9False_indK46Stdlib9micromega5Tauto8GFormula09K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs8readableC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr9u8ro_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics5Riscv7Prelude4zextC45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3zxbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3MemAzext_extract_byteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5msize01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_install_loadI4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_reflC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge5zr_bvK47Corelib4Init9Datatypes:comparison03C56Stdlib6NArith6BinNat1N2leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge:zr_mod_anyC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6ProofsAmemchr_tail_entryK4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7v_auipcC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image>ro_cells_imageC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image:ro_bytes_bC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZK46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8ro_cellsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib2FP9bv_lit_eqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step@ro_cells_read_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells5csizeK4ELinuxProcessSemantics5Riscv5Instr5msize04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec5v_mulC4ELinuxProcessSemantics5Riscv3Sem7mul_divK4ELinuxProcessSemantics5Riscv5Instr5mulop01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec5m_mulK4ELinuxProcessSemantics5Riscv5Instr5instr0BC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs<memchr_wordsC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr<nth_error_ltC47Corelib4Init5Peano2ltC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z8inj_succC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs5NOB_SC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_andiC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MStateAunsigned_lit_wrapK4ELinuxProcessSemantics5Riscv5Instr5aluop0:C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_andiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_sltuC56Stdlib6ZArith6BinInt1Z3b2zC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge:v_sltu_b2zK4ELinuxProcessSemantics5Riscv5Instr5aluop05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_sltuK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge;zr_land_litC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs:memchr_midC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses>iff_TransitiveC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6ProofsAb2z_word_zero_iffK47Corelib4Init5Logic2or02C47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge<zb_land_maskC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z9add_assocK4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C47Corelib4Init9Datatypes4negbC47Corelib4Init5Logic5proj1C46Stdlib4Bool4Bool=negb_true_iffC46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge7zr_wordC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge5inr64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec6evt_eqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC56Stdlib6ZArith6BinInt1Z7sub_0_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState=Z_to_bv_plus0C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs5NOB_0C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset8F_memchr6Proofs;memchr_headC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z:shiftr_0_rC56Stdlib6NArith6BinNat1N3addC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Str_memset7InitMem>extract8_via64I47Corelib7Numbers7BinNums1N00C56Stdlib6ZArith4Znat3N2Z6inj_leC56Stdlib6ZArith4Znat3N2Z7inj_addC56Stdlib6ZArith6BinInt1Z=shiftr_shiftrC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?at_random_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le8".

Module F_memchr.



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import StrFun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.  
Local Open Scope bv_scope.

Definition memchr_entry := 0x27a6c%Z.




Section ZFacts.
  Open Scope Z_scope.
  Lemma lxor_lt_256 : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 256.
  Proof.
    intros a b Ha Hb. pose proof (Z.lxor_nonneg a b) as Hnn. split; [lia|].
    destruct (Z.eq_dec (Z.lxor a b) 0) as [->|Hnz]; [lia|].
    apply (proj2 (Z.log2_lt_pow2 (Z.lxor a b) 8 ltac:(lia))).
    pose proof (Z.log2_lxor a b ltac:(lia) ltac:(lia)) as Hl.
    assert (Z.log2 a < 8). { destruct (Z.eq_dec a 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
    assert (Z.log2 b < 8). { destruct (Z.eq_dec b 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
    lia.
  Qed.

  Lemma lxor_split : forall x y x' y', 0 <= x < 256 -> 0 <= x' < 256 -> 0 <= y -> 0 <= y' ->
    Z.lxor (x + 256 * y) (x' + 256 * y') = Z.lxor x x' + 256 * Z.lxor y y'.
  Proof.
    intros x y x' y' Hx Hx' Hy Hy'.
    pose proof (lxor_lt_256 x x' Hx Hx') as Hl.
    apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, !testbit_split by lia.
    destruct (i <? 8); rewrite Z.lxor_spec; reflexivity.
  Qed.

  Lemma le_val_nonneg : forall bs, bytes_ok bs -> 0 <= le_val bs.
  Proof. intros bs H. pose proof (le_val_range bs H). lia. Qed.

  Lemma le_val_xor_bcast : forall bs c, bytes_ok bs -> 0 <= c < 256 ->
    Z.lxor (le_val bs) (c * ones (length bs)) = le_val (map (fun b => Z.lxor b c) bs).
  Proof.
    induction bs as [|b bs IH]; intros c Hok Hc.
    - cbn. rewrite Z.mul_0_r. reflexivity.
    - inversion Hok as [|b0 bs0 Hb Hbs]; subst. cbn [le_val ones length map].
      replace (c * (1 + 256 * ones (length bs))) with (c + 256 * (c * ones (length bs))) by lia.
      rewrite lxor_split; try lia.
      + rewrite IH by assumption. reflexivity.
      + apply le_val_nonneg. exact Hbs.
      + pose proof (le_val_range (repeat 1 (length bs))) as Hr. assert (0 <= ones (length bs)); [|nia].
        clear. induction (length bs); cbn; lia.
  Qed.

  Lemma bytes_ok_xor : forall bs c, bytes_ok bs -> 0 <= c < 256 -> bytes_ok (map (fun b => Z.lxor b c) bs).
  Proof.
    intros bs c H Hc. unfold bytes_ok in *. rewrite Forall_map. eapply Forall_impl; [|exact H].
    intros b Hb. apply lxor_lt_256; assumption.
  Qed.

  Lemma In0_xor : forall bs c, In 0 (map (fun b => Z.lxor b c) bs) <-> In c bs.
  Proof.
    intros bs c. rewrite in_map_iff. split.
    - intros (b & Hb & Hin). apply Z.lxor_eq in Hb. subst. exact Hin.
    - intros Hin. exists c. split; [apply Z.lxor_nilpotent| exact Hin].
  Qed.
End ZFacts.






Definition memchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (buf : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1
                 (Z_to_bv 64 (memchr_res (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf))
                 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ bytes_at psegs m' (bv_unsigned a0) buf.

Section Proofs.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : list byte).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis BUF : bytes_at psegs m (bv_unsigned a0) buf.
  Hypothesis OK : memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf.
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono psegs m m := wmono_refl psegs m.

  Notation A := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation c := ((bv_unsigned a1) mod 256)%Z.
  Notation len := (Z.of_nat (length buf)).
  Notation POST := (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m).
  
  Notation ST pc x5 x10 x12 x13 x14 x15 x16 x17 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 x10 (Z_to_bv 64 c) x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
  Notation CMAGIC := 72340172838076672%Z.      
  Notation HIGHS := 9259542123273814144%Z.     
  Notation ONES := 72340172838076673%Z.       

  
  Definition NOB (i : Z) : Prop :=
    forall j b, (j < Z.to_nat i)%nat -> nth_error buf j = Some b -> bv_unsigned b <> c.

  Lemma A_bound : (0 <= A /\ A + len <= 2^64 /\ 0 <= n < 2^64 /\ 0 <= c < 256)%Z.
  Proof.
    pose proof (bytes_at_bound _ _ _ _ BUF).
    pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R.
    pose proof (Z.mod_pos_bound (bv_unsigned a1) 256). cbn. lia.
  Qed.

  Lemma NOB_0 : NOB 0.
  Proof. intros j b Hj. cbn in Hj. lia. Qed.

  Lemma NOB_S : forall i b, (0 <= i)%Z -> NOB i -> nth_error buf (Z.to_nat i) = Some b -> bv_unsigned b <> c -> NOB (i + 1).
  Proof.
    intros i b Hi H Hn Hb j b' Hj Hn'.
    destruct (Nat.eq_dec j (Z.to_nat i)) as [->|NE]. { rewrite Hn in Hn'. injection Hn' as <-. exact Hb. }
    eapply H; [|exact Hn']. lia.
  Qed.

  
  Lemma ok_cases :
    (exists j b, Z.of_nat j < n /\ nth_error buf j = Some b /\ bv_unsigned b = c /\
       (forall j' b', (j' < j)%nat -> nth_error buf j' = Some b' -> bv_unsigned b' <> c) /\
       (n <= len \/ Z.of_nat j + 1 + (- (A + Z.of_nat j + 1)) mod 8 <= len))%Z
    \/ ((forall j b, (Z.of_nat j < n)%Z -> nth_error buf j = Some b -> bv_unsigned b <> c) /\ (n <= len)%Z).
  Proof.
    pose proof OK as H. unfold memchr_ok in H.
    destruct (find_byte c (firstn (Z.to_nat n) buf)) as [j|] eqn:FB.
    - left. destruct (find_byte_Some _ _ _ FB) as (Hl & (b & Hn & Hb) & Hmin).
      rewrite firstn_length in Hl.
      rewrite nth_error_firstn in Hn. replace (Nat.ltb j (Z.to_nat n)) with true in Hn by (symmetry; apply Nat.ltb_lt; lia).
      exists j, b. repeat split; try assumption; try lia.
      intros j' b' Hj' Hn'. eapply Hmin; [exact Hj'|]. rewrite nth_error_firstn.
      replace (Nat.ltb j' (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn'.
    - right. split; [|exact H]. intros j b Hj Hn. eapply (find_byte_None _ _ FB j). rewrite nth_error_firstn.
      replace (Nat.ltb j (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn.
  Qed.

  Lemma readable : forall i, (0 <= i < n)%Z -> NOB i -> exists b, nth_error buf (Z.to_nat i) = Some b.
  Proof.
    intros i Hi HN. destruct (nth_error buf (Z.to_nat i)) as [b|] eqn:E; [exists b; reflexivity|].
    exfalso. apply nth_error_None in E.
    destruct ok_cases as [(j & b & Hj & Hn & Hb & Hmin & _)|(Hall & Hlen)]; [|lia].
    pose proof (nth_error_lt _ _ _ Hn).
    destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]; [|lia].
    exact (HN _ _ Hlt Hn Hb).
  Qed.

  Lemma readable8 : forall i, (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    (Z.to_nat i + 8 <= length buf)%nat.
  Proof.
    intros i Hi Hi8 Hal HN.
    destruct ok_cases as [(j & b & Hj & Hn & Hb & Hmin & Hsl)|(Hall & Hlen)]; [|lia].
    pose proof (nth_error_lt _ _ _ Hn).
    destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]. { exfalso. exact (HN _ _ Hlt Hn Hb). }
    destruct Hsl as [Hsl|Hsl]; [lia|].
    destruct (Nat.lt_ge_cases j (Z.to_nat i + 8)) as [Hlt8|]; [|lia].
    Z.div_mod_to_equations. lia.
  Qed.

  Lemma res_found : forall i b, (0 <= i < n)%Z -> NOB i -> nth_error buf (Z.to_nat i) = Some b -> bv_unsigned b = c ->
    memchr_res A c n buf = (A + i)%Z.
  Proof.
    intros i b Hi HN Hn Hb. unfold memchr_res.
    rewrite (find_byte_charact c _ (Z.to_nat i) b); [lia| | exact Hb|].
    - rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn.
    - intros j b' Hj Hn'. rewrite nth_error_firstn in Hn'. destruct (Nat.ltb j (Z.to_nat n)); [|discriminate].
      exact (HN _ _ Hj Hn').
  Qed.

  Lemma res_none : NOB n -> memchr_res A c n buf = 0%Z.
  Proof.
    intros HN. unfold memchr_res. rewrite find_byte_None_intro; [reflexivity|].
    intros j b Hn. rewrite nth_error_firstn in Hn. destruct (Nat.ltb_spec0 j (Z.to_nat n)); [|discriminate].
    exact (HN j b ltac:(lia) Hn).
  Qed.

  
  Lemma memchr_tail : forall (k : nat) (i : Z) (x5 x12 x14 x15 x16 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i ->
    evt psegs POST (ST 0x27b0c x5 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (n - i)) x14 x15 x16 x17).
  Proof.
    induction k as [|k IH]; intros i x5 x12 x14 x15 x16 x17 Hk Hi HN; pose proof A_bound as AB; [lia|].
    destruct (readable i Hi HN) as [b Hn]. pose proof (nth_error_lt _ _ _ Hn).
    pose proof (u8ro_read psegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
    zstep. zstep. if_cases K; zify_cond K.
    -  zstep. rewrite <- (res_found i b Hi HN Hn K). finish.
    - zstep. zstep. zstep. if_cases K0; zify_cond K0.
      + replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (IH (i + 1)%Z); try lia. eapply NOB_S; eauto; lia.
      +  zstep. zstep. rewrite <- res_none at 1. { finish. }
        replace n with (i + 1)%Z by lia. eapply NOB_S; eauto; lia.
  Qed.

  
  Lemma memchr_tail_entry : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i ->
    evt psegs POST (ST 0x27b04 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    ltac2:(KReplay.run1 (kr_t_Str_memset ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g0011S12g001OS13Q13Q13Q13Q13Q13g0024S14O1O1S15O1S16O1O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:g002YS1;g0034S1<g003PS1=f6O2Q1<f6g003nS1>Q19p,2a2O2S1?O2O2g004XS1@f7O1g006>Q1;Q1<Q1=Q1>Q19p,2a0O2S1AO2S1BQ1;Q1<g007hS1CQ1Ag008ES1Dg008eQ11Q12Q16O1O1S1Ep,3bufO2S1FO1S1GO2g009Eg009bS1HQ13Q14O1O1S1IQ1HQ18O1S1JO2S1KO2S1LQ1;Q1;Q1<Q1=Q1?O2S1Mg00:@S1NQ1?Q1KO2O2Q1;Q1<Q1=g00:\Q1>Q19p,2a1O2S1OQ1HQ13Q13Q18O1O1S1PO1S1QO2S1RO2S1SQ1NQ1RQ1QO2O2S1TO2O2O2g00;<S1UQ1:g00;ZS1Vg00=6S1WQ19g00=\S1XQ1?f9O2S1YO2S1Zg00>9Q12Q13Q13g00>aS1[Q14O1O1S1\O1S1]O1S1^g00?FS1_Q1^Q1=g00?iS1`Q1^Q1=O2O3S1aO2S1bO2Q1:g00@\S1cQ1:f0Q1WQ19Q1XQ1?f:O2O2S1dO3i201bpB0120S1eQ1UQ1:Q1WQ19Q1CQ1YQ1bO2O2Q1eQ1UQ10Q1YQ10Q1cQ1:Q1WQ19f0O2S1fQ1dO3i211zpB0121g00A6S1gQ1:Q1ZO2Q1cQ1:Q1ZQ1ZO3eQ1CQ1YQ1=O2g00APS1hQ1YO1O6Q1WQ19Q1CQ1>Q19Q1ZO2Q1bO2O2g00B1S1iQ1YQ1bO2O6g00CTS1jg00D<S1kQ1Zg00DhS1lQ1^Q19Q1aO3S1mO3S1ng00ESS1oQ1ZQ1^Q1aO3O6Q1cQ1:Q1nQ1ZQ1:eO3g00G1S1pg00HOS1qg00IdS1rp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,1Fp,2fcp,2a0p,2a1p,2a2p,3bufp,1mOGS1sg00KKS1tp,2rap,2spp,2gpp,2tpf9p,2t1p,2t2p,2s0p,2s1Q1WQ19Q1CQ1Af:O2O2S1uQ1WQ19Q1RO2S1vQ1df8f7f6f5f4p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ1WQ19Q1HQ13Q13Q1[Q13Q13Q13Q13Q13Q1[Q1[Q13Q1[Q1[Q1[Q1[Q15O1O1O1O1O1O1O1O1O1S1wO1O1S1xO1O1O1O1O1O2S1yp,2fcg00L^S1zQ1:O1S1{p,1mg00M@S1|Q1qO1Q1_Q12Q17O1S1}Q1HQ1[Q1[Q13Q13Q1[Q13Q13Q1[Q13Q1[Q1[Q13Q13Q13Q13Q1]O1S1~O1O1S20O1O1O1O1O1S21O1O1O1O1O1O1O1O1S22Q1`Q1}Q22O2O3S23g00N]S24Q1kQ1_Q12Q1[Q13Q14O1O1S25O1S26Q1HQ1[Q1\O1S27O1Q1`Q26Q1HQ21O1O2O3Q1_Q26Q1HQ1]O1S28Q1`Q26Q28O2O3S29Q1aO4S2:Q1HQ15O1S2;g00OIS2<g00P\S2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:g00QIQ1:O1S2>g00R6S2?Q1:p,2t6O2Q2>O4S2@Q2?Q1:f6O2S2AQ2>O4Q2?Q1:p,2t2O2S2BQ2=Q1:Q2>Q2?Q1:p,2s7O2Q2>O4S2CO4Q2?Q1:p,2gpO2S2DQ2=Q1:Q2=Q1:Q2>Q2?Q1:p,2s3O2Q2>O4Q2?Q1:Q1vO2Q2=Q1:Q2>Q2?Q1:p,3s11O2Q2>O4O4S2EO4Q2?Q1:p,2raO2S2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:f4O2Q2>O4Q2?Q1:p,2s1O2S2GQ2=Q1:Q2>Q2?Q1:p,2s9O2Q2>O4S2HO4Q2?Q1:f9O2S2IQ2=Q1:Q2=Q1:Q2>Q2?Q1:p,2s5O2Q2>O4S2JQ2?Q1:Q1dO2S2KQ2=Q1:Q2>Q2?Q1:p,2t4O2Q2>O4S2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:f5O2Q2>O4S2MQ2?Q1:p,2s0O2S2NQ2=Q1:Q2>Q2?Q1:p,2s8O2Q2>O4S2OO4Q2?Q1:p,2tpO2S2PQ2=Q1:Q2=Q1:Q2>Q2?Q1:p,2s4O2Q2>O4S2QQ2KQ2=Q1:Q2>Q2?Q1:p,2t3O2Q2>O4S2RO4O4Q2?Q1:p,2spO2S2SQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:p,2s2O2Q2>O4S2TQ2?Q1:Q1uO2Q2=Q1:Q2>Q2?Q1:p,3s10O2Q2>O4S2UO4Q2?Q1:p,2t1O2S2VQ2=Q1:Q2=Q1:Q2>Q2?Q1:p,2s6O2Q2>O4S2WQ2?Q1:f7O2S2XQ2=Q1:Q2>Q2?Q1:p,2t5O2Q2>O4S2YO4O4O4O4S2Zp,1FQ1WQ19Q1HQ13Q13Q13Q1[Q1xO1S2[O1O1O1O1S2\O2S2]p,2fcQ1{p,1mQ1|Q1qO1O7Q1gg00RXS2^Q11Q1}O1S2_O1S2`Q2?Q2_Q23O2S2aO2Q1cQ2`g00S:S2bQ1qQ1yO2Q2aO3dQ1gg00T<S2cg00T\S2dO2S2eQ1cQ2cg00U<S2fQ23O1Q2dO3dQ1gQ2^g00V<g00V\S2gQ10O2S2hO1S2iQ2?Q2hg00WHS2jQ2gQ10Q2:Q2;O4O2S2kO2Q1cQ2ig00WhS2lQ23O1Q2kO3dg00XYS2mQ1:Q1:g00Z4S2ng00[<S2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q2XQ2>O4Q2BQ2CO4Q2DQ2EO4S2pQ2FQ2=Q1:Q2=Q1:Q2MQ2GQ2HO4S2qQ2?Q1:f:O2S2rQ2=Q1:Q2JQ2?Q1:f0O2S2sQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2>Q2AQ2>O4Q2NQ2OO4Q2PQ2=Q1:Q2QQ2?Q1:Q1WQ19Q1XQ1?f;O2O2S2tO2S2uQ2RO4O4Q2SQ2=Q1:Q2=Q1:Q2TQ2?Q1:Q1WQ19Q1CQ1Af;O2O2O2Q2UO4Q2VQ2=Q1:Q2WQ2?Q1:f8O2S2vQ2YO4O4O4S2wO4p,1FQ2]p,2fcQ1{p,1mQ1|Q1qO1O7O2i221tpB0122Q1jQ1kQ1dQ1mO3Q1df0O5Q1pQ1qQ1sQ2Zp,1FQ2]p,2fcQ1{p,1mQ1|Q1qO1Q1_Q1}Q1HQ1[Q1[Q13Q13Q13Q1[Q1[Q13Q13Q13Q1[Q1[Q20O1O1O1O1O1O1O1O1O1O1O1O1O1S2xQ1`Q1}Q2xO2O3S2yg00\Cg00\oQ29Q1_Q26Q1=Q1`Q26Q1=O2O3S2zQ1_Q12Q27O1S2{Q1HQ1~O1S2|Q1`Q2{Q2|O2O3S2}O4S2~Q2;Q2<Q2Zp,1FQ2cQ1:g00]aS30Q19Q1dQ1WQ19Q1=O2S31O3S32Q1WQ19Q1HQ13Q13Q13Q13Q13Q1[Q1wO1O1O1S33O1O1O1O1S34O2S35Q1WQ19Q1HQ13Q13Q1[Q2[O1O1O1O1S36O2S37n0100000020000S38p,2fcQ1{p,1mQ1|Q1qO1O7Q1gQ2`Q2?Q2_Q2yO2S39O2Q1cQ2`Q2bQ1qQ2]O2Q39O3dQ2eQ1cQ2cQ2fQ2yO1Q2dO3dQ1gQ2iQ2?Q2hQ2jQ2gQ10Q2~Q2;O4O2S3:O2Q1cQ2iQ2lQ2yO1Q3:O3dg00^NQ1:Q2nQ2oQ2<Q2=Q1:Q2=Q1:Q2pQ2FQ2=Q1:Q2qQ2rQ2=Q1:Q2JQ2uQ2LO4O4O4Q1{Q2wO4p,1Ff0p,2fcQ1{p,1mQ1|Q1qO1O7O2i231ypB0123Q2cQ1:Q30Q19Q1dg00_iS3;O3g00`NS3<Q19Q2]Q1lQ2{Q19Q2}O3O3Q3<Q19Q2]Q1WQ19Q2;O2O3n0100000020101Q38g00a3Q32Q2\Q34Q36Q2;Q2{Q2}Q1gQ10Q34O2Q1gQ10Q36O2O9O4Q32Q2cQ1gQ2cf0O2Q1cQ2cQ30Q19Q2tQ31O3f0O3Q2cQ1cQ2cQ30Q19Q1WQ19Q1XQ1?f=O2O2Q31O3f0O3g00bRS3=Q1qQ1sQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q2rQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2vQ2>O4Q2GQ2HO4Q2?Q1:f=O2S3>Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?f>O2O2S3?O2S3@Q2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2>Q2IQ2>O4Q2NQ2OO4Q2PQ2=Q1:Q2QQ3@Q2RO4O4Q2SQ2=Q1:Q2=Q1:Q2TQ2?Q1:Q1WQ19Q1CQ1Af>O2O2O2Q2UO4Q2VQ2=Q1:Q2WQ2?Q1:f;O2Q2YO4O4O4O4p,1FQ2cQ1:f1Q35Q37n0100000020000p,2fcQ1{p,1mQ1|Q1qO1O7O3i241KpB1124f1Q1cQ2cQ30Q19Q1WQ19Q1XQ1?f<O2O2Q31O3S3Ag00cdS3BO3Q1gQ10Q1=O2Q1cQ10Q1=Q1>Q19Q31O2S3CO3S3DdS3EQ3DQ1UQ10Q3CQ10Q1cQ2cg00dDS3FQ1>Q19Q1WQ19Q1XQ1?f?O2S3GO2O2S3Hf0O2S3IQ3BO3pB0121f1Q1=f0O6Q1cQ2cQ3FQ1>Q19Q3?O2Q1=O2S3JQ3BO3g00daS3KQ10Q3HQ10Q1cQ2cQ3Ff0Q1=O2S3LQ3BO3pB0121f0Q3Gg00e=Q3Gg00faQ3Gg00h9Q1FO1S3MQ1<Q1=Q1GO2S3Ng00h^Q1OQ1QO2S3OQ1<Q1=Q1OO2Q1<Q1=Q1QO2Q1SpB1000pB1000S3Pg00iOQ1IQ1JO2S3QQ1NQ1=Q1IO2Q1<Q1=Q1JO2Q1NQ1=Q1KO2pB1000pB1000S3RQ1<Q1=Q1IO2S3Sg00j7S3Tg00jSQ1IQ1Jf1O3pB0000i252HapB0125S3UQ3SQ3TQ1<Q1=Q1KO2pB1000pB1125S3Vp-0p-0p-0p-0Q10Q10g00k7g00kWS3Wg00lCg00loS3XQ10g00mXS3YQ10g00nAS3ZQ3ZQ3Zg00n`S3[O1O1S3\O1O2Q3XQ10Q3YQ10Q3\O2Q3YQ10Q3[O2O3O3g00o?O2g00okS3]Q3WO1O3g010KS3^Q3WO1g010kQ10g011IS3_Q10f2O2f1g011gQ10O1O4S3`g012ES3aQ10O1g012cS3bg013GS3cQ10O1g0142S3dg014QS3eQ3eg0151S3fg015QS3gQ3cQ10O1Q3dQ3eQ3eQ3fg0165S3hQ3cQ10O1Q3dQ3eQ3eQ3ff4O6S3iQ3gQ3cQ10O1Q3dQ3eQ3eQ3fQ3hQ3cQ10O1Q3dQ3eQ3eQ3ff5O6Q3gQ3cQ10O1Q3dQ3eQ3eQ3fQ3gQ3cQ10O1Q3dQ3eQ3eQ3fQ3hQ3cQ10O1Q3dQ3eQ3eQ3ff6O6g016YS3jQ3cQ10O1Q3dQ3eQ3eQ3fg017=S3kQ10g017hS3lQ10Q14O2S3mg018KS3ng0192Q10g019US3oQ10Q1IO2Q19O3S3pO4g01:8S3qO7O7Q3hQ3cQ10O1Q3dQ3eQ3eQ3ff7O6O7O7O7Q1zQ3eO1Q3bQ3cQ10O1Q3dQ3eQ3eQ3fQ3gQ3cQ10O1Q3dQ3eQ3eQ3fQ3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3oQ10Q1=O2S3rg01:XS3sQ3lQ10Q13Q14O1O2S3tO4Q3qO7Q3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3tQ3sQ3mO4Q3qO7O7Q1zQ3eO1Q3gQ3cQ10O1Q3dQ3eQ3eQ3fQ3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3rQ3sg01;?S3uQ10Q3mQ3tO3S3vO4Q3qO7Q3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3vQ3nQ3pO4Q3qO7O7O8O8g01;bQ3cQ10O1Q3fO2S3wg01<Df0f2Q1gQ2cQ3BO2Q1cQ2cg01=6f0f2O2Q3BO3dg01=bQ10Q1=f1O3O4S3xi264__ffpB2126i278__varmappB2127i285__witpB2128i294__x1pB0129i2:4__x2pB012:i2;4__p1pB012;i2<4__p2pB012<i2=4__p3pB012=i2>4__p4pB012>p-0p-0p-0p-0Q10Q10Q1;f2Q1;f3Q1;Q1;f4Q1Nf0Q1KO2O2f5O2O2O2Q1;Q1<Q1=f2O2S3yQ1<f2f1O2O2Q1;Q1<Q1=Q1Xf2f3O2S3zO2Q1NQ3zQ1KO2O2pB1000pB1000pB1129pB112:pB112;pB112<pB112=pB112>f0Q1TQ1MQ1LQ1BfDQ1?f;f=O8i2?7__arithpB212?i2@7__sat18pB212@i2A7__sat19pB212Ai2B7__sat20pB212Bi2C4cstrpB212CO2O2S3{O6Q1cQ2cQ3FQ3GQ1=O2S3|Q3BO3Q10Q10Q1;Q1cQ2cQ3Ff1f0O2S3}Q3BO3Q1cQ10f2f1O3S3~pB1000S40Q1cQ10f1f0O3S41Q1cQ2cQ3Ff2f1O2S42Q3BO3S43pB1000Q43Q1cQ10f3f2O3S44pB1000g01>Af1f0O2f1n2001000000120000000i2D1mpB012Di2E1npB012EQ10Q10Q40pB112DpB112Ef0Q1XQ1?fAO2S45Q1=f1O3S46Q1cQ10Q45Q1=O3S47Q1UQ1:Q1VQ3;Q1bO2Q1:Q1cQ1:f0Q31O3pB0120S48Q1UQ1:Q1WQ19Q1CQ1=Q1bO2O2Q48Q1gQ1:Q31O2Q1cQ1:Q31Q31O3eQ1WQ19Q1CQ3CQ1bO2O2Q1iQ1=Q1bO2O6Q1jQ1kQ3;Q1mO3S49Q1oQ3;Q1^Q1aO3O6Q1cQ1:Q49Q31Q1:eO3Q1pQ1qQ1sQ2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q2?Q1:f?O2S4:Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q3>Q2>O4Q2GQ2HO4Q2?Q1:fBO2S4;Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fCO2S4<O2O2S4=Q2LO4O4O4S4>Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:f>O2Q2>O4S4?Q2NQ2OO4Q2PQ2=Q1:Q2QQ4=Q2RO4O4S4@Q2SQ2=Q1:Q2=Q1:Q2TQ2?Q1:Q1WQ19Q1CQ1AfCO2O2O2Q2UO4Q2VQ2=Q1:Q2WQ2?Q1:f@O2S4AQ2YO4S4BO4O4O4p,1FQ35p,2fcQ1{p,1mQ1|Q1qO1Q1_Q1}Q1HQ1[Q1[Q13Q13Q1[Q13Q13Q13Q25O1S4CO1O1O1O1O1O1O1O1S4DQ1`Q1}Q4DO2O3S4EQ24Q1kQ1_Q26Q1HQ4CO1S4FQ1`Q26Q4FO2O3Q2zQ1aO4S4GQ2;Q2<Q2=Q1:Q4>Q1{Q2=Q1:Q4@Q2SQ2=Q1:Q2=Q1:Q2TQ2?Q1:Q31O2S4HQ2UO4S4IQ2VQ4BO4O4O4p,1FQ1WQ19Q1HQ13Q13Q1[Q33O1O1O1O1O2S4Jp,2fcQ1{p,1mQ1|Q1qO1O7Q1gQ2`Q2?Q2_Q4EO2S4KO2Q1cQ2`Q2bQ1qQ35O2Q4KO3dQ2eQ1cQ2cQ2fQ4EO1Q2dO3dQ1gQ2iQ2?Q2hQ2jQ2gQ10Q4GQ2;O4O2S4LO2Q1cQ2iQ2lQ4EO1Q4LO3dQ2mQ1:Q1:Q2nQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q4AQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q4?Q2GQ2HO4Q2?Q1:fCO2S4MQ2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fDO2S4NO2S4OO2S4PQ2LO4O4O4S4QQ1{Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2>Q4:Q2>O4S4RQ2NQ2OO4Q2PQ2=Q1:Q2QQ4PQ2RO4O4S4SQ2SQ2=Q1:Q2=Q1:Q2TQ2sQ2UO4Q2VQ2=Q1:Q2WQ2?Q1:fAO2S4TQ2YO4S4UO4O4O4p,1FQ4Jp,2fcQ1{p,1mQ1|Q1qO1O7O2pB0122Q49Q31f0O5Q1UQ1:Q1Vp,2raQ1bO2Q1:Q1cQ1:g01>aS4VQ19f0g01?FS4WQ19g01?kO2S4XO3g01@PS4Yp,2raO1O3pB0120Q1UQ10Q1>Q19p,2raO2S4ZQ10Q1cQ1:Q4VQ19Q1fQ4WQ19Q1WQ19Q1HQ14O1O2O2S4[O3Q4Yp,2raO1O3pB0121Q1UQ1:p,2raQ1:Q1cQ1:Q4VQ19f0Q4[O3Q4Yp,2raO1O3pB0120Q1gQ1:Q4Yp,2raO1O2Q1cQ1:Q4Yp,2raO1Q4Yp,2raO1O3eQ1WQ19Q4ZO2g01Agp,2raO1O6Q1CQ4ZQ1=O2Q1hQ4ZO1O6Q3<Q19p,2raQ1mO3S4\g01CFp,2raQ1^Q1aO3O6Q1cQ1:Q4VQ19Q4\Q4XO3S4]Q4Yp,2raO1Q1:eO3Q1pQ1qQ1sQ2=Q1:Q4QQ1{Q2=Q1:Q4SQ2SQ2=Q1:Q4IQ2VQ4UO4O4O4S4^p,1FQ4Jp,2fcQ1{p,1mQ1|Q1qO1Q1_Q1}Q1HQ1[Q1[Q1[Q13Q13Q1[Q1[Q1PO1O1O1O1O1O1O1O1S4_Q1`Q1}Q4_O2O3S4`g01DeQ1_Q26Q1=Q1`Q26Q1QO2O3Q1_Q26Q1HQ14O1Q1`Q26Q1HQ14O1O2O3Q1aO3S4aQ2;Q2<Q4^p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q1gQ2`Q2?Q2_Q4`O2S4bO2Q1cQ2`Q2bQ1qQ4JO2Q4bO3dQ2eQ1cQ2cQ2fQ4`O1Q2dO3dQ1gQ2iQ2?Q2hQ2jQ2gQ10Q4aQ2;O4O2S4cO2Q1cQ2iQ2lQ4`O1Q4cO3dQ2mQ1:Q1:Q2nQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q4TQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q4RQ2GQ2HO4Q2?Q1:fDO2S4dQ2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fEO2O2S4eO2S4fQ2LO4O4O4S4gQ1{Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2>Q4AQ2>O4S4hQ2NQ2OO4Q2PQ2=Q1:Q2QQ4fQ2RO4O4S4iQ2SQ2=Q1:Q4IQ2VQ2=Q1:Q2WQ4;Q2YO4S4jO4S4kO4S4lO4S4mp,1Ff0p,2fcQ1{p,1mQ1|Q1qO1O7O2pB0122Q4]Q4Yp,2raO1f0O5Q1cQ10g01EQQ1AQ1RQ1?p,3bufO4S4nQ1=O3g01FmS4oQ2op-0pB1000Q2op-0i2F2mspB112FQ1cQ2op-0pB1000O1S4pg01GhS4qQ2op-0Q1cQ2oO1g01HOp-0p-0p-0g01HmS4rO4S4sO4S4tQ3=Q1qO1Q4oQ3^g01IKS4uO1Q2op-0pB1000Q2op-0pB112FpB1000S4vQ1cQ3^Q4uO1O1S4wQ4qQ2op-0pB1000Q2op-0pB112FQ4pQ4tO4S4xQ3=g01JJS4yQ3^Q4uO1Q4vpB1000S4zQ4qQ3^Q4uO1Q4vQ4wQ4xO4S4{g01K7S4|Q4zQ4{g01KmS4}Q3^Q4uO1Q4vQ4xQ4}Q2op-0pB1000Q2op-0pB112FQ4tQ4}Q2op-0Q4sg01Ldp-0Q4rg01MUO3O4O4O4O3Q3=O4Q1qg01NFS4~Q3^Q4uO1Q1qO2O8Q1sQ4~Q2op-0pB1000Q1sO2Q2<Q4mp,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q2=Q1:Q4gQ1{Q2=Q1:Q4iQ2SQ2=Q1:Q2=Q1:Q2TQ2?Q1:Q1WQ19Q4nO2S50O2S51Q2UO4S52Q2VQ4jO4S53O4S54O4S55p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7S56Q4yg01O2Q26Q1:O2S57Q57Q1:Q2_Q2^Q1:O1S58Q1:Q2^Q1EO1pB1000S59Q59Q2oi2G2ropB112GS5:pB112DS5;i2H2rvpB112HS5<i2I2fcpB112IS5=i2J2pcpB112JS5>i2K1FpB112KS5?i2L1RpB112LS5@Q4qQ57Q5?Q1cg01O^Q1:O1S5AO1S5BQ4qQ57Q5>Q1cQ57O1Q4qQ1:Q5=Q1cQ1:O1S5CQ4qQ2_Q5<Q1cQ2_O1Q4qQ58Q5;Q1cQ58O1S5DQ4qQ59Q5:Q1cQ59O1S5EQ4qQ59Q2oQ5EQ1cQ2oO1O4S5FO4S5GO4S5HO4S5IO4S5JO4S5KO4S5LQ4|Q5@Q5LQ4}Q5AQ5?Q5KQ4}Q57Q5>Q5JQ4}Q1:Q5=Q5IQ4}Q2_Q5<Q5HQ4}Q58Q5;Q5GQ4}Q59Q5:Q5FQ4}Q59Q2oQ1cQ2oO1g01PKS5MQ2oO1O4O4O4O4O4O4O4O3Q2<Q4mQ55Q4oQ58Q5AQ5Ai2M1rpB112MS5NQ5DQ4qQ5AQ5AQ5BQ5BO4S5OQ2=Q1:Q4gO2Q4oQ5AQ58Q5NpB1000S5PQ5BQ4qQ58Q5NQ5DQ5OO4S5QQ2=Q1:O1S5RQ4yQ5AQ5PpB1000S5SQ4qQ5AQ5PQ5BQ5QO4S5TQ4|Q5SQ5TQ4}Q5AQ5PQ5QQ4}Q58Q5NQ5OQ4}Q5AQ5AQ5BQ5MQ5AO1O4O4S5UO4O3Q5RO4S5VQ4gQ4~Q5AQ4gO2O8Q1{Q4~Q58Q1{O2S5WQ4lQ54Q4oQ58Q5NQ5DQ5OQ2=Q1:Q4iO2Q4oQ5AQ5PQ5BQ5QQ5RQ5VQ4iQ4~Q5AQ4iO2O8Q2SQ4~Q58Q2SO2Q4kQ53Q4yQ5AQ58Q5Ni2N1vpB112NS5Xi2O1lpB112OS5YQ4qQ5AQ5XQ5BQ5QO4S5ZQ4|Q5YQ5ZQ4}Q5AQ5XQ5QQ5UO4S5[O3Q5RQ4IQ52Q4oQ5AQ5XQ5BQ5QQ5RQ4yQ5AQ5XpB1000S5\Q5ZQ4|Q5\Q5ZQ5[O3Q5RO4Q2TQ4~Q5AQ2TO2Q4HQ51Q4yQ1:Q58i2P1apB112PS5]Q4qQ1:Q58Q5CQ5DO4S5^Q4|Q5]Q5^Q4}Q1:Q58Q5DQ5MQ58O1O4O3Q2?Q1:O1Q31Q50Q4yQ10Q1:pB1121S5_Q4qQ10Q1:Q1cQ10O1Q5CO4S5`Q4|Q5_Q5`Q4}Q10Q1:Q5CQ5MQ1:O1O4O3Q1WQ19O1Q1=Q4ng01Q:Q10Q1cQ10O1g01QeQ10O1Q4nQ1=f0O6O7O7Q2UQ2UQ4~Q5AQ2UO2O>Q2VQ2VQ4~Q58Q2VO2Q4jQ4jQ4~Q5AQ4jO2O=O;O;p,1Fp,1FQ4~Q57p,1FO2Q4Yp,2raO1Q4Yp,2raO1Q4~Q1:Q4Yp,2raO1O2p,2fcp,2fcQ4~Q2_p,2fcO2Q1{Q1{Q5Wp,1mp,1mQ4~Q59p,1mO2Q1|Q1qO1Q1|Q1qO1Q4~Q59Q1|Q1qO1O2OIO;i2Q5lemmapB012Qg01RTQ3MQ3NQ3OQ3PQ3QQ3RQ3UQ3Vp-0Q10Q10Q3]Q3WO1Q3^Q3WO1Q3`Q3aQ10O1Q3bQ3cQ10O1Q3dQ3eQ3eQ3fQ3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3uQ10Q3tQ3mO3g01T?S5aQ3rO4Q3qO7S5bQ1zQ3eO1Q3bQ3cQ10O1Q3dQ3eQ3eQ3fQ3gQ3cQ10O1Q3dQ3eQ3eQ3fQ3iQ3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3mQ3sQ3tO4Q3qO7S5cO7Q1zQ3eO1Q3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3mQ5aQ3tO4Q3qO7O8O8Q3wQ3xpB2126pB2127pB2128pB0129pB012:pB012;p-0Q10Q10Q1cQ10Q1Xf1f0O2Q1=O3S5dQ1;f3Q1<f1f2O2S5eO2Q1cQ10f2f3O3pB1000pB1000pB1129pB112:pB112;f0Q1<Q1=fIO2S5fQ1?fIf7fBO5pB212?pB212@pB212ApB212BpB212CQ1cQ10fDQ1?O3Q3KQ10fEQ10Q1@f0O1pB0121f=Q1?f0O6i2R1HpB212RO1g01TfQ1qQ1sQ2<Q2=Q1:Q4QQ1{Q2=Q1:Q4SQ2SQ2=Q1:Q52Q2VQ4UO4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7S5gg01V=S5hQ1:Q1:g01VWS5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q2?Q1:fOO2S5jQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fMO2S5kQ2>O4S5lQ2GQ2HO4Q2?Q1:fRO2Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fSO2O2O2S5mQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fNO2S5nQ2>O4Q2NQ2OO4Q2PQ2=Q1:Q2QQ5mQ2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ2?Q1:fPO2S5oQ2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpf>f=f<p,2s0p,2s1Q50f;f:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q1;g01W1S5pQ3]g01XFS5qO1p,1mf0O3Q1;g01YYS5rQ1qp,1mf0O3Q1;g01ZnS5sQ1qf0O2g01\CS5tQ1qf0Q1Ap,3bufO4O2O2O2S5uO2i2S2m'pB012SO2i2T2t6pB012TO2i2U2t5pB012UO2i2V2t4pB012VO2i2W2t3pB012WO2i2X2a7pB012XO2i2Y2a6pB012YO2i2Z2a5pB012ZO2i2[2a4pB012[O2i2\2a3pB012\O2i2]3a2'pB012]O2i2^3a1'pB012^O2i2_2t2pB012_O2i2`2t1pB012`O2i2a2t0pB012afCQ5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q5nQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fLO2S5vQ2>O4S5wQ2GQ2HO4Q2?Q1:fQO2Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fRO2O2O2S5xQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q5lQ2NQ2OO4Q2PQ2=Q1:Q2QQ5xQ2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ5jQ2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfQf=f<p,2s0p,2s1Q50f;f:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_O2pB012`p,2t1Q5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q5kQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fKO2S5yQ2>O4S5zQ2GQ2HO4Q5oQ2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fQO2O2O2S5{Q2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q5wQ2NQ2OO4Q2PQ2=Q1:Q2QQ5{Q2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ5nQ2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfPp,2t1f<p,2s0p,2s1Q50f;f:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^O2pB012_p,2t2Q5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q5vQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fJO2S5|Q2>O4S5}Q2GQ2HO4Q5jQ2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fPO2O2O2S5~Q2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q5zQ2NQ2OO4Q2PQ2=Q1:Q2QQ5~Q2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ5kQ2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfOp,2t1p,2t2p,2s0p,2s1Q50f;f:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]O2pB012^Q1vQ5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q5yQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fIO2S60Q2>O4S61Q2GQ2HO4Q5nQ2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fOO2O2O2S62Q2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q5}Q2NQ2OO4Q2PQ2=Q1:Q2QQ62Q2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ5vQ2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfNp,2t1p,2t2p,2s0p,2s1Q50Q1vf:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\O2pB012]Q4OQ5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q5|Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fHO2S63Q2>O4S64Q2GQ2HO4Q5kQ2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fNO2O2S65O2S66Q2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q61Q2NQ2OO4Q2PQ2=Q1:Q2QQ66Q2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ5yQ2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfMp,2t1p,2t2p,2s0p,2s1Q50Q1vQ65f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[O2pB012\Q4OQ5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q60Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fGO2S67Q2>O4S68Q2GQ2HO4Q5vQ2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fMO2O2S69O2S6:Q2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q64Q2NQ2OO4Q2PQ2=Q1:Q2QQ6:Q2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ5|Q2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfLp,2t1p,2t2p,2s0p,2s1Q50Q1vQ69Q69f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012XO2pB012YO2pB012ZO2pB012[fAQ5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q63Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fFO2S6;Q2>O4S6<Q2GQ2HO4Q5yQ2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fLO2O2S6=O2S6>Q2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q68Q2NQ2OO4Q2PQ2=Q1:Q2QQ6>Q2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ60Q2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfKp,2t1p,2t2p,2s0p,2s1Q50Q1vQ6=Q6=fIf7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012XO2pB012YO2pB012Zf@Q5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q67Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q2?Q1:fEO2S6?Q2>O4S6@Q2GQ2HO4Q5|Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fKO2O2S6AO2S6BQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q6<Q2NQ2OO4Q2PQ2=Q1:Q2QQ6BQ2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ63Q2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfJp,2t1p,2t2p,2s0p,2s1Q50Q1vQ6AQ6AfHfGf6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012XO2pB012Yf?Q5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q6;Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q4dQ2>O4S6CQ2GQ2HO4Q60Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fJO2O2S6DO2S6EQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q6@Q2NQ2OO4Q2PQ2=Q1:Q2QQ6EQ2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ67Q2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfIp,2t1p,2t2p,2s0p,2s1Q50Q1vQ6DQ6DfGfFfEf5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012WO2pB012Xf>Q5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q6?Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q4MQ2>O4S6FQ2GQ2HO4Q63Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fIO2O2S6GO2S6HQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q6CQ2NQ2OO4Q2PQ2=Q1:Q2QQ6HQ2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ6;Q2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfHp,2t1p,2t2p,2s0p,2s1Q50Q1vQ6GQ6GfFfEfDfCp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012VO2pB012Wp,2t3Q5hQ1:Q1:Q5iQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q4dQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q4;Q2>O4S6IQ2GQ2HO4Q67Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fHO2O2S6JO2S6KQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q6FQ2NQ2OO4Q2PQ2=Q1:Q2QQ6KQ2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ6?Q2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfGp,2t1p,2t2p,2s0p,2s1Q50Q1vQ6JQ6JfEfDfCfBp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3f3f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012UO2pB012Vp,2t4Q5hQ1:Q1:Q5iQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q4MQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q2=Q1:Q2>Q4TQ2>O4S6LQ2GQ2HO4Q6;Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fGO2O2S6MO2S6NQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q6IQ2NQ2OO4Q2PQ2=Q1:Q2QQ6NQ2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ4dQ2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfFp,2t1p,2t2p,2s0p,2s1Q50Q1vQ6MQ6MfDfCfBfAp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4f2f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012TO2pB012Up,2t5Q5hQ1:Q1:Q5iQ59Q59Q1;Q1cQ2oQ2<Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2=Q1:Q2@Q4;Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1:Q2=Q1:Q4hQ2GQ2HO4Q6?Q2=Q1:Q2JQ2?Q1:Q1WQ19Q1XQ1?fFO2O2S6OO2S6PQ2LO4O4O4Q1{Q2=Q1:Q2=Q1:Q2=Q1:Q6LQ2NQ2OO4Q2PQ2=Q1:Q2QQ6PQ2RO4O4Q2SQ2=Q1:Q52Q2VQ2=Q1:Q2WQ4MQ2YO4O4O4O4p,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7Q2<Q1tp,2rap,2spp,2gpp,2tpfEp,2t1p,2t2p,2s0p,2s1Q50Q1vQ6OQ6OfCfBfAf@p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5f1OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012SO2pB012Tp,2t6Q5hQ59Q59Q1;Q1cQ2oQ56Q2<Q1tp,2rap,2spp,2gpp,2tpfDp,2t1p,2t2p,2s0p,2s1Q50Q1vQ4eQ4efBfAf@f?p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ4Yp,2raO1p,2fcQ1{f0Q1|Q1qO1O7O3Q5uO2pB012Sp,1mg01]YS6QQ1cQ2oQ5gQ2<Q1tp,2rap,2spp,2gpp,2tpfCp,2t1p,2t2p,2s0p,2s1Q50Q1vQ4OQ4OfAf@f?f>p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ4Yp,2raO1p,2fcQ1{p,1mQ1|Q1qO1O7S6RO3Q1;Q5pQ3]Q5qO1p,1mp,1mO3S6SQ1;Q5rQ1qp,1mp,1mO3S6TQ1;Q5sQ1qp,1mO2S6UQ5tQ1qp,1mQ1Ap,3bufO4S6VO2S6WO2S6XO2Q1gQ2oQ6RO2Q6QQ6SQ6Xp,2MUQ6QQ6TQ6Wp,2WMQ6QQ6UQ6Vp,2MIp,3BUFO4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q1rp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,1Fp,2fcp,2a0p,2a1p,2a2p,3bufp,1mQ5gOHeO4O2OBi2b3sfEpB212bOBpB212bpB2124pB212RpB2124pB2124pB212RpB0124Q1cQ2cQ3AQ2dO3Q3EQ3DQ1UQ10Q3CQ10Q1cQ2cQ3IQ2dO3pB0121f1Q1=f0O6Q1cQ2cQ3JQ2dO3Q3KQ10Q3HQ10Q1cQ2cQ3LQ2dO3pB0121f0Q3GQ3{O6Q1cQ2cQ3|Q2dO3Q10Q10Q1;Q1cQ2cQ3}Q2dO3g01^4S6YQ3~O1pB1000S6ZQ6YQ41O1Q1cQ2cQ42Q2dO3S6[pB1000Q6[Q6YQ44O1pB1000g01^Mf1f0O2f1n2001000000120000000pB0123i2c1xpB012cQ10Q10Q6ZpB1123pB112cQ46Q6YQ47O1g01^ng01`\S6\Q1XQ1?fBO2S6]O1S6^fBfAQ1WQ19Q6]O2f?f>f=f<g01a<Q1cg01agS6_Q6^Q6^O3Q1cQ10g01bFS6`Q1=Q6]O2S6aQ6aO3g01bcQ6_Q10Q1cQ6_O1Q1DQ1cQ10O1Q6_Q6_g01cHQ1cQ10Q1Df1O1Q1Df0O1O3Q1cQ6_f1f0O3g01cef1f0O2O3pB0123pB012cQ6^Q6ag01dHQ10Q6_Q10Q10Q6\Q10f0pB012cQ1DQ10Q6`Q1=f0O2pB012cg01dmQ6]Q6]Q1gQ10Q6]O2O<S6bQ6^Q6aQ6bO<Q3MQ3Ng01eZQ1=Q4<O2g01f<Q1;Q1NQ1=Q4<O2Q1cQ10Q6`Q1=Q4<O2S6cQ4<O3O2Q1;Q1<Q4<Q1=O2Q1cQ10Q6cQ1=O3O2O2Q6`Q1=Q4NO2Q10Q3OQ3PQ3QQ3RQ3UQ3VQ10Q3]Q3WO1Q3^Q3WO1Q3_Q10f1O2Q3aQ10O1Q3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3mQ5aQ3mO4Q3qO7Q3wQ3xpB2126pB2127pB2128pB0129Q10Q1cQ10f0f0O3pB1129f0f4O1pB212?pB212ApB212Bi2d7__sat21pB212di2e3z18pB212ei2f3H18pB212fpB212CO4Q3MQ3NQ3OQ3PQ3QQ3RQ3UQ3Vg01fVQ1OQ1QO2Q6YQ1cQ10Q1QQ1=O3O1Q1cQ10Q1OQ1Cg01g7Q1Qg01gTQ1OQ1QO2O2Q1RO2O3pB1000g01h1Q1OQ1QQ1gg01hXg01i>O2Q1NQ1=Q1QO2eO3Q1Tg01idg01j@Q1OQ1QO2S6deQ6dQ10Q10Q3]Q3WO1Q3^Q3WO1Q3`Q3aQ10O1Q3bQ3cQ10O1Q3dQ3eQ3eQ3fg01k]Q3cQ10O1Q3dQ3eQ3eQ3fQ5bO6Q1zQ3eO1Q3bQ3cQ10O1Q3dQ3eQ3eQ3fQ3gQ3cQ10O1Q3dQ3eQ3eQ3fQ3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3rQ3sQ3mO4Q3qO7S6eQ5cO7Q1zQ3eO1Q3gQ3cQ10O1Q3dQ3eQ3eQ3fQ6eQ3jQ3cQ10O1Q3dQ3eQ3eQ3fQ3kQ10Q3mQ3nQ3tO4Q3qO7O7O8O8Q3wQ3xpB2126pB2127pB2128pB0129pB012:Q10Q10Q5dg01lApB1000Q1;Q1<Q1=f1O2Q5eO2Q1;Q3yQ1Nf2f3O2O2pB1000pB1000pB1129pB112:f0Q1?fJf8fCO4pB212?Q1;Q5fQ1NfIQ1?O2O2ei2g2H1pB212gi2h2H0pB212hpB212RpB212@pB212ApB212BpB212Cf:O;pB2124pB212RpB2124pB2124pB212RpB0124n0112001020101f0O1pB2124pB2120OBOBpB212bi2i2ABpB212ii2j2HNpB012ji2k2HipB012ki2l3x17pB012li2m3x16pB012mi2n3x15pB012ni2o3x14pB012oi2p3x13pB012pi2q2x5pB012qi2r1ipB012ro").
Qed.

  
  Lemma memchr_words : forall (k : nat) (i : Z) (x5 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    evt psegs POST (ST 0x27ae0 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS)
                       (Z_to_bv 64 (c * ONES)) (Z_to_bv 64 7) x17).
  Proof.
    induction k as [k IH] using lt_wf_ind; intros i x5 x17 Hk Hi Hi8 Hal HN; pose proof A_bound as AB.
    pose proof (readable8 i Hi Hi8 Hal HN) as HW.
    pose proof (bytes_at_read psegs m A buf i 8 BUF ltac:(lia) HW) as RD.
    set (chunk := firstn 8 (skipn (Z.to_nat i) buf)) in RD.
    assert (CL : length chunk = 8%nat). { subst chunk. rewrite firstn_length, skipn_length. lia. }
    pose proof (le_val_range _ (bytes_ok_map chunk)) as WR. rewrite length_map, CL in WR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in WR.
    pose proof (le_val_range _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia))) as XR. rewrite !length_map, CL in XR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in XR.
    do 6 zstep.
    rewrite (load8_le_val chunk CL).
    replace (Z.lxor (le_val (map bv_unsigned chunk)) (c * ONES)) with (le_val (map (fun b => Z.lxor b c) (map bv_unsigned chunk))).
    2:{ change ONES with ONES64b. rewrite <- ones_8, <- CL, <- (length_map bv_unsigned). symmetry. apply le_val_xor_bcast; [apply bytes_ok_map| lia]. }
    if_cases K; zify_cond K.
    - 
      clear K. destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read psegs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. if_cases Kb; zify_cond Kb.
      + zstep. zstep. zstep. if_cases Kz; zify_cond Kz; [|exfalso; lia].
        replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (memchr_tail (Z.to_nat (n - (i + 1))) (i + 1)); try lia. eapply NOB_S; eauto; lia.
      + zstep. zstep. rewrite <- (res_found i b ltac:(lia) HN Hn Kb). finish.
    - apply (haszero64_clang _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia)) ltac:(rewrite !length_map; exact CL)) in K.
      rewrite In0_xor in K.
      
      assert (HN8 : NOB (i + 8)).
      { intros j b Hj Hn. destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]. { exact (HN _ _ Hlt Hn). }
        intros Hb. apply K. rewrite <- Hb. apply in_map. subst chunk.
        apply nth_error_In with (n := (j - Z.to_nat i)%nat).
        rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia).
        rewrite nth_error_skipn, <- Hn. f_equal. lia. }
      zstep. zstep. zstep. if_cases K8; zify_cond K8.
      + replace (A + i + 8)%Z with (A + (i + 8))%Z by lia. replace (n - i + -8)%Z with (n - (i + 8))%Z by lia.
        apply (IH (Z.to_nat (n - (i + 8)))); try lia; try exact HN8. all: Z.div_mod_to_equations; lia.
      + replace (A + i + 8)%Z with (A + (i + 8))%Z by lia. replace (n - i + -8)%Z with (n - (i + 8))%Z by lia.
        apply (memchr_tail_entry (i + 8)); try lia; exact HN8.
  Qed.

  
  Lemma memchr_mid : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i -> ((bv_unsigned x14 = 0)%Z <-> i = n) -> (i = n \/ (A + i) mod 8 = 0)%Z ->
    evt psegs POST (ST 0x27ab0 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof.
    ltac2:(KReplay.run1 (kr_t_Str_memset ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000NS11g0011S12g001OS13Q13Q13Q13Q13Q13g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q1;Q1;Q1;Q1;Q1;g002YS1<g0034S1=g003PS1>f6O2Q1=f6g003nS1?Q1:p,2a2O2S1@O2O2g004XS1Af7O1g01l^S1Bg00@\S1CQ10Q1?Q1:f5O2Q1>O3Q1CQ10f8Q1@O3O2g01f<S1DQ1CQ10f9Q1@O3Q1CQ10g00:\S1Eg007hS1FQ1?Q1:p,2a0O2S1Gf9O2g009bS1HQ16O1S1IO2Q1>O3O2g006>Q1<Q1=Q1>Q1GO2S1JQ1<Q1=Q1FQ1Gg008ES1Kg008eS1LQ11Q12Q16O1S1MO1S1Np,3bufO2S1OO1S1PO2g009EQ1HQ13Q14O1O1S1QQ1HQ19O1S1RO2S1SO2S1TQ1<Q1<Q1=Q1>Q1@O2S1Ug00:@S1VQ1@Q1SO2O2Q1<Q1=Q1>Q1EQ1?Q1:p,2a1O2S1WQ1HQ13Q13Q19O1S1XO1S1YO1S1ZO2S1[O2S1\Q1VQ1[Q1ZO2O2S1]O2O2O2g00G1S1^g00HOS1_g00IdS1`p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,1Fp,2fcp,2a0p,2a1p,2a2p,3bufp,1mOGS1ag00KKS1bp,2rap,2spp,2gpp,2tpf:p,2t1p,2t2p,2s0p,2s1g00=6S1cQ1:Q1FQ1Gf;O2O2S1dQ1cQ1:Q1[O2S1eQ1cQ1:g00=\S1fQ1@f;O2O2S1gf9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ1cQ1:Q1HQ13Q13Q13Q13g00>aS1hQ1hQ13Q1hQ13Q1hQ13Q1hQ1hQ1hQ1hQ15O1S1iO1S1jO1O1O1O1S1kO1O1S1lO1O1O1S1mO1S1nO1O1O1O1S1oO2S1pp,2fcg00L^S1qQ1;O1S1rp,1mg00M@S1sQ1_O1g00?FS1tQ12Q18O1S1uQ1HQ1hQ1hQ13Q13Q13Q1hQ1hQ13Q13Q13Q13Q1hQ13Q13Q13Q13Q1hQ1hQ1hQ13Q13Q13Q13Q13Q13Q1hQ14O1O1S1vO1S1wO1O1O1S1xO1O1O1O1O1S1yO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1zg00?iS1{Q1uQ1zO2O3S1|g00\CS1}g00\oS1~Q1tQ12Q1hQ13Q14O1O1S20O1S21Q1HQ13Q1hQ1hQ14O1O1S22O1S23O1S24Q1{Q21Q1HQ1yO1O2O3Q1tQ21Q1>Q1{Q21Q1HQ1xO1O2O3Q1tQ12Q1hQ1vO1S25O1S26Q1HQ13Q13Q13Q23O1O1O1S27O1S28Q1{Q26Q28O2O3S29O4S2:Q1HQ15O1S2;g00OIS2<g00P\S2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;g00QIQ1;O1S2>g00R6S2?Q1;p,2t6O2Q2>O4S2@Q2?Q1;f7O2S2AQ2>O4Q2?Q1;p,2t2O2S2BQ2=Q1;Q2>Q2?Q1;p,2s7O2Q2>O4S2CO4Q2?Q1;p,2gpO2S2DQ2=Q1;Q2=Q1;Q2>Q2?Q1;p,2s3O2Q2>O4Q2?Q1;Q1eO2Q2=Q1;Q2>Q2?Q1;p,3s11O2Q2>O4O4S2EO4Q2?Q1;p,2raO2S2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;f5O2Q2>O4Q2?Q1;p,2s1O2S2GQ2=Q1;Q2>Q2?Q1;p,2s9O2Q2>O4S2HO4Q2?Q1;f:O2S2IQ2=Q1;Q2=Q1;Q2>Q2?Q1;p,2s5O2Q2>O4S2JQ2?Q1;f9O2S2KQ2=Q1;Q2>Q2?Q1;p,2t4O2Q2>O4S2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;f6O2Q2>O4S2MQ2?Q1;p,2s0O2S2NQ2=Q1;Q2>Q2?Q1;p,2s8O2Q2>O4S2OO4Q2?Q1;p,2tpO2S2PQ2=Q1;Q2=Q1;Q2>Q2?Q1;p,2s4O2Q2>O4S2QQ2?Q1;Q1gO2Q2=Q1;Q2>Q2?Q1;p,2t3O2Q2>O4S2RO4O4Q2?Q1;p,2spO2S2SQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;p,2s2O2Q2>O4S2TQ2?Q1;Q1dO2Q2=Q1;Q2>Q2?Q1;p,3s10O2Q2>O4S2UO4Q2?Q1;p,2t1O2S2VQ2=Q1;Q2=Q1;Q2>Q2?Q1;p,2s6O2Q2>O4S2WQ2?Q1;f8O2S2XQ2=Q1;Q2>Q2?Q1;p,2t5O2Q2>O4S2YO4O4O4O4p,1Fg00T<S2ZQ1;g00]aS2[Q1:f8Q1cQ1:Q1>O2S2\O3S2]Q1cQ1:Q1HQ13Q13Q13Q13Q13Q1hQ13Q13Q1hQ1kO1O1O1S2^O1O1O1S2_O1O1O1O1S2`O2S2aQ1cQ1:Q1HQ13Q13Q1hQ1nO1O1O1O1S2bO2S2cn0100000020000S2dp,2fcQ1rp,1mQ1sQ1_O1O7g00A6S2eg00RXS2fQ11Q1uO1S2gO1S2hQ2?Q2gQ1|O2S2iO2Q1CQ2hg00S:S2jQ1_Q1pO2Q2iO3dQ2eQ2Zg00T\S2kO2S2lQ1CQ2Zg00U<S2mQ1|O1Q2kO3dQ2eQ2fg00V<S2ng00V\S2oQ10O2S2pO1S2qQ2?Q2pg00WHS2rQ2oQ10Q2:Q2;O4O2S2sO2Q1CQ2qg00WhS2tQ1|O1Q2sO3dg00^NS2uQ1;g00Z4S2vg00[<S2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q2XQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2MQ2GQ2HO4Q2?Q1;f;O2S2xQ2=Q1;Q2JQ2IQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q2AQ2>O4Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@f<O2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1Gf<O2O2O2Q2UO4Q2VQ2=Q1;Q2WQ2KQ2YO4O4O4O4p,1Ff0p,2fcQ1rp,1mQ1sQ1_O1O7O2i201ypB0120Q2ZQ1;Q2[Q1:f8g00_iS2yO3g00`NS2zQ1:Q1pg00DhS2{Q26Q1:Q29O3O3Q2zQ1:Q1pQ1cQ1:Q2;O2S2|O3n0100000020101Q2dg00a3S2}Q2]Q1oQ2`Q2bQ2;Q26Q29Q2eQ10Q2`O2Q2eQ10Q2bO2O9O4Q2]Q2ZQ2eQ2Zf0O2S2~Q1CQ2ZQ2[Q1:f9Q2\O3f0O3Q2ZQ1CQ2ZQ2[Q1:f;Q2\O3f0O3g00bRS30Q1_Q1aQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q2xQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2KQ2>O4Q2GQ2HO4Q2?Q1;f>O2S31Q2=Q1;Q2JQ2?Q1;f=O2Q2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q2IQ2>O4Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@f?O2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1Gf?O2O2O2Q2UO4Q2VQ2=Q1;Q2WQ2?Q1;f<O2Q2YO4O4O4O4p,1FQ2ZQ1;f1Q2aQ2cn0100000020000p,2fcQ1rp,1mQ1sQ1_O1O7O3i211KpB1121f1Q1CQ2ZQ2[Q1:f:Q2\O3S32g00cdS33O3Q2eQ10Q1>O2Q1CQ10Q1>Q1?Q1:Q2\O2S34O3S35dS36Q35g00;<S37Q10Q34Q10Q1CQ2Zg00dDS38Q1?Q1:f=O2f0O2S39Q33O3i221zpB0122f1Q1>f0O6Q1CQ2ZQ38Q1?Q1:f<O2Q1>O2S3:Q33O3Q10Q10Q1<Q1CQ2ZQ38f1f0O2S3;Q33O3Q1CQ10f2f1O3S3<pB1000S3=Q1CQ10f1f0O3S3>Q1CQ2ZQ38f2f1O2S3?Q33O3S3@pB1000Q3@Q1CQ10f3f2O3S3ApB1000g01>Af1f0O2f1n2001000000120000000i231mpB0123i241npB0124S3BQ10Q10Q3=pB1123pB1124S3Cf0Q1?Q1:f>O2S3DQ1>f1O3S3EQ1CQ10Q3DQ1>O3S3FQ1<Q1CQ10Q1?Q1:f?O2Q1>O3Q1CQ10fCQ1@O3S3GpB1000S3HQ1CQ10fBQ1@O3S3IQ1CQ10Q1?Q1:f@O2Q1>O3S3JpB1000Q3JQ1CQ10fDQ1@O3S3KpB1000f9f1n2001000000120000000Q3Hf0f1O1Q3GQ37Q10Q1@Q10Q1<Q1=Q1>f0O2S3LQ1=f0Q1@O2O2Q1Af1O1Q1BQ1CQ10Q1?Q1:fDO2Q1>O3S3MQ1CQ10f2Q1@O3O2Q1DQ1CQ10f3Q1@O3Q1CQ10Q1EQ1FQ1Gf3O2Q1IO2Q1>O3O2Q30Q1_Q1aQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q2?Q1;fEO2S3NQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fCO2S3OQ2>O4Q2GQ2HO4Q2?Q1;fHO2S3PQ2=Q1;Q2JQ2?Q1;fGO2S3QQ2LO4O4O4S3RQ1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fDO2S3SQ2>O4S3TQ2NQ2OO4S3UQ2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@f4O2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1Gf4O2O2O2Q2UO4Q2VQ2=Q1;Q2WQ2?Q1;fFO2S3VQ2YO4S3WO4O4O4p,1FQ2ap,2fcQ1rp,1mQ1sQ1_O1O7O3i253HalpB1125i263H14pB1126i272HNpB1127i282HipB1128i291ipB0129Q1<Q1UQ1=Q1@Q1@O2O2Q1AQ1@O1Q1BQ1CQ10Q1?Q1:fCO2Q1>O3S3XQ1CQ10Q1@Q1@O3S3YO2Q1DQ3YQ1CQ10Q1EQ1FQ1GQ1@O2S3ZQ1IO2Q1>O3O2Q37Q1;g00;ZS3[Q2yg00>9S3\Q12Q1wO1S3]Q1tQ3]Q1>Q1{Q3]Q1>O2O3S3^O2S3_O2Q1;Q1CQ1;f0Q2\O3i2:1bpB012:S3`Q37Q1;Q1cQ1:Q1FQ1>Q3_O2O2Q3`Q2eQ1;Q2\O2Q1CQ1;Q2\Q2\O3eQ1cQ1:Q1FQ34Q3_O2O2g00B1S3aQ1>Q3_O2O6g00CTS3bg00D<S3cQ2yQ2{Q3]Q1:Q3^O3S3dO3S3eg00ESS3fQ2yQ3]Q3^O3O6Q1CQ1;Q3eQ2\Q1;eO3Q1^Q1_Q1aQ2=Q1;Q3RQ1rQ2=Q1;Q2=Q1;Q3UQ2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@Q1@O2O2S3gO2Q2RO4S3hO4S3iQ2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q3ZO2O2Q2UO4Q2VQ3WO4O4O4p,1FQ2ap,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q1hQ13Q13Q13Q20O1S3jO1S3kO1O1O1O1O1O1O1S3lQ1{Q1uQ3lO2O3S3mg00N]S3nQ3cQ1tQ21Q1HQ3jO1S3oQ1{Q21Q3oO2O3S3pQ1tQ21Q1>Q1{Q21Q1>O2O3Q3^O4S3qQ2;Q2<Q2=Q1;Q3RQ1rQ2=Q1;Q3iQ2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q2\O2S3rQ2UO4S3sQ2VQ3WO4O4O4p,1FQ1cQ1:Q1HQ13Q13Q1hQ2_O1O1O1O1O2S3tp,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ3mO2S3uO2Q1CQ2hQ2jQ1_Q2aO2Q3uO3dQ2lQ1CQ2ZQ2mQ3mO1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q3qQ2;O4O2S3vO2Q1CQ2qQ2tQ3mO1Q3vO3dg00XYS3wQ1;Q1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q3VQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q3TQ2GQ2HO4Q2?Q1;fIO2S3xQ2=Q1;Q2JQ3PQ2LO4O4O4S3yQ1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q3NQ2>O4S3zQ2NQ2OO4S3{Q2PQ3hO4S3|Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;f0O2S3}Q2UO4Q2VQ2=Q1;Q2WQ3QQ2YO4S3~O4O4O4p,1FQ3tp,2fcQ1rp,1mQ1sQ1_O1O7O2i2;1tpB012;Q3eQ2\f0O5Q37Q1;Q3[p,2raQ3_O2Q1;Q1CQ1;g01>aS40Q1:f0g01?FS41Q1:g01?kO2S42O3g01@PS43p,2raO1O3pB012:Q37Q10Q1?Q1:p,2raO2S44Q10Q1CQ1;Q40Q1:Q1cQ1:f0O2S45Q41Q1:Q1cQ1:Q1HQ14O1O2O2S46O3Q43p,2raO1O3pB0122Q37Q1;p,2raQ1;Q1CQ1;Q40Q1:f0Q46O3Q43p,2raO1O3pB012:Q2eQ1;Q43p,2raO1O2Q1CQ1;Q43p,2raO1Q43p,2raO1O3eQ1cQ1:Q44O2g01Agp,2raO1O6Q1FQ44Q1>O2g00APS47Q44O1O6Q2zQ1:p,2raQ3dO3S48g01CFS49p,2raQ3]Q3^O3O6Q1CQ1;Q40Q1:Q48Q42O3S4:Q43p,2raO1Q1;eO3Q1^Q1_Q1aQ2=Q1;Q3yQ1rQ2=Q1;Q3|Q2SQ2=Q1;Q3sQ2VQ3~O4O4O4S4;p,1FQ3tp,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ1hQ13Q13Q1hQ1hQ1YO1O1O1O1O1O1O1O1S4<Q1{Q1uQ4<O2O3S4=g01DeQ1tQ21Q1>Q1{Q21Q1ZO2O3S4>Q1tQ21Q1HQ14O1Q1{Q21Q1HQ14O1O2O3Q3^O3S4?Q2;Q2<Q4;p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ4=O2S4@O2Q1CQ2hQ2jQ1_Q3tO2Q4@O3dQ2lQ1CQ2ZQ2mQ4=O1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q4?Q2;O4O2S4AO2Q1CQ2qQ2tQ4=O1Q4AO3dQ3wQ1;Q1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q3QQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q3zQ2GQ2HO4Q2?Q1;fJO2S4BQ2=Q1;Q2JQ3xQ2LO4O4O4S4CQ1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q3VQ2>O4S4DQ2NQ2OO4Q2PQ3hO4S4EQ2SQ2=Q1;Q3sQ2VQ2=Q1;Q2WQ3PQ2YO4S4FO4S4GO4S4HO4S4Ip,1Ff0p,2fcQ1rp,1mQ1sQ1_O1O7O2pB012;Q4:Q43p,2raO1f0O5Q1CQ10g01EQQ1GQ1[Q1@p,3bufO4S4JQ1>O3g01FmS4KQ2wp-0pB1000Q2wp-0i2<2mspB112<Q1CQ2wp-0pB1000O1S4Lg01GhS4MQ2wp-0Q1CQ2wO1g01HOp-0p-0p-0g01HmS4NO4S4OO4S4PQ30Q1_O1Q4Kg010KS4Qg01IKS4RO1Q2wp-0pB1000Q2wp-0pB112<pB1000S4SQ1CQ4QQ4RO1O1S4TQ4MQ2wp-0pB1000Q2wp-0pB112<Q4LQ4PO4S4UQ30g01JJS4VQ4QQ4RO1Q4SpB1000S4WQ4MQ4QQ4RO1Q4SQ4TQ4UO4S4Xg01K7S4YQ4WQ4Xg01KmS4ZQ4QQ4RO1Q4SQ4UQ4ZQ2wp-0pB1000Q2wp-0pB112<Q4PQ4ZQ2wp-0Q4Og01Ldp-0Q4Ng01MUO3O4O4O4O3Q30O4Q1_g01NFS4[Q4QQ4RO1Q1_O2O8Q1aQ4[Q2wp-0pB1000Q1aO2Q2<Q4Ip,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q2=Q1;Q4CQ1rQ2=Q1;Q4EQ2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q4JO2S4\O2S4]Q2UO4S4^Q2VQ4FO4S4_O4S4`O4S4ap,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7S4bQ4Vg01O2Q21Q1;O2S4cQ4cQ1;Q2gQ2fQ1;O1S4dQ1;Q2fQ1NO1S4epB1000S4fQ4fQ2wi2=2ropB112=S4gpB1123S4hi2>2rvpB112>S4ii2?2fcpB112?S4ji2@2pcpB112@S4ki2A1FpB112AS4li2B1RpB112BS4mQ4MQ4cQ4lQ1Cg01O^Q1;O1S4nO1S4oQ4MQ4cQ4kQ1CQ4cO1Q4MQ1;Q4jQ1CQ1;O1S4pQ4MQ2gQ4iQ1CQ2gO1Q4MQ4dQ4hQ1CQ4dO1S4qQ4MQ4fQ4gQ1CQ4fO1S4rQ4MQ4fQ2wQ4rQ1CQ2wO1O4S4sO4S4tO4S4uO4S4vO4S4wO4S4xO4S4yQ4YQ4mQ4yQ4ZQ4nQ4lQ4xQ4ZQ4cQ4kQ4wQ4ZQ1;Q4jQ4vQ4ZQ2gQ4iQ4uQ4ZQ4dQ4hQ4tQ4ZQ4fQ4gQ4sQ4ZQ4fQ2wQ1CQ2wO1g01PKS4zQ2wO1O4O4O4O4O4O4O4O3Q2<Q4IQ4aQ4KQ4dQ4nQ4ni2C1rpB112CS4{Q4qQ4MQ4nQ4nQ4oQ4oO4S4|Q2=Q1;Q4CO2Q4KQ4nQ4dQ4{pB1000S4}Q4oQ4MQ4dQ4{Q4qQ4|O4S4~Q2=Q1;O1S50Q4VQ4nQ4}pB1000S51Q4MQ4nQ4}Q4oQ4~O4S52Q4YQ51Q52Q4ZQ4nQ4}Q4~Q4ZQ4dQ4{Q4|Q4ZQ4nQ4nQ4oQ4zQ4nO1O4O4S53O4O3Q50O4S54Q4CQ4[Q4nQ4CO2O8Q1rQ4[Q4dQ1rO2S55Q4HQ4`Q4KQ4dQ4{Q4qQ4|Q2=Q1;Q4EO2Q4KQ4nQ4}Q4oQ4~Q50Q54Q4EQ4[Q4nQ4EO2O8Q2SQ4[Q4dQ2SO2Q4GQ4_Q4VQ4nQ4dQ4{i2D1vpB112DS56i2E1lpB112ES57Q4MQ4nQ56Q4oQ4~O4S58Q4YQ57Q58Q4ZQ4nQ56Q4~Q53O4S59O3Q50Q3sQ4^Q4KQ4nQ56Q4oQ4~Q50Q4VQ4nQ56pB1000S5:Q58Q4YQ5:Q58Q59O3Q50O4Q2TQ4[Q4nQ2TO2Q3rQ4]Q4VQ1;Q4di2F1apB112FS5;Q4MQ1;Q4dQ4pQ4qO4S5<Q4YQ5;Q5<Q4ZQ1;Q4dQ4qQ4zQ4dO1O4O3Q2?Q1;O1Q2\Q4\Q4VQ10Q1;pB1122S5=Q4MQ10Q1;Q1CQ10O1Q4pO4S5>Q4YQ5=Q5>Q4ZQ10Q1;Q4pQ4zQ1;O1O4O3Q1cQ1:O1Q1>Q4Jg01Q:Q10Q1CQ10O1g01QeQ10O1Q4JQ1>f0O6O7O7Q2UQ2UQ4[Q4nQ2UO2O>Q2VQ2VQ4[Q4dQ2VO2Q4FQ4FQ4[Q4nQ4FO2O=O;O;p,1Fp,1FQ4[Q4cp,1FO2Q43p,2raO1Q43p,2raO1Q4[Q1;Q43p,2raO1O2p,2fcp,2fcQ4[Q2gp,2fcO2Q1rQ1rQ55p,1mp,1mQ4[Q4fp,1mO2Q1sQ1_O1Q1sQ1_O1Q4[Q4fQ1sQ1_O1O2OIO;i2G5lemmapB012Gg01RTf4O1g01TfQ1_Q1aQ2<Q2=Q1;Q3yQ1rQ2=Q1;Q3|Q2SQ2=Q1;Q4^Q2VQ3~O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7S5?g01V=S5@Q1;Q1;g01VWS5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q2?Q1;fUO2S5BQ2>O4Q2BQ2CO4Q2DQ2EO4S5CQ2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fSO2S5DQ2>O4S5EQ2GQ2HO4S5FQ2?Q1;fXO2S5GQ2=Q1;Q2JQ2?Q1;fWO2S5HQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fTO2S5IQ2>O4Q2NQ2OO4S5JQ2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ2?Q1;fVO2S5KQ2YO4S5LO4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpf>f=f<p,2s0p,2s1Q4\f;f:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q1<g01W1S5Mg00okS5Ng01XFS5OO1p,1mf0O3Q1<g01YYS5PQ1_p,1mf0O3Q1<g01ZnS5QQ1_f0O2g01\CS5RQ1_f0Q1Gp,3bufO4O2O2O2S5SO2i2H2m'pB012HO2i2I2t6pB012IO2i2J2t5pB012JO2i2K2t4pB012KO2i2L2t3pB012LO2i2M2a7pB012MO2i2N2a6pB012NO2i2O2a5pB012OO2i2P2a4pB012PO2i2Q2a3pB012QO2i2R3a2'pB012RO2i2S3a1'pB012SO2i2T2t2pB012TO2i2U2t1pB012UO2i2V2t0pB012VfIQ5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5IQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fRO2S5TQ2>O4S5UQ2GQ2HO4Q5HQ2=Q1;Q2JQ5KQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5EQ2NQ2OO4Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5BQ2YO4O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfWf=f<p,2s0p,2s1Q4\f;f:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MO2pB012NO2pB012OO2pB012PO2pB012QO2pB012RO2pB012SO2pB012TO2pB012Up,2t1Q5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5DQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fQO2S5VQ2>O4S5WQ2GQ2HO4Q5KQ2=Q1;Q2JQ5BQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5UQ2NQ2OO4Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5IQ2YO4O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfVp,2t1f<p,2s0p,2s1Q4\f;f:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MO2pB012NO2pB012OO2pB012PO2pB012QO2pB012RO2pB012SO2pB012Tp,2t2Q5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5TQ2>O4Q2BQ2CO4Q2DQ2EO4S5XQ2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fPO2S5YQ2>O4S5ZQ2GQ2HO4S5[Q5BQ2=Q1;Q2JQ5IQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5WQ2NQ2OO4S5\Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5DQ2YO4S5]O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfUp,2t1p,2t2p,2s0p,2s1Q4\f;f:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MO2pB012NO2pB012OO2pB012PO2pB012QO2pB012RO2pB012SQ1eQ5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5VQ2>O4Q2BQ2CO4Q2DQ2EO4S5^Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fOO2S5_Q2>O4S5`Q2GQ2HO4S5aQ5IQ2=Q1;Q2JQ5DQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5ZQ2NQ2OO4S5bQ2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5TQ2YO4S5cO4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfTp,2t1p,2t2p,2s0p,2s1Q4\Q1ef:f9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MO2pB012NO2pB012OO2pB012PO2pB012QO2pB012RQ3gQ5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5YQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fNO2S5dQ2>O4S5eQ2GQ2HO4Q5DQ2=Q1;Q2JQ5TQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5`Q2NQ2OO4Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5VQ2YO4O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfSp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gf9f8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MO2pB012NO2pB012OO2pB012PO2pB012QfHQ5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5_Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fMO2S5fQ2>O4S5gQ2GQ2HO4Q5TQ2=Q1;Q2JQ5VQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5eQ2NQ2OO4Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5YQ2YO4O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfRp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfQf8f7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MO2pB012NO2pB012OO2pB012PfGQ5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5dQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fLO2S5hQ2>O4S5iQ2GQ2HO4Q5VQ2=Q1;Q2JQ5YQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5gQ2NQ2OO4Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5_Q2YO4O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfQp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfPfOf7f6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MO2pB012NO2pB012OfFQ5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5fQ2>O4Q2BQ2CO4Q2DQ2EO4S5jQ2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fKO2S5kQ2>O4S5lQ2GQ2HO4S5mQ5YQ2=Q1;Q2JQ5_Q2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5iQ2NQ2OO4S5nQ2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5dQ2YO4S5oO4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfPp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfOfNfMf6f5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MO2pB012NfEQ5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5hQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q4BQ2>O4S5pQ2GQ2HO4Q5_Q2=Q1;Q2JQ5dQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5lQ2NQ2OO4Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5fQ2YO4O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfOp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfNfMfLfKf5p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012LO2pB012MfDQ5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q5kQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q3xQ2>O4S5qQ2GQ2HO4Q5dQ2=Q1;Q2JQ5fQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5pQ2NQ2OO4Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5hQ2YO4O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfNp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfMfLfKfJfIp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11f4f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012KO2pB012Lp,2t3Q5@Q1;Q1;Q5AQ1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q4BQ2>O4Q2BQ2CO4Q2DQ2EO4S5rQ2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q3PQ2>O4S5sQ2GQ2HO4S5tQ5fQ2=Q1;Q2JQ5hQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5qQ2NQ2OO4S5uQ2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ5kQ2YO4S5vO4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfMp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfLfKfJfIfHp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3f3f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012JO2pB012Kp,2t4Q5@Q1;Q1;Q5AQ1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q3xQ2>O4Q2BQ2CO4Q2DQ2EO4S5wQ2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q3QQ2>O4S5xQ2GQ2HO4S5yQ5hQ2=Q1;Q2JQ5kQ2LO4O4O4S5zQ1rQ2=Q1;Q2=Q1;Q2=Q1;Q5sQ2NQ2OO4S5{Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ4BQ2YO4S5|O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfLp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfKfJfIfHfGp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4f2f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012IO2pB012Jp,2t5Q5@Q1;Q1;Q5AQ4fQ4fQ1<Q1CQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q3PQ2>O4Q2BQ2CO4Q2DQ2EO4S5}Q2FQ2=Q1;Q2=Q1;Q4DQ2GQ2HO4S5~Q5kQ2=Q1;Q2JQ4BQ2LO4O4O4S60Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q5xQ2NQ2OO4S61Q2PQ3hO4Q2SQ2=Q1;Q4^Q2VQ2=Q1;Q2WQ3xQ2YO4S62O4O4O4p,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7Q2<Q1bp,2rap,2spp,2gpp,2tpfKp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfJfIfHfGfFp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5f1OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012HO2pB012Ip,2t6Q5@Q4fQ4fQ1<Q1CQ2wQ4bQ2<Q1bp,2rap,2spp,2gpp,2tpfJp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfIfHfGfFfEp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ43p,2raO1p,2fcQ1rf0Q1sQ1_O1O7O3Q5SO2pB012Hp,1mg01]YS63Q1CQ2wQ5?Q2<Q1bp,2rap,2spp,2gpp,2tpfIp,2t1p,2t2p,2s0p,2s1Q4\Q1eQ3gfHfGfFfEfDp,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ43p,2raO1p,2fcQ1rp,1mQ1sQ1_O1O7S64O3Q1<Q5MQ5NQ5OO1p,1mp,1mO3S65Q1<Q5PQ1_p,1mp,1mO3S66Q1<Q5QQ1_p,1mO2S67Q5RQ1_p,1mQ1Gp,3bufO4S68O2S69O2S6:O2Q2eQ2wQ64O2Q63Q65Q6:p,2MUQ63Q66Q69p,2WMQ63Q67Q68p,2MIp,3BUFO4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q1`p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,1Fp,2fcp,2a0p,2a1p,2a2p,3bufp,1mQ5?OHeO4O2OBi2W3sfEpB212WOBpB212WpB0125pB0126pB0127pB0128fDf0f=f<f;f:O:pB2121i2X1HpB212XpB2121pB212XpB2121pB212XpB0121Q1CQ2ZQ32Q2kO3Q36Q35Q37Q10Q34Q10Q1CQ2ZQ39Q2kO3pB0122f1Q1>f0O6Q1CQ2ZQ3:Q2kO3Q10Q10Q1<Q1CQ2ZQ3;Q2kO3g01^4S6;Q3<O1pB1000S6<Q6;Q3>O1Q1CQ2ZQ3?Q2kO3S6=pB1000Q6=Q6;Q3AO1pB1000g01^Mf1f0O2f1n2001000000120000000pB0120i2Y1xpB012YS6>Q10Q10Q6<pB1120pB112YS6?Q3EQ6;Q3FO1g01m7fBQ1@O2g01mWS6@Q3IQ6;Q3IO1O2Q6@Q3GQ6;Q3GO1Q1VfDQ1@O2f0Q3Kg01n7S6AQ1VfEQ1@O2f3Q1<Q1CQ10Q1?Q1:fBO2Q1>O3Q1CQ10fFQ1@O3S6BpB1000Q1CQ10fEQ1@O3Q3XpB1000S6CQ6BQ3MpB1000f<f0n2001000000120000000Q6Cf0f1O1pB212XO1O2i2Z1EpB012Zf0O1Q6;Q3KO1g00h9Q1OO1S6DQ1=Q1>Q1PO2S6Eg00h^S6FQ1WQ1ZO2S6GQ1=Q1>Q1WO2Q1=Q1>Q1ZO2Q1\pB1000pB1000S6HQ6FQ1FQ1GfGO2S6IQ1IO2S6JQ1=Q1>Q6IO2Q1=Q1>Q1IO2S6KQ1=Q1>Q1EQ1FQ1GfIO2Q1IO2O2pB1000pB1000S6Lg00iOQ1QQ1RO2S6MQ1VQ1>Q1QO2Q1=Q1>Q1RO2Q1VQ1>Q1SO2pB1000pB1000S6NQ1=Q1>Q1QO2S6Og00j7S6Pg00jSQ1QQ1Rf1O3pB0000i2[2HapB012[S6QQ6OQ6PQ1=Q1>Q1SO2pB1000pB112[S6Rg01fVS6SQ1FQ1GfJO2S6TQ1IO2Q6;Q1CQ10Q1IQ1>O3O1Q1CQ10Q1FQ1GfKO2S6UQ1Fg01g7S6VQ1Ig01gTS6WQ6UQ1IO2O2Q1EQ6UQ1IO2S6XO2O3pB1000g01h1S6YQ6UQ1IQ2eg01hXS6Zg01i>S6[O2S6\Q1VQ1>Q1IO2eO3Q1<Q1=Q1>Q6XO2Q1VQ6XQ1IO2O2g01idS6]g01j@S6^Q1FQ1GfLO2S6_Q1IO2S6`eQ6`Q6SQ1WQ1ZO2Q6;Q1CQ10Q1ZQ1>O3O1Q1CQ10Q1WQ1FQ6VQ1ZQ6WQ1WQ1ZO2O2Q1[O2O3pB1000Q6YQ1WQ1ZQ6\Q1VQ1>Q1ZO2S6aeO3Q1]Q6]Q6^Q1WQ1ZO2S6beQ6bp-0Q10Q10Q10Q5Ng00kWS6cO1Q4QQ6cO1g010kS6dQ10g011IS6eQ10f2O2S6ff1Q6eQ10f3O2S6gO4g012ES6hQ10O1g012cS6ig013GS6jQ10O1g0142S6kg014QS6lQ6lg0151S6mg01k]S6nQ6jQ10O1Q6kQ6lQ6lQ6mg016YS6oQ6jQ10O1Q6kQ6lQ6lQ6mg017=S6pQ10g017hS6qQ10Q14O2S6rg01T?S6sQ6qQ10Q13Q14O1O2S6tO4g01:8S6uO7S6vO6Q1qQ6lO1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6nQ6jQ10O1Q6kQ6lQ6lQ6mQ6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6qQ10Q1hQ14O1O2Q6sg019US6wQ10Q1>O2S6xO4Q6uO7S6yO6Q1qQ6lO1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mg01nVQ6jQ10O1Q6kQ6lQ6lQ6mQ6yQ6vO7Q1qQ6lO1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mg015QS6zQ6jQ10O1Q6kQ6lQ6lQ6mg0165S6{Q6jQ10O1Q6kQ6lQ6lQ6mf5O6S6|Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6rg01:XS6}Q6tO4Q6uO7S6~O7Q1qQ6lO1Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6rg018KS70Q6tO4Q6uO7S71O8O8O8O8g01;bQ6jQ10O1Q6mO2S72g01<Df0f2Q2eQ2ZQ33O2S73Q1CQ2Zg01=6f0f2O2Q33O3dg01=bQ10Q1>f1O3O4S74i2\4__ffpB212\i2]8__varmappB212]i2^5__witpB212^i2_4__x1pB012_i2`4__x2pB012`i2a4__x3pB012ai2b4__p1pB012bp-0Q10Q10Q10Q1CQ10f0f1O3g01lAS75pB1000Q1CQ10f3Q1>O3Q75pB1000Q1BQ1CQ10f4Q1>O3Q1CQ10f2f3O3O2Q1<f6Q1=f3f4O2O2Q1Vf4f5O2pB1000pB1000pB1000pB1000pB112_pB112`pB112apB112bf0Q1=Q1>fQO2Q1?Q1:fNO2Q1@fQf<f?fHfJO8i2c7__arithpB212cQ1VfPQ1@O2ei2d2H4pB212di2e2H3pB212ei2f2H2pB212fi2g2H1pB212gi2h2H0pB212hpB212Xi2i7__sat18pB212ii2j7__sat19pB212ji2k7__sat20pB212ki2l7__sat21pB212li2m4cstrpB212mpB0124f0O1i2n1si2o1en200112n00021112o11124pB212nQ1VfBQ1@O2Q1DQ3GQ1CQ10Q1EQ1FQ1GfCO2Q1IO2Q1>O3Q30Q1_Q1aQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q2?Q1;f@O2Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q31Q2>O4Q2GQ2HO4Q3OQ2=Q1;Q2JQ2?Q1;fBO2S76Q2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;f?O2Q2>O4Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fDO2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1GfDO2S77O2O2Q2UO4Q2VQ2=Q1;Q2WQ2?Q1;fAO2S78Q2YO4O4O4O4p,1FQ2cp,2fcQ1rp,1mQ1sQ1_O1O7O3f9Q3KQ6DQ6EQ6GQ6HQ6MQ6NQ6QQ6Rp-0Q10Q10g00k7S79Q6cg00lCS7:g00loS7;Q10g00mXS7<Q10g00nAS7=g00n`S7>O1O2S7?g01o:S7@Q10g01ocQ10g020DQ14O1O2S7AQ7<Q10Q7>O2S7BO3O3g00o?S7CO2Q5NQ6cO1O3Q4QQ6cO1Q6dQ10Q6ff1g011gS7DQ10O1O4S7EQ6hQ10O1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ71Q1qQ6lO1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6vQ1qQ6lO1Q6{Q6jQ10O1Q6kQ6lQ6lQ6mf4O6S7FO8O8Q72Q74pB212\pB212]pB212^pB012_pB012`pB012bp-0Q10Q10Q1Vf0f1O2S7GQ1CQ10f1f2O3f4pB1000pB1000pB112_pB112`pB112bf0Q30Q1_Q1aQ2<Q2=Q1;Q3yQ1rQ2=Q1;Q2=Q1;Q3{Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fJO2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q6TO2O2Q2UO4Q2VQ3~O4O4O4p,1FQ2cp,2fcQ1rp,1mQ1sQ1_O1O7O3Q1@fJf7f5O5pB212cpB212ipB212jpB212kpB212mpB012Xf0O1Q1CQ10Q1EQ77Q1IO2Q1>O3g020bfEQ6DQ6EQ6GQ6HQ6JQ6LQ6MQ6NQ6QQ6Rp-0Q10Q10Q5NQ6cO1Q4QQ6cO1Q7EQ6hQ10O1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ71Q1qQ6lO1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6zQ6jQ10O1Q6kQ6lQ6lQ6mQ6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6xQ6}Q6rO4Q6uO7S7HQ7FO7Q1qQ6lO1Q6zQ6jQ10O1Q6kQ6lQ6lQ6mQ7HQ71O7O8O8Q72Q74pB212\pB212]pB212^pB012_pB012`pB012bp-0Q10Q10Q7GQ1<Q1=Q1>f1O2S7If3O2Q1<Q1=Q1>f2O2S7JQ1Vf2f3O2O2pB1000pB1000pB112_pB112`pB112bf0Q1=fKQ1@O2Q1@fKf8fDO5pB212cpB212ipB212jpB212kpB212lpB212mf=O3Q5AQ1NQ1NQ1CQ4eg022MS7KQ1Np,3bufg01`\S7LfFO1O3Q2?Q1Nf0O2S7MO3pB012:O2Q5AQ1NQ1NQ1CQ4eQ7KQ1Np,3bufQ7LfGO1O3Q7MO3pB012:Q30Q1_Q1aQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q3OQ2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q78Q2>O4Q2GQ2HO4Q3VQ2=Q1;Q2JQ3NQ2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q76Q2>O4Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fGO2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q6IO2O2Q2UO4Q2VQ2=Q1;Q2WQ3SQ2YO4O4O4O4p,1FQ2cp,2fcQ1rp,1mQ1sQ1_O1O7O3f0Q1NQ1CQ4eQ7KQ1Np,3bufQ7LfIO1O3Q7MO3g022kQ1_p,1mQ1Gp,3buffJf1g024BS7NQ6TO1S7Op,3BUFf0Q6DQ6EQ6GQ6HQ6FQ6_Q1IO2Q1=Q1>Q6_O2Q6KQ1=Q1>Q1EQ1FQ1GfNO2S7PQ1IO2O2pB1000pB1000Q6MQ6NQ6QQ6Rp-0Q10Q5NQ6cO1Q4QQ6cO1Q6eQ10f1O2S7QQ6hQ10O1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6zQ6jQ10O1Q6kQ6lQ6lQ6mQ7HQ6{Q6jQ10O1Q6kQ6lQ6lQ6mf3O6O7Q1qQ6lO1Q7HO8Q72Q74pB212\pB212]pB212^pB012_pB012bS7Rp-0Q10Q1<Q3Lf1O2Q7IpB1000pB112_pB112bS7Sf0Q1=fPQ1@O2fPfIO3pB212cpB212ipB212jpB212kpB212lpB212mQ2eQ1;Q7OO2O;Q1CQ2fQ4QQ1NO1S7TO1S7Ug025RS7VQ1_p,1mQ7OQ7=Q7>O1O4Q2?Q7TQ79Q1Nf1Q5NQ1NO1S7WO3O2O3Q37Q1;Q3[Q1cQ1:Q6UO2S7XQ3_O2Q1;Q1CQ4dQ2fQ7TQ4dQ7VQ1_p,1mf0Q7=Q7>O1O4Q2?Q1;g026WS7YQ1MQ1:g027BS7ZQ1:g027kS7[Q1Mg028IS7\f0O1O4O3S7]O2S7^Q1ri2p2bsn10112Y00021112p00Q2?Q1;Q1cQ1:Q1?Q1Mf3O2O2S7_O2S7`O3pB012:S7aQ37Q1;Q1cQ1:Q1FQ6UQ3_O2O2Q7aQ37Q10Q6UQ10Q1CQ4dQ2fQ7TQ4dQ7VQ1_p,1mQ45Q7=Q7>O1O4Q7^Q1rn10112Y00021112p00Q7`O3pB0122Q37Q7UQ2?Q7TQ79Q1Nf2Q7WO3S7bO2Q7UQ1CQ4dQ2fQ7TQ4df0Q7^Q1rn10112Y00021112p00Q7`O3i2q1opB012qQ37Q1;g029IS7cf2O1Q1;Q1CQ4dQ3}Q7`O3pB012:Q2eQ4dQ2?Q1;Q1cQ1:Q1?Q1Mf2O2O2O2S7dO2Q1CQ4dQ2?Q1;Q7cf2O1O2Q7dO3eQ7YQ1MQ1:Q7ZQ1:Q7[Q1MQ7\Q7bO1O4O3g02:Zf2O1O6Q7VQ1_p,1mQ7XQ7=Q7>O1O4f0O6Q1FQ6UQ1>O2Q47Q6UO1O6Q1cQ1:Q1FQ1?Q1:Q7XO2Q3_O2O2Q3aQ6UQ3_O2O6Q2zQ1:Q7XQ3dO3S7eQ49Q7XQ3]Q3^O3O6Q1CQ4dg02<9S7fQ1_p,1mQ7eQ7=Q7>O1Q7TQ7]pB012pS7gO5S7hQ7dO3eQ1CQ4dQ7hQ7dQ4deO3Q1^Q1_Q1aQ2=Q1;Q60Q1rQ2=Q1;Q2=Q1;Q61Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fLO2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q6_O2S7iO2Q2UO4Q2VQ62O4O4S7jO4p,1FQ2cp,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q13Q13Q13Q1hQ13Q1hQ1hQ13Q13Q13Q1hQ3jO1O1O1O1O1O1O1O1S7kO1O1O1O1O1O1O1O1S7lQ1{Q1uQ7lO2O3S7mg02=XS7ng02>DQ2kQ1tQ21Q1HQ25O1S7oQ1{Q21Q1HQ7kO1O2O3S7pQ3pQ3^O5S7qQ2;Q2<Q2=Q1;Q2=Q1;Q5}Q2FQ2=Q1;Q5~Q5kQ2=Q1;Q2JQ2?Q1;Q1NQ1cQ1:Q1?Q1Mf0O2O2pB012:S7rf3O1S7sO2Q2LO4O4O4Q1rQ7jO4p,1FQ1cQ1:Q1HQ13Q13Q13Q1hQ1mO1S7tO1O1O1O1S7uO2S7vp,2fcQ1rp,1mQ1sQ1_O1O7S7wQ2eQ2hQ2?Q2gQ7mO2S7xO2Q1CQ2hQ2jQ1_Q2cO2Q7xO3dQ2lQ1CQ2ZQ2mQ7mO1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q7qQ2;O4O2S7yO2Q1CQ2qQ2tQ7mO1Q7yO3dg02?0S7zQ1_Q1sQ1_O1p,1mQ2zQ1:Q7iQ3dO3Q7=Q7>O1Q7gQ7sQ1;Q2vQ2ng02@RS7{Q4fO2S7|Q2rQ7{Q4fg02A;S7}g02AdS7~Q21Q1;Q7pf0Q2=Q1;Q5zQ1rQ2=Q1;Q2=Q1;Q5{Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fMO2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1GfMO2O2O2Q2UO4Q2VQ5|O4O4S80O4O5p,1FQ2zQ1:Q2cQ2|O3p,2fcQ1rO5p,1mO4O2pB012YQ2vQ2wQ7wO2S81f0g02BTS82Q81O1O;Q37Q1;Q3[Q7vQ3\Q26Q1tQ26Q1HQ13Q13Q1jO1S83O1O1S84Q1{Q26Q84O2O3S85O2S86O2Q1;Q1CQ2nQ1;Q1;O2S87Q2rQ1;Q1;Q1cQ1:Q1?Q1Mf4O2O2S88Q2ZQ1;Q2[Q1:Q88Q1eO3S89f0Q2zQ1:Q7vQ2|O3S8:n0100000020001O4Q2rQ1;Q1;Q88Q2ZQ1;Q89Q1cQ1:Q1HQ13Q13Q1hQ13Q13Q13Q2^O1O1O1O1O1O1O1S8;O2S8<Q1cQ1:Q1HQ13Q13Q1hQ7tO1O1O1O1O2S8=n0100000020000S8>O4S8?O3pB012:Q37Q1;Q1cQ1:Q1FQ7uQ86O2O2Q1;Q1CQ87Q2rQ1;Q1;Q88Q2ZQ1;Q89f0Q8=n0100000020000O4Q8?O3pB012:Q2eQ87Q2rQ1;Q1;Q7_Q2ZQ1;Q2[Q1:Q7_Q1eO3Q8<Q8=n0100000020000O4S8@O2Q1CQ87Q8@Q8@O3eQ1cQ1:Q1FQ1?Q1:Q7vO2Q86O2O2Q3aQ7uQ86O2O6Q2zQ1:Q7vQ2{Q26Q1:Q85O3O3S8AQ49Q7vQ26Q85O3O6Q1CQ87Q2rQ1;Q1;Q7_Q2ZQ1;Q2[Q1:Q7sQ1eO3Q8AQ8:n0100000020101O4Q8@Q87eO3Q1^Q1_Q1aQ2=Q1;Q2=Q1;Q5wQ2FQ2=Q1;Q5yQ5hQ2=Q1;Q2JQ2?Q1;Q7rf4O1S8BO2Q2LO4O4O4Q1rQ80O4p,1FQ7vp,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q13Q1hQ1hQ13Q13Q1hQ1hQ13Q13Q13Q13Q1hQ13Q1hQ1hQ13Q1hQ1hQ13Q1iO1O1O1S8CO1O1O1O1O1S8DO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S8EQ1{Q1uQ8EO2O3S8FQ1}Q1~Q1tQ21Q7oQ1{Q21Q1HQ8DO1O2O3Q1tQ21Q1HQ1hQ20O1S8GO1S8HQ1{Q21Q1HQ8CO1O2O3Q85O4S8IQ2;Q2<Q2=Q1;Q2=Q1;Q5wQ2FQ2=Q1;Q5yQ5hQ2=Q1;Q2JQ2?Q1;Q88O2Q2LO4O4O4Q1rQ80O4p,1FQ8>p,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ8FO2S8JO2Q1CQ2hQ2jQ1_Q7vO2Q8JO3dQ2lQ1CQ2ZQ2mQ8FO1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q8IQ2;O4O2S8KO2Q1CQ2qQ2tQ8FO1Q8KO3dQ3wQ87Q87Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q5rQ2FQ2=Q1;Q5tQ5fQ2=Q1;Q2JQ2?Q1;g02CnQ1;Q1;f0O3O2Q2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q5uQ2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fNO2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q7PO2O2Q2UO4Q2VQ5vO4O4O4p,1Fg02DKQ1;Q1;f0O3p,2fcQ1rp,1mQ1sQ1_O1O7O2pB012;Q2rQ1;Q1;Q88Q2ZQ1;Q2[Q1:Q8BQ1eO3Q8AQ8:n0100000020101O4Q8?f0O5Q89Q2ZQ2~Q1CQ2ZQ2[Q1:Q1cQ1:Q1?Q1Mf5O2O2Q1eO3f0O3Q2ZQ1CQ2ZQ2[Q1:Q1cQ1:Q1?Q1Mf7O2S8LO2S8MQ1eO3f0O3Q30Q1_Q1aQ2<Q2=Q1;Q2=Q1;Q5jQ2FQ2=Q1;Q5mQ5YQ2=Q1;Q2JQ2?Q1;Q1cQ1:Q1?Q1Mf8O2S8NO2O2Q2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q5nQ2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fQO2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1GfQO2O2O2Q2UO4Q2VQ5oO4O4O4p,1FQ2ZQ1;f1Q8<Q8=n0100000020000p,2fcQ1rp,1mQ1sQ1_O1O7O3i2r2KbpB112rf1Q1CQ2ZQ2[Q1:Q1cQ1:Q1?Q1Mf6O2O2Q1eO3S8OQ33O3g00daS8PQ10Q1?Q1:Q8MO2S8QQ10Q1CQ2ZQ38f0Q1?Q1:Q1eO2S8RO2S8SQ33O3pB0122f0Q8Lg00e=S8TQ8Lg02DhQ1Mf7Q1CQ6ZQ6[g02F?S8UO3S8Vf0Q8VQ8PQ6ZQ6[Q6ZQ6Zp-0f0Q75Q6PQ75i2s1cn0112s0003000000pB012oQ6]Q8Uf0O6Q75Q6AQ75f0O2pB212Xi2t3HeqpB212tpB012Yg02FeQ1MQ1:O2dO3O2S8WO6Q1CQ2ZQ38Q8LQ8RO2S8XQ33O3Q8PQ10Q8RQ10Q1CQ2ZQ38Q1?Q1Mf9O2f0O2S8YQ33O3pB0122f0Q1[Q8TQ1[g02GAS8ZQ1WQ1ZQ6DQ6EQ6GQ6HQ6FQ1FQ1GfSO2S8[Q1IO2Q1=Q1>Q8[O2Q6KQ1=Q1>Q1EQ1FQ1GfUO2S8\Q1IO2O2pB1000pB1000Q6MQ6NQ6QQ6RQ5NQ6cO1Q4QQ6cO1Q7DQ10O1Q6hQ10O1Q6zQ6jQ10O1Q6kQ6lQ6lQ6mQ6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6xQ70Q6wQ10Q1ZO2S8]O4Q6uO7Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q8]Q6}g0192Q10Q6wQ10Q1QO2Q1:O3S8^O4Q6uO7O7Q72Q74pB212\pB212]pB212^Q1<Q6aQ1=Q1ZQ1SO2O2f0pB212cpB212ipB212jS8_pB212kpB212lpB212mO3O2S8`O6Q1CQ2ZQ38Q8NQ1[O2S8aQ33O3Q3BQ3Cf0Q1?Q1Mf:O2S8bQ1[f1O3S8cQ1CQ10Q8bQ1[O3S8dg02H]S8efTfSQ1cQ1:Q1?Q1Mf;O2O2fQfPfOfNQ6DQ6EQ6GQ6HQ6FQ1FQ1GfVO2S8fQ1IO2Q1=Q1>Q8fO2Q6KQ1=Q1>Q1EQ1FQ1GfXO2Q1IO2O2pB1000pB1000Q6MQ6NQ6QQ6RQ10Q10Q5NQ6cO1Q4QQ6cO1Q7EQ6hQ10O1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6zQ6jQ10O1Q6kQ6lQ6lQ6mQ7HQ6~O7S8gQ1qQ6lO1Q8gO8Q72Q74pB212\pB212]pB212^pB012_pB012`S8hQ10Q10Q1<Q3LQ1=f0f1O2S8iO2Q1<Q7IQ1=f1f2O2S8jO2pB1000pB112_pB112`S8kf0Q1@fZfSO3pB212cpB212ipB212jpB212kpB212lpB212mfLO9pB212rpB212XpB212rpB212rpB012rQ1CQ2ZQ8OQ2kO3Q8PQ10Q8QQ10Q1CQ2ZQ8SQ2kO3pB0122f0Q8LQ8WO6Q1CQ2ZQ8XQ2kO3Q8PQ10Q8RQ10Q1CQ2ZQ8YQ2kO3pB0122f0Q1[Q8`O6Q1CQ2ZQ8aQ2kO3Q6>Q6?Q8cQ6;Q8dO1Q37Q1;Q3[Q2yQ3\Q3]Q1tQ3]Q1IQ1{Q3]Q1IO2O3S8lO2S8mO2Q1;Q1CQ1;f0Q1cQ1:Q1IO2S8nO3pB012:S8oQ37Q1;Q1cQ1:Q1FQ1>Q8mO2O2Q8oQ2eQ1;Q8nO2Q1CQ1;Q8nQ8nO3eQ1cQ1:Q1FQ34Q8mO2O2Q3aQ1>Q8mO2O6Q3bQ3cQ2yQ2{Q3]Q1:Q8lO3O3S8pQ3fQ2yQ3]Q8lO3O6Q1CQ1;Q8pQ8nQ1;eO3Q1^Q1_Q1aQ2=Q1;Q2=Q1;Q5^Q2FQ2=Q1;Q5aQ5IQ2=Q1;Q2JQ2?Q1;Q1cQ1:Q1?Q1Mf<O2O2O2Q2LO4O4O4Q1rQ2=Q1;Q2=Q1;Q5bQ2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fUO2O2S8qO2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q8\O2O2Q2UO4Q2VQ5cO4O4S8rO4p,1FQ8=p,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q1hQ13Q13Q1hQ13Q1hQ1hQ13Q13Q13Q13Q1YO1O1O1O1O1O1O1O1S8sO1O1O1O1O1O1O1O1S8tQ1{Q1uQ8tO2O3S8uQ3nQ3cQ1tQ21Q7oQ1{Q21Q1HQ8sO1O2O3Q4>Q8lO4S8vQ2;Q2<Q2=Q1;Q2=Q1;Q5^Q2FQ2=Q1;Q5aQ5IQ2=Q1;Q2JQ2?Q1;Q8nO2Q2LO4S8wO4O4Q1rQ8rO4S8xp,1FQ1cQ1:Q1HQ13Q13Q13Q13Q13Q13Q1hQ1lO1S8yO1S8zO1S8{O1S8|O1O1O1O1S8}O2S8~p,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ8uO2S90O2Q1CQ2hQ2jQ1_Q8=O2Q90O3dQ2lQ1CQ2ZQ2mQ8uO1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q8vQ2;O4O2S91O2Q1CQ2qQ2tQ8uO1Q91O3dQ3wQ1;Q1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q5XQ2FQ2=Q1;Q5[Q5BQ2=Q1;Q2JQ3}Q2LO4S92O4O4Q1rQ2=Q1;Q2=Q1;Q5\Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fVO2O2S93O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q8fO2O2Q2UO4Q2VQ5]O4O4S94O4p,1FQ8~p,2fcQ1rp,1mQ1sQ1_O1O7O2pB012;Q8pQ8nf0O5Q1^Q1_Q1aQ8xp,1FQ8~p,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q13Q1hQ1hQ13Q13Q1hQ13Q13Q13Q1hQ1hQ13Q13Q1hQ1hQ13Q1hQ83O1S95O1O1O1O1O1S96O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S97Q1{Q1uQ97O2O3S98Q1}g02JQQ1tQ21Q1HQ1wO1S99Q1{Q21Q1HQ96O1O2O3Q1tQ21Q7oQ1{Q21Q1HQ95O1O2O3Q1tQ26Q1HQ13Q13Q1hQ16O1O1O1O1S9:Q1{Q26Q9:O2O3S9;O4S9<Q2;Q2<Q8xp,1FQ2ZQ1;g02KCS9=Q1:Q8qQ8nO3S9>Q8<Q1cQ1:Q1HQ13Q13Q1hQ8|O1O1O1O1S9?O2S9@n0100000020000S9Ap,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ98O2S9BO2Q1CQ2hQ2jQ1_Q8~O2Q9BO3dQ2lQ1CQ2ZQ2mQ98O1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q9<Q2;O4O2S9CO2Q1CQ2qQ2tQ98O1Q9CO3dQ2uQ1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q5XQ2FQ2=Q1;Q5[Q5BQ8wO4O4Q1rQ94O4p,1Ff0p,2fcQ1rp,1mQ1sQ1_O1O7O2pB0120Q2ZQ1;Q9>Q2zQ1:Q8~Q2{Q26Q1:Q9;O3O3Q2zQ1:Q8~Q2|O3n0100000020101Q9AQ2}Q9>Q8}Q8;Q9?Q2;Q26Q9;Q2eQ10Q8;O2Q2eQ10Q9?O2O9O4Q9>Q2ZQ2~Q1CQ2ZQ9=Q1:Q93Q8nO3f0O3Q2ZQ1CQ2ZQ9=Q1:Q1cQ1:Q1fQ1@fXO2O2Q8nO3f0O3Q30Q1_Q1aQ2<Q2=Q1;Q2=Q1;Q5CQ2FQ2=Q1;Q5FQ5GQ8wO4O4Q1rQ2=Q1;Q2=Q1;Q5JQ2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fYO2O2S9DO2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1GfYO2O2O2Q2UO4Q2VQ5LO4O4O4p,1FQ2ZQ1;f1Q8<Q9@n0100000020000p,2fcQ1rp,1mQ1sQ1_O1O7O3i2u2K8pB112uf1Q1CQ2ZQ9=Q1:Q1cQ1:Q1fQ1@fWO2O2Q8nO3S9EQ33O3Q2eQ10Q1IO2S9FQ1CQ10Q1IQ1?Q1:Q8nO2S9GO3S9HdS9IQ9HQ37Q10Q9GQ10Q1CQ2Zg02L0S9JQ1?Q1:Q1cQ1:Q1fQ1@fZO2S9KO2O2S9Lf0O2S9MQ33O3pB0122f1Q1If0O6Q1CQ2ZQ9JQ1?Q1:Q9DO2Q1IO2S9NQ33O3Q8PQ10Q9LQ10Q1CQ2ZQ9Jf0Q1IO2S9OQ33O3pB0122f0Q9KQ8TQ9Kg00faS9PQ9KQ6DQ6EQ6GQ6HQ6FQ1FQ1Gf\O2S9QQ1IO2S9RQ1=Q1>Q9QO2Q6KQ1=Q1>Q1EQ1FQ1Gf^O2S9SQ1IO2O2pB1000pB1000S9TQ6MQ6NQ6QQ6Rp-0p-0p-0p-0Q10Q10Q79Q6cQ7:Q7;Q10Q7<Q10Q7=Q7=Q7=Q7>O1O1S9UO1S9VO2Q7;Q10Q7<Q10Q9UO2Q7BO3O3Q7CO2Q5NQ6cO1O3S9WQ4QQ6cO1Q7EQ6hQ10O1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6zQ6jQ10O1Q6kQ6lQ6lQ6mQ7FQ6zQ6jQ10O1Q6kQ6lQ6lQ6mQ6|Q6zQ6jQ10O1Q6kQ6lQ6lQ6mQ6zQ6jQ10O1Q6kQ6lQ6lQ6mQ6{Q6jQ10O1Q6kQ6lQ6lQ6mf6O6Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6rQ70Q8^O4Q6uO7O7Q6{Q6jQ10O1Q6kQ6lQ6lQ6mf7O6O7O7S9XO7Q1qQ6lO1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6zQ6jQ10O1Q6kQ6lQ6lQ6mQ6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6xQ6}Q6tO4Q6uO7Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6tQ6}Q6rO4Q6uO7O7Q1qQ6lO1Q6zQ6jQ10O1Q6kQ6lQ6lQ6mQ6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6xQ6}g01;?S9YQ10Q6rQ6tO3S9ZO4Q6uO7Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q9ZQ70Q8^O4Q6uO7O7O8S9[O8Q72Q74pB212\pB212]pB212^pB012_pB012`pB012bi2v4__p2pB012vi2w4__p3pB012wi2x4__p4pB012xp-0p-0p-0p-0Q10Q10Q1<f2Q1<f3Q1<Q1<f4Q1Vf0Q1SO2O2f5O2O2S9\O2Q1<Q7JQ1=f2f1O2O2Q1<Q1=Q1>Q1ff2f3O2S9]O2Q1VQ9]Q1SO2O2pB1000S9^pB1000pB112_pB112`pB112bpB112vpB112wpB112xf0Q1]Q1UQ1TQ1Jf`Q1@fUfYO8pB212cpB212ipB212jpB212kpB212lpB212mO2O2O6Q1CQ2ZQ9JQ9KQ1IO2S9_Q33O3Q10Q10Q1<Q1CQ2ZQ9Jf1f0O2S9`Q33O3Q1Vf2f1O2pB1000S9aQ1Vf1f0O2Q1CQ2ZQ9Jf2f1O2S9bQ33O3S9cpB1000Q9cQ1Vf3f2O2pB1000g02LMf1f0O2f1n2001000000120000000pB0123pB0124Q10Q10Q9apB1123pB1124f0Q1fQ1@f\O2S9dQ1If1O3S9eQ1VQ9dQ1IO2Q8ef]f\Q8nfZfYfXfWQ6DQ6EQ6GQ6HQ6FQ1FQ1Gf_O2S9fQ1IO2Q1=Q1>Q9fO2Q6KQ1=Q1>Q1EQ1FQ1GfaO2S9gQ1IO2O2pB1000pB1000Q6MQ6NQ6QQ6RQ8hQ8kf0Q1@fcf\O3pB212cpB212ipB212jpB212kpB212lpB212mfUO9pB212upB212XpB212upB212upB212XpB012uQ1CQ2ZQ9EQ2kO3Q9IQ9HQ37Q10Q9GQ10Q1CQ2ZQ9MQ2kO3pB0122f1Q1If0O6Q1CQ2ZQ9NQ2kO3Q8PQ10Q9LQ10Q1CQ2ZQ9OQ2kO3pB0122f0Q9KQ8TQ9KQ9PQ9KQ6DQ6EQ6GQ6HQ9RQ9TQ6MQ6NQ6QQ6Rp-0p-0p-0Q10Q10Q10Q9WQ4QQ6cO1Q6dQ10Q6dQ10Q6gf2Q7DQ10O1O4f1Q7DQ10O1O4Q6hQ10O1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6zQ6jQ10O1Q6kQ6lQ6lQ6mQ6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6xQ6}Q6qQ10Q15O2O4Q6uO7Q9XO7Q1qQ6lO1Q9[O8Q72Q74pB212\pB212]pB212^pB012_pB012`pB012apB012bpB012vpB012wp-0p-0p-0Q10Q10Q10Q1<Q7JQ9\O2Q9^pB1000pB112_pB112`pB112apB112bpB112vpB112wf0Q1]Q1UQ1TQ1Gf`Q1@fUfYO8pB212cpB212ipB212jpB212kpB212lpB212mO2O2O6Q1CQ2ZQ9_Q2kO3Q10Q10Q1<Q1CQ2ZQ9`Q2kO3Q8jpB1000S9hQ8iQ1CQ2ZQ9bQ2kO3S9ipB1000Q9iQ1=f2f3O2pB1000g02Lmf1f0O2f1n2001000000120000000pB0120pB012YQ10Q10Q9hpB1120pB112YQ9eQ1=Q1IQ9dO2Q37Q1;g02MMS9jQ9@g02NjQ3\Q12Q3kO1S9kQ1tQ9kQ1HQ1hQ13Q13Q1hQ13Q1hQ1hQ1hQ1hQ1hQ1hQ1hQ1hQ1hQ1hQ1hQ1hQ22O1S9lO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S9mO1S9nQ1{Q9kQ9nO2O3S9oO2Q99O2S9pO2Q1;Q1CQ1;f0Q1cQ1:Q1HQ13Q13Q1hQ13Q13Q13Q1hQ1hQ13Q1hQ13Q1hQ17O1O1O1O1O1O1O1O1S9qO1O1O1O1O1S9rO2S9sO3pB012:S9tQ37Q1;Q1cQ1:Q1FQ9pQ9?O2O2Q9tQ2eQ1;Q9sO2Q1CQ1;Q9sQ9sO3eQ1cQ1:Q1FQ9pQ1?Q1:Q9@O2O2O2g02OJS9uQ9?Q9pO2O6Q2zQ1:Q9@Q2{Q1uQ1:g02PoQ1uQ9kQ3]Q9oQ1cQ3]Q1>O2O5O3S9vO3S9wg02QWS9xQ9@Q9oO2O6Q1CQ1;Q9wQ9sQ1;eO3Q1^Q1_Q1aQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q2?Q1;fZO2S9yQ2>O4Q2BQ2CO4Q2DQ2EO4S9zQ2FQ2=Q1;Q2=Q1;Q2=Q1;Q2>Q5GQ2>O4Q2GQ2HO4S9{Q2?Q1;f]O2S9|Q8wO4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;fYO2Q2>O4S9}Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@f^O2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q9SO2O2Q2UO4Q2VQ2=Q1;Q2WQ2?Q1;f[O2S9~Q2YO4O4O4S:0O4p,1FQ9@p,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ1hQ13Q1hQ13Q13Q1hQ13Q1hQ1hQ13Q9mO1O1O1S:1O1O1S:2O1O1O1O1O1O1O1O1S:3Q1{Q1uQ:3O2O3S:4g02S4S:5Q1tQ21Q7oQ1{Q21Q1HQ:2O1O2O3Q9oO2S:6Q2;Q2<Q2=Q1;Q2=Q1;Q9zQ2FQ2=Q1;Q9{Q9|Q2=Q1;Q2JQ2?Q1;Q9sO2Q2LO4S:7O4O4Q1rQ:0O4p,1FQ1cQ1:Q1HQ13Q13Q13Q1hQ8{O1S:8O1O1O1O1O2S:9p,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ:4O2S::O2Q1CQ2hQ2jQ1_Q9@O2Q::O3dQ2lQ1CQ2ZQ2mQ:4O1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q:6Q2;O4O2S:;O2Q1CQ2qQ2tQ:4O1Q:;O3dQ3wQ1;Q1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q9~Q2>O4Q2BQ2CO4Q2DQ2EO4S:<Q2FQ2=Q1;Q2=Q1;Q9}Q2GQ2HO4S:=Q2?Q1;f^O2S:>Q92O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q9yQ2>O4S:?Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@f_O2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q9fO2O2Q2UO4Q2VQ2=Q1;Q2WQ2?Q1;f\O2S:@Q2YO4O4O4S:AO4p,1FQ:9p,2fcQ1rp,1mQ1sQ1_O1O7O2pB012;Q9wQ9sf0O5Q37Q1;Q3[Q9sQ3\Q3]Q1tQ3]Q1HQ13Q13Q1hQ13Q1hQ1hQ13Q1hQ8GO1S:BO1S:CO1O1O1O1O1O1S:DO1S:EQ1{Q3]Q:EO2O3S:FO2S:GO2Q1;Q1CQ4dQ2fQ7TQ4dQ7VQ1_p,1mf0Q7=Q7=Q7=Q7=Q7=Q9VO1O1O1O1O1S:HO4Q2?Q1;Q7ZQ1:Q7[Q1:Q7\f0O1O4S:IO2S:JQ1rn10112Y00021012p00S:KQ2?Q1;Q1cQ1:Q1HQ13Q13Q13Q13Q13Q13Q13Q13Q1hQ13Q13Q13Q13Q13Q13Q13Q1hQ13Q13Q13Q13Q13Q13Q13Q1hQ13Q13Q13Q13Q13Q13Q13Q1hQ13Q13Q13Q13Q13Q13Q13Q1hQ13Q13Q13Q13Q13Q13Q13Q1hQ1XO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S:LO1O1S:MO2S:NO2S:OO3pB012:S:PQ37Q1;Q1cQ1:Q1FQ9rQ:GO2O2Q:Pg02S`S:QQ1_p,1mQ1HQ13Q13Q13Q1hQ1hQ1hQ1hQ13Q13Q1hQ1hQ18O1O1O1O1O1O1S:RO1O1O1O1O1O1S:SQ79Q1NQ1tQ1MQ1>Q1{Q1MQ1>O2O3Q79Q1NQ1tQ1MQ1HQ14O1Q1{Q1MQ1HQ14O1O2O3S:TQ79Q1NQ:TQ79Q1NQ:TQ79Q1NQ:TQ79Q1NQ:TQ79Q1NQ:TQ79Q1NQ:TQ7WO3O3O3O3O3O3O3O3S:Up,2MIQ73Q1CQ2Zg02U>S:VQ1_Q:SQ:UO3Q33O3dQ6DQ6EQ6GQ6HQ6FQ1FQ1Gf`O2S:WQ1IO2S:XQ1=Q1>Q:WO2Q6KQ1=Q1>Q1EQ1FQ1GfbO2S:YQ1IO2O2pB1000pB1000S:ZQ6MQ6NQ6QQ6RQ5NQ6cO1Q4QQ6cO1Q7DQ10O1Q6hQ10O1Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6xQ6}Q6wQ10Q:SO2S:[O4Q6uO7Q72Q74pB212\pB212]pB212^Q1=Q1>Q:SO2f0pB212cpB212ipB212jpB212kpB212lpB212mg01a<S:\Q1=Q1FQ:SQ1KQ:HO1S:]O2S:^Q1SO2Q1=Q1FQ:SQ1IO2S:_Q1SO2S:`g01bcS:aQ10Q10Q1=Q10f0pB012YQ1=Q10Q10g02VXQ1=f1f0O2O1pB0120pB012YS:bQ:^Q:_g02W6S:cQ10Q10Q10Q10Q10Q10Q1FQ10f0pB012YQ10f0pB012YQ10f0pB012YQ1FQ10Q10Q2eQ10g02W\Q10Q10g02X?Q1Ff1f0O2O4O2pB0123pB0124S:dQ:SQ:SQ2eQ10Q:SO2Q:]Q1Ig01dHS:eg01agS:fQ10Q10Q10Q1KQ1KQ10f0pB012YQ10f0pB012YQ:fQ2eQ10Q1Kf0O1O2pB012YQ:HQ1IQ9FO<S:gOBQ1SQ1SQ2eQ10Q1SO2S:hO<Q6DQ6EQ6GQ6HQ:XQ:ZQ6MQ6NQ6QQ6RQ5NQ6cO1Q4QQ6cO1Q7DQ10O1Q6hQ10O1Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10g02XcS:iQ10Q:[Q6wQ10Q1IO2S:jO3Q6}Q8^O4Q6uO7Q72Q74pB212\pB212]pB212^Q:`f0pB212cpB212ipB212jpB212kpB212lpB212mO4Q1=Q1FQ:SQ1KQ1LQ1NQ:UO2O1O2Q1SO2eO8g02YFS:kQ1_p,1mQ:SQ79g02Z]S:lg02\3S:mQ:HQ:UO2S:nQ5NQ:lO1O3S:oO4Q37Q7UQ2?Q7Tg02]IS:pQ:nO1O2Q7UQ1CQ4dQ2fQ7TQ4df0Q:JQ1rn10112Y00021012p00S:qQ:OO3pB012qQ37Q1;Q:NQ1;Q1CQ4dQ3}Q:OO3pB012:Q2eQ4dQ:OO2Q1CQ4dQ:OQ:OO3eQ7ZQ1:Q7[Q1:Q7\Q:UO1O4S:rg02^_S:sQ1:Q:rQ:MQ2eQ10Q:MO2Q1CQ10Q1?Q1:Q:rO2Q:MO3dO4O6Q7VQ1_p,1mQ1cQ1:Q:SO2S:tQ:HO4g02`5S:uQ1_p,1mQ:SQ:oQ7>Q:nQ:HQ:tf0Q2eQ2fQ:lO1Q2?Q:lQ:nO2S:vO2Q1CQ2fQ:lO1g02aTS:wQ:oQ7>O2Q:vO3eQ2eQ:fQ:HO2S:xQ1CQ:fQ:Hg02bkS:yQ:nO1O3eQ2eQ1;Q7NQ1FQ:SQ1KQ7>O1O2O1S:zO2Q1CQ1;Q:tQ:zO3eO<O6i2y5ROimgpB212yQ1cQ1:Q1FQ1?Q1:Q9sO2Q:GO2O2Q3aQ9rQ:GO2O6Q2zQ1:Q9sQ2{Q3]Q1:Q:FO3O3S:{Q49Q9sQ3]Q:FO3O6Q1CQ4dQ7fQ1_p,1mQ:{Q:HQ7TQ:IpB012pS:|O5S:}Q:OO3eQ1CQ4dQ:}Q:OQ4deO3Q1^Q1_Q1aQ2=Q1;Q2=Q1;Q:<Q2FQ2=Q1;Q:=Q:>Q:7O4O4Q1rQ:AO4p,1FQ:9p,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q13Q13Q13Q1hQ13Q1hQ1hQ13Q1hQ1hQ13Q1hQ13Q1hQ1hQ13Q:DO1O1O1O1O1S:~O1O1O1O1O1O1O1O1S;0O1O1O1O1O1O1O1O1S;1Q1{Q1uQ;1O2O3S;2Q7ng02d@S;3Q33Q1tQ21Q7oQ1{Q21Q1HQ;0O1O2O3S;4Q1tQ21Q7oQ1{Q21Q1HQ:~O1O2O3Q:FO5S;5Q2;Q2<Q2=Q1;Q2=Q1;Q:<Q2FQ2=Q1;Q:=Q:>Q2=Q1;Q2JQ:OQ2LO4S;6O4O4Q1rQ:AO4p,1FQ1cQ1:Q1HQ13Q13Q1hQ:8O1O1O1O1S;7O2S;8p,2fcQ1rp,1mQ1sQ1_O1O7S;9Q2eQ2hQ2?Q2gQ;2O2S;:O2Q1CQ2hQ2jQ1_Q:9O2Q;:O3dQ2lQ1CQ2ZQ2mQ;2O1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q;5Q2;O4O2S;;O2Q1CQ2qQ2tQ;2O1Q;;O3dQ7zQ1_Q1sQ1_O1p,1mQ:{Q:HQ:|Q:NQ1;Q2vQ7|Q2rQ7{Q4fQ7}Q7~Q21Q1;Q;4f0Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q:@Q2>O4Q2BQ2CO4Q2DQ2EO4S;<Q2FQ2=Q1;Q2=Q1;Q:?Q2GQ2HO4S;=Q2?Q1;f_O2S;>Q:7O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q9~Q2>O4S;?Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@f`O2O2O2Q2RO4O4S;@Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q:WO2O2Q2UO4S;AQ2VQ2=Q1;Q2WQ9|Q2YO4O4O4S;BO4O5p,1FQ2zQ1:Q:9Q2|O3p,2fcQ1rO5p,1mO4O2pB012YQ2vQ2wQ;9O2S;Cf0Q82Q;CO1O;Q37Q1;Q9jQ;8Q9pO2Q1;Q1CQ1;f0Q1cQ1:Q1HQ13Q13Q1hQ1hQ9qO1O1O1O1O1S;DO2S;EO3pB012:S;FQ37Q1;Q1cQ1:Q1FQ9pQ;7O2O2Q;FQ2eQ1;Q;EO2Q1CQ1;Q;EQ;EO3eQ1cQ1:Q1FQ9pQ1?Q1:Q;8O2O2O2Q9uQ;7Q9pO2O6Q2zQ1:Q;8Q9vO3S;GQ9xQ;8Q9oO2O6Q1CQ1;Q;GQ;EQ1;eO3Q1^Q1_Q1aQ2=Q1;Q2=Q1;Q;<Q2FQ2=Q1;Q;=Q;>Q;6O4O4S;HQ1rQ;BO4p,1FQ;8p,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ1hQ13Q1hQ13Q13Q13Q1hQ:1O1O1S;IO1O1O1O1O1O1O1O1S;JQ1{Q1uQ;JO2O3S;KQ:5Q1tQ21Q24Q1{Q21Q1HQ;IO1O2O3Q9oO2S;LQ2;Q2<Q2=Q1;Q;HQ1rQ2=Q1;Q;@Q2SQ2=Q1;Q;AQ2VQ2=Q1;Q2WQ2?Q1;Q;EO2Q2YO4S;MO4O4O4p,1FQ1cQ1:Q1HQ13Q13Q13Q13Q1hQ8zO1S;NO1S;OO1O1O1O1O2S;Pp,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ;KO2S;QO2Q1CQ2hQ2jQ1_Q;8O2Q;QO3dQ2lQ1CQ2ZQ2mQ;KO1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q;LQ2;O4O2S;RO2Q1CQ2qQ2tQ;KO1Q;RO3dQ3wQ1;Q1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q9|Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q;?Q2GQ2HO4Q2?Q1;f`O2Q;6O4O4S;SQ1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q:@Q2>O4S;TQ2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@faO2O2O2Q2RO4O4S;UQ2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q9gO2O2Q2UO4S;VQ2VQ2=Q1;Q2WQ3}Q2YO4O4O4O4p,1FQ;Pp,2fcQ1rp,1mQ1sQ1_O1O7O2pB012;Q;GQ;Ef0O5Q37Q1;Q3[Q;EQ3\Q3]Q1tQ3]Q1HQ13Q13Q1hQ1hQ1hQ13Q:CO1O1O1O1O1O1S;WO1S;XQ1{Q3]Q;XO2O3S;YO2S;ZO2Q1;Q1CQ4dQ:KQ2?Q1;Q1cQ1:Q1HQ13Q13Q13Q13Q13Q13Q13Q1hQ:LO1S;[O1O1O1O1O1O1O1O1S;\O2S;]O2S;^O3pB012:S;_Q37Q1;Q1cQ1:Q1FQ;DQ;ZO2O2Q;_Q:QQ1_p,1mQ1HQ13Q13Q13Q1hQ13Q:RO1O1O1O1O1O1S;`Q79Q1NQ1tQ1MQ1HQ1XO1S;aQ1{Q1MQ;aO2O3S;bQ79Q1NQ;bQ79Q1NQ;bQ79Q1NQ;bQ79Q1NQ;bQ79Q1NQ;bQ79Q1NQ;bQ79Q1NQ;bQ7WO3O3O3O3O3O3O3O3S;cp,2MIQ73Q1CQ2ZQ:VQ1_Q;`Q;cO3Q33O3dQ6DQ6EQ6GQ6HQ6FQ:YQ1IO2S;dQ1=Q1>Q:YO2Q6KQ1=Q1>Q1EQ1FQ1GfdO2S;eQ1IO2O2pB1000pB1000S;fQ6MQ6NQ6QQ6RQ5NQ6cO1Q4QQ6cO1Q7DQ10O1Q6hQ10O1Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6xQ6}Q6wQ10Q;`O2S;gO4Q6uO7Q72Q74pB212\pB212]pB212^Q1=Q1>Q;`O2f0pB212cpB212ipB212jpB212kpB212lpB212mQ:\Q1=Q1FQ;`Q:]O2S;hQ1SO2Q1=Q1FQ;`Q1IO2S;iQ1SO2S;jQ:aQ10Q10Q1=Q10f0pB012YQ1=Q:bQ;hQ;iQ:cQ10Q10Q10Q10Q10Q10Q1FQ10f0pB012YQ10f0pB012YQ10f0pB012YQ1FQ:dQ;`Q;`Q2eQ10Q;`O2Q:]Q1IQ:gOBQ1SQ1SQ:hO<Q6DQ6EQ6GQ6HQ;dQ;fQ6MQ6NQ6QQ6RQ5NQ6cO1Q4QQ6cO1Q7DQ10O1Q6hQ10O1Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q:iQ10Q;gQ:jO3Q6}Q8^O4Q6uO7Q72Q74pB212\pB212]pB212^Q;jf0pB212cpB212ipB212jpB212kpB212lpB212mO4Q1=Q1FQ;`Q1KQ1LQ1NQ;cO2O1O2Q1SO2eO8Q:kQ1_p,1mQ;`Q79Q:lQ:mQ:HQ;cO2S;kQ5NQ:lO1O3S;lO4Q37Q7UQ2?Q7TQ:pQ;kO1O2Q7UQ1CQ4dQ:qQ;^O3pB012qQ37Q1;Q;]Q1;Q1CQ4dQ3}Q;^O3pB012:Q2eQ4dQ;^O2Q1CQ4dQ;^Q;^O3eQ7ZQ1:Q7[Q1:Q7\Q;cO1O4S;mQ:sQ1:Q;mQ;\Q2eQ10Q;\O2Q1CQ10Q1?Q1:Q;mO2Q;\O3dO4O6Q7VQ1_p,1mQ1cQ1:Q;`O2S;nQ:HO4Q:uQ1_p,1mQ;`Q;lQ7>Q;kQ:HQ;nf0Q2eQ2fQ:lO1Q2?Q:lQ;kO2S;oO2Q1CQ2fQ:lO1Q:wQ;lQ7>O2Q;oO3eQ:xQ1CQ:fQ:HQ:yQ;kO1O3eQ2eQ1;Q7NQ1FQ;`Q1KQ7>O1O2O1S;pO2Q1CQ1;Q;nQ;pO3eO<O6pB212yQ1cQ1:Q1FQ1?Q1:Q;EO2Q;ZO2O2Q3aQ;DQ;ZO2O6Q2zQ1:Q;EQ2{Q3]Q1:Q;YO3O3S;qQ49Q;EQ3]Q;YO3O6Q1CQ4dQ7fQ1_p,1mQ;qQ:HQ:|O5S;rQ;^O3eQ1CQ4dQ;rQ;^Q4deO3Q1^Q1_Q1aQ2=Q1;Q;SQ1rQ2=Q1;Q;UQ2SQ2=Q1;Q;VQ2VQ;MO4O4O4p,1FQ;Pp,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q13Q13Q13Q13Q1hQ1hQ1hQ13Q1hQ1hQ13Q13Q1hQ1hQ1hQ13Q;WO1O1O1O1O1S;sO1O1O1O1O1O1O1O1S;tO1O1O1O1O1O1O1O1S;uQ1{Q1uQ;uO2O3S;vQ7nQ;3Q33Q1tQ21Q24Q1{Q21Q1HQ;tO1O2O3S;wQ1tQ21Q24Q1{Q21Q1HQ;sO1O2O3Q;YO5S;xQ2;Q2<Q2=Q1;Q;SQ1rQ2=Q1;Q;UQ2SQ2=Q1;Q;VQ2VQ2=Q1;Q2WQ;^Q2YO4S;yO4O4O4p,1FQ1cQ1:Q1HQ13Q13Q1hQ;OO1O1O1O1O2S;zp,2fcQ1rp,1mQ1sQ1_O1O7S;{Q2eQ2hQ2?Q2gQ;vO2S;|O2Q1CQ2hQ2jQ1_Q;PO2Q;|O3dQ2lQ1CQ2ZQ2mQ;vO1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q;xQ2;O4O2S;}O2Q1CQ2qQ2tQ;vO1Q;}O3dQ7zQ1_Q1sQ1_O1p,1mQ;qQ:HQ:|Q;]Q1;Q2vQ7|Q2rQ7{Q4fQ7}Q7~Q21Q1;Q;wf0Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q:>Q2>O4Q2BQ2CO4Q2DQ2EO4Q2FQ2=Q1;Q2=Q1;Q;TQ2GQ2HO4Q2?Q1;faO2Q;6O4S;~O4S<0Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q9|Q2>O4S<1Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fbO2O2O2Q2RO4O4S<2Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q:YO2O2Q2UO4S<3Q2VQ;MO4O4O4O5p,1FQ2zQ1:Q;PQ2|O3p,2fcQ1rO5p,1mO4O2pB012YQ2vQ2wQ;{O2S<4f0Q82Q<4O1O;Q37Q1;Q3[Q:NQ3\Q3]Q1tQ3]Q1HQ14O1Q1{Q3]Q1HQ14O1O2O3S<5O2S<6O2Q1;Q1CQ1;f0Q1cQ1:Q1HQ;[O1S<7O2S<8O3pB012:S<9Q37Q1;Q1cQ1:Q1FQ:MQ<6O2O2Q<9Q2eQ1;Q<8O2Q1CQ1;Q<8Q<8O3eQ1cQ1:Q1FQ1?Q1:Q:NO2Q<6O2O2Q3aQ:MQ<6O2O6Q3bQ3cQ:NQ2{Q3]Q1:Q<5O3O3S<:Q3fQ:NQ3]Q<5O3O6Q1CQ1;Q<:Q<8Q1;eO3Q1^Q1_Q1aQ2=Q1;Q<0Q1rQ2=Q1;Q<2Q2SQ2=Q1;Q<3Q2VQ;yO4O4S<;O4p,1FQ;zp,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q1hQ13Q13Q1hQ1hQ1hQ1hQ13Q13Q13Q13Q1hQ13Q8GO1O1S<<O1O1O1O1O1O1O1O1S<=O1O1O1O1O1O1O1O1S<>Q1{Q1uQ<>O2O3S<?Q3nQ3cQ1tQ21Q1HQ9lO1S<@Q1{Q21Q1HQ<=O1O2O3Q1tQ21Q7oQ1{Q21Q1HQ<<O1O2O3Q<5O4S<AQ2;Q2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q2?Q1;Q<8O2Q2>O4Q2BQ2CO4Q2DQ2EO4S<BQ2FQ;~O4Q1rQ<;O4p,1FQ1cQ1:Q1HQ13Q13Q13Q1hQ;NO1S<CO1O1O1O1O2S<Dp,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ<?O2S<EO2Q1CQ2hQ2jQ1_Q;zO2Q<EO3dQ2lQ1CQ2ZQ2mQ<?O1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q<AQ2;O4O2S<FO2Q1CQ2qQ2tQ<?O1Q<FO3dQ3wQ1;Q1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q3}Q2>O4Q2BQ2CO4Q2DQ2EO4S<GQ2FQ2=Q1;Q2=Q1;Q<1Q2GQ2HO4Q2?Q1;fbO2Q;6O4S<HO4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q:>Q2>O4S<IQ2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fcO2O2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1GfcO2O2O2Q2UO4Q2VQ;yO4O4S<JO4p,1FQ<Dp,2fcQ1rp,1mQ1sQ1_O1O7O2pB012;Q<:Q<8f0O5Q37Q1;g02dlQ1eQ<8O2Q1;Q1CQ1;f0Q1cQ1:Q6VQ1[Q<7O2O2S<KO3pB012:Q37Q10Q1[Q10Q1CQ1;Q1cQ1:Q6Vf0Q<7O2O2Q<KO3pB0122Q2eQ1;Q<KO2Q8RQ8TQ1[Q8ZQ1WQ1ZQ6DQ6EQ6GQ6HQ6FQ;eQ1IO2Q1=Q1>Q;eO2Q6KQ1=Q1>Q1EQ1FQ1GffO2S<LQ1IO2O2pB1000pB1000Q8_pB212kpB212lpB212mO3O2O6Q1CQ1;Q1cQ1:Q6VQ8RQ<7O2O2Q<KO3eg02fGQ1:g02g1S<MQ1eQ<8O4S<Ng02g]Q1eQ<8O2O6Q1CQ1;Q<NQ<KQ1;eO3Q1^Q1_Q1aQ2=Q1;Q2=Q1;Q<BQ2FQ<HO4Q1rQ<JO4p,1FQ<Dp,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q1hQ1hQ13Q1hQ1hQ1hQ1hQ13Q13Q13Q13Q1hQ1hQ13Q1hQ13Q1hQ:BO1S<OO1O1O1O1O1S<PO1O1O1O1O1O1O1O1S<QO1O1O1O1O1O1O1O1S<RQ1{Q1uQ<RO2O3S<Sg02i8Q<MQ1tQ21Q<@Q1{Q21Q1HQ<QO1O2O3Q1tQ21Q8HQ1{Q21Q1HQ<PO1O2O3Q1tQ21Q<@Q1{Q21Q1HQ<OO1O2O3O4S<TQ2;Q2<Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2@Q2?Q1;Q<KO2Q2>O4Q2BQ2CO4Q2DQ2EO4S<UQ2FQ<HO4Q1rQ<JO4p,1FQ1cQ1:Q1HQ13Q13Q1hQ<CO1O1O1O1O2S<Vp,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ<SO2S<WO2Q1CQ2hQ2jQ1_Q<DO2Q<WO3dQ2lQ1CQ2ZQ2mQ<SO1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q<TQ2;O4O2S<XO2Q1CQ2qQ2tQ<SO1Q<XO3dQ3wQ1;Q1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q<GQ2FQ2=Q1;Q2=Q1;Q<IQ2GQ2HO4Q2?Q1;fcO2Q;6O4S<YO4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q;>Q2>O4S<ZQ2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@fdO2S<[O2O2Q2RO4S<\O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q;eO2O2Q2UO4Q2VQ;yO4S<]O4S<^O4p,1FQ<Vp,2fcQ1rp,1mQ1sQ1_O1O7O2pB012;Q<NQ<Kf0O5Q37Q1;Q3[Q2yQ3\Q3]Q1tQ3]Q1HQ22O1S<_Q1{Q3]Q<_O2O3S<`O2S<aO2Q1;Q1CQ1;f0Q1cQ1:Q<_O2S<bO3pB012:S<cQ37Q1;Q1cQ1:Q1FQ1>Q<aO2O2Q<cQ2eQ1;Q<bO2Q1CQ1;Q<bQ<bO3eQ1cQ1:Q1FQ34Q<aO2O2Q3aQ1>Q<aO2O6Q3bQ3cQ2yQ2{Q3]Q1:Q<`O3O3S<dQ3fQ2yQ3]Q<`O3O6Q1CQ1;Q<dQ<bQ1;eO3Q1^Q1_Q1aQ2=Q1;Q2=Q1;Q<UQ2FQ<YO4S<eQ1rQ<^O4p,1FQ<Vp,2fcQ1rp,1mQ1sQ1_O1Q1tQ1uQ1HQ1hQ1hQ13Q13Q1hQ13Q13Q13Q13Q13Q13Q1hQ13Q13Q13Q13Q27O1S<fO1O1O1O1O1O1O1O1S<gO1O1O1O1O1O1O1O1S<hQ1{Q1uQ<hO2O3S<iQ3nQ3cQ1tQ21Q1HQ17O1Q1{Q21Q1HQ<gO1O2O3Q1tQ21Q1>Q1{Q21Q1HQ<fO1O2O3Q<`O4S<jQ2;Q2<Q2=Q1;Q<eQ1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q2?Q1;Q<bO2Q2>O4Q2NQ2OO4Q2PQ<\O4Q2SQ<]O4O4p,1FQ1cQ1:Q1HQ13Q13Q13Q13Q13Q1hQ8yO1O1O1O1O1O1O1O2S<kp,2fcQ1rp,1mQ1sQ1_O1O7Q2eQ2hQ2?Q2gQ<iO2S<lO2Q1CQ2hQ2jQ1_Q<VO2Q<lO3dQ2lQ1CQ2ZQ2mQ<iO1Q2kO3dQ2eQ2qQ2?Q2pQ2rQ2oQ10Q<jQ2;O4O2S<mO2Q1CQ2qQ2tQ<iO1Q<mO3dQ3wQ1;Q1;Q2vQ2wQ2<Q2=Q1;Q2=Q1;Q<UQ2FQ2=Q1;Q2=Q1;Q<ZQ2GQ2HO4Q2?Q1;fdO2Q;6O4O4Q1rQ2=Q1;Q2=Q1;Q2=Q1;Q2=Q1;Q2>Q3}Q2>O4Q2NQ2OO4Q2PQ2=Q1;Q2QQ2?Q1;Q1cQ1:Q1fQ1@feO2S<nO2O2Q2RO4O4Q2SQ2=Q1;Q2=Q1;Q2TQ2?Q1;Q1cQ1:Q1FQ1GfeO2O2O2Q2UO4Q2VQ;yO4O4O4p,1FQ<kp,2fcQ1rp,1mQ1sQ1_O1O7O2pB012;Q<dQ<bf0O5g02idQ7LQ<[O1S<ofdfcf^Q:\Q1CQ:fQ<oQ<oO3Q1CQ10g01bFS<pQ1>Q<[O2S<qQ<qO3Q:aQ:fQ10Q1CQ:fO1Q1KQ1CQ10O1Q:fQ:fg01cHQ1CQ10Q1Kf1O1Q1Kf0O1O3Q1CQ:ff1f0O3g01cef1f0O2O3pB0120pB012YQ<oQ<qQ:eQ10Q:fQ10Q10Q7LQ10f0pB012YQ1KQ10Q<pQ1>f0O2pB012Yg01dmQ<[Q<[Q2eQ10Q<[O2O<S<rQ<oQ<qQ<rO<Q6DQ6Eg01eZQ1>Q<nO2Q1DQ1<Q1VQ1>Q<nO2Q1CQ10Q<pQ1>Q<nO2S<sQ<nO3O2Q1<Q1=Q<nQ1>O2Q1CQ10Q<sQ1>O3O2O2Q<pQ1>Q1fQ1@ffO2O2Q10Q6GQ6HQ6FQ1FQ1GfhO2S<tQ1IO2Q1=Q1>Q<tO2Q6KQ1=Q1>Q1EQ1FQ1GfjO2Q1IO2S<uO2pB1000pB1000Q6MQ6NQ6QQ6RQ10Q5NQ6cO1Q4QQ6cO1Q7QQ6hQ10O1Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6rQ6sQ6rO4Q6uO7Q72Q74pB212\pB212]pB212^pB012_Q10Q1CQ10f0f0O3pB112_f0f5O1pB212cpB212jpB212kpB212li2z7__sat22pB212zi2{3z18pB212{i2|3H18pB212|pB212mO4Q6DQ6EQ6GQ6HQ6FQ<LQ1IO2S<vQ1=Q1>Q<LO2Q6KQ1=Q1>Q1EQ<tQ1IO2O2pB1000pB1000S<wQ6MQ6NQ6QQ6RQ7RQ7Sf0Q1=fjQ1@O2fjfcO3pB212cpB212ipB212jpB212kpB212lpB212mQ6DQ6EQ6GQ6HQ<vQ<wQ6MQ6NQ6QQ6RQ10Q10Q5NQ6cO1Q4QQ6cO1Q7EQ6hQ10O1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q:jQ6}Q9YQ10Q6tQ6rO3O4Q6uO7Q1qQ6lO1Q6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q:iQ10Q6rQ:jO3Q6}Q6tO4Q6uO7O8Q72Q74pB212\pB212]pB212^pB012_pB012`Q10Q10Q1=Q1IQ1ff1f0O2O2Q1=Q1Ff1Q1IO2f2O2pB1000pB112_pB112`f0Q1@fjf=O3pB212cpB212ipB212jpB212kpB212lpB212mQ6DQ6EQ6GQ6HQ<vQ<wQ6MQ6NQ6QQ6RQ10Q79Q6cQ7:Q7;Q10Q7@Q10Q7AQ7?O3Q7BO3Q7CO2Q5NQ6cO1O3Q4QQ6cO1Q7QQ6hQ10O1Q6iQ6jQ10O1Q6kQ6lQ6lQ6mQ6oQ6jQ10O1Q6kQ6lQ6lQ6mQ6pQ10Q6rQ6sQ6xO4Q6uO7S<xQ1qQ6lO1Q<xO8Q72Q74pB212\pB212]pB212^pB012_Q10Q1CQ10f0Q1>O3Q1CQ10f1Q1>O3pB1000pB112_f0Q<ufUO2pB212cpB212ipB212jpB212kpB212lpB212mf\O9OBpB212WOBpB212WOBpB212WOBpB212WOBpB212WOBpB212WOBpB212WpB212upB212XpB212upB212upB212XpB012un0112:01020101f0O1pB212ui2}2b0pB212}OBOBpB212WpB212rpB212XpB212rpB212rpB012rn0112:01020101f0O1pB212rpB212}OBpB212WOBpB212Wi2~2RDpB212~i302HnpB0130pB012:f1f0O2n200100001012112Y000pB212opB0125f0O1n200100001021100011000i313HinpB2131pB2121pB212XpB2121pB212XpB0121n0112:01020101f0O1pB2121pB212:OBi322ABpB2132pB0125pB0126pB0127pB0128i333x17pB0133i343x16pB0134i353x15pB0135i363x14pB0136i373x13pB0137i382x5pB0138pB0129o").
Qed.

  Lemma b2z_word_zero_iff : forall t, bv_unsigned (Z_to_bv 64 (Z.b2z t)) = 0%Z <-> t = false.
  Proof. intros t. rewrite unsigned_lit by (destruct t; cbn; lia). destruct t; cbn; split; intros; first [congruence | lia]. Qed.

  
  Lemma memchr_head : forall (k : nat) (i : Z) (x5 x13 x14 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i -> ((A + i) mod 8 <> 0)%Z ->
    evt psegs POST (ST 0x27a88 x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 1) x17).
  Proof.
    ltac2:(KReplay.run1 (kr_t_Str_memset ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g01agS10g02kSQ10g0000S11g000NS12g0011S13g001OS14Q14Q14Q14Q14Q14g0024S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q1<Q1<Q1<g00@\S1=Q10g01`\S1>g00=\S1?g003nS1@Q1;p,2a2O2S1Af4O2O1S1Bf5O3g002YS1Cg0034S1Dg003PS1Ef5O2g00:@S1Ff5Q1AO2O2S1Gg004XS1Hf6O1g01^4S1IQ1=Q11g00:\S1Jg007hS1KQ1@Q1;p,2a0O2S1Lf7O2g009bS1MQ17O1S1NO2Q1EO3O1S1Og00bRS1Pg00HOS1Qg00Idp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,1Fp,2fcp,2a0p,2a1p,2a2p,3bufp,1mOGS1Rg00OIS1Sg00KKS1Tp,2rap,2spp,2gpp,2tpf7p,2t1p,2t2p,2s0p,2s1g00=6S1UQ1;Q1KQ1Lf8O2S1VO2Q1UQ1;Q1JQ1@Q1;p,2a1O2S1WQ1MQ14Q14Q1:O1O1S1XO1S1YO2S1ZO2S1[Q1UQ1;Q1?Q1Af8O2O2f6f5Q1UQ1;Q1KQ1VQ1MQ15O1O2O2Q1UQ1;Q1MQ15O1O2S1\f4p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ1UQ1;Q1MQ14Q14Q14g00>aS1]Q14Q14Q14Q1]Q14Q1]Q14Q1]Q1]Q1]Q1]Q16O1S1^O1O1O1O1O1S1_O1O1O1S1`O1S1aO1O1S1bO1O1O1O1S1cO2S1dp,2fcg00L^S1eQ1<O1S1fp,1mg00M@S1gQ1QO1O7O3pB1000pB1000pB1000pB1000i203x17pB1120i213x14pB1121i223x13pB1122i232x5pB1123i241ipB1124S1hi251kpB0125Q11Q1<Q1<Q1<Q1<Q1=Q10Q1Bg00n`S1iO3Q1GQ1Hf6O1Q1Og006>S1jQ1CQ1DQ1EQ1LO2S1kQ1CQ1DQ1KQ1Lg008ES1lg008eQ12Q13Q17O1S1mO1S1np,3bufO2S1oO1S1pO2g009EQ1MQ14Q15O1O1S1qQ1MQ1:O1S1rO2S1sO2S1tQ1CQ1CQ1DQ1EQ1AO2S1uQ1FQ1AQ1sO2O2Q1CQ1DQ1EQ1ZO2S1vQ1FQ1ZQ1YO2O2S1wO2O2S1xO2S1yg02l4S1zQ1=Q10Q1>Q1?Q1Af9O2S1{O1S1|Q1iO3Q1=Q11g01bFS1}Q1EQ1{O2Q1EO3S1~g01bcS20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q10Q10g01cHQ1=Q11Q1lf1O1Q1lf0O1O3Q1=Q10f1f0O3g01cef1f0O2O3i261ypB0126i271xpB0127S21Q1|Q11Q1}Q1Ef0O2pB0127S22Q1{O1g01dHS23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22g01dmS24Q1{Q1{g00A6S25Q11Q1{O2O<Q1iQ1EQ25Q11Q1EO2S26O<f4O4Q1~g00h9S27Q1oO1S28Q1DQ1EQ1pO2S29g01eZS2:Q1EQ1?Q1Af;O2S2;O2g01f<S2<Q1CQ1FQ1EQ2;O2Q1=Q11Q1}Q1EQ2;O2S2=Q2;O3O2Q1CQ1DQ2;Q1EO2Q1=Q11Q2=Q1EO3O2O2Q1}Q1EQ1?Q1Af<O2O2Q11g00h^S2>Q1WQ1YO2S2?Q1DQ1EQ1WO2Q1DQ1EQ1YO2Q1vpB1000pB1000S2@g00iOQ1qQ1rO2S2AQ1FQ1EQ1qO2Q1DQ1EQ1rO2Q1FQ1EQ1sO2S2BpB1000pB1000S2CQ1DQ1EQ1qO2S2Dg00j7S2Eg00jSQ1qQ1rf1O3pB0000i282HapB0128S2FQ2DQ2EQ1DQ1EQ1sO2pB1000pB1128S2Gp-0p-0p-0Q11Q11Q11g00k7S2Hg00kWS2Ig00lCS2Jg00loS2KQ11g00mXS2LQ11Q1iO2S2MQ2KQ11g01o:S2NQ11g01ocQ11g020DS2OQ15O1O2S2PQ2LQ11g00nAS2QQ2QQ1iO1O1S2RO2S2SO3S2TQ2LQ11Q2QQ1iO1O2S2UO3O3g00o?S2VO2g00okS2WQ2IO1O3g010KS2XQ2IO1g010kS2YQ11Q2YQ11g011gS2ZQ11O1f2g011IS2[Q11f3O2S2\O4f1Q2ZQ11O1O4g012ES2]Q11O1g012cS2^g013GS2_Q11O1g0142S2`g014QS2aQ2ag0151S2bg02l[S2cQ2_Q11O1Q2`Q2aQ2aQ2bg015QS2dQ2_Q11O1Q2`Q2aQ2aQ2bg016YS2eQ2_Q11O1Q2`Q2aQ2aQ2bg017=S2fQ11g019US2gQ11Q1EO2S2hg018KS2ig01;?S2jQ11g017hS2kQ11Q14Q15O1O2S2lQ2kQ11Q15O2S2mO3S2nO4g01:8S2oO7Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2kQ11Q14Q1]Q15O1O1S2pO2S2qg01T?S2rQ2nO4Q2oO7O7Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2ng01:XS2sQ2hO4Q2oO7g0165S2tQ2_Q11O1Q2`Q2aQ2aQ2bf5O6S2uO7O7Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2qQ2rQ2hO4Q2oO7Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2tQ2_Q11O1Q2`Q2aQ2aQ2bf6O6S2vQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2mQ2iQ2lO4Q2oO7S2wO7Q1eQ2aO1Q2tQ2_Q11O1Q2`Q2aQ2aQ2bf7O6S2xO8O8O8g01;bQ2_Q11O1Q2bO2S2yg01<Df0f2Q25g00T<S2zg00cdS2{O2Q1=Q2zg01=6f0f2O2Q2{O3dg01=bQ11Q1Ef1O3O4S2|i294__ffpB2129i2:8__varmappB212:i2;5__witpB212;i2<4__x1pB012<i2=4__x2pB012=i2>4__x3pB012>i2?4__p1pB012?i2@4__p2pB012@i2A4__p3pB012Ap-0p-0p-0Q11Q11Q11Q2<Q1CQ1FQ1EQ1?f1f0O2S2}O2Q1=Q11f2Q2}O3O2Q1CQ1DQ2}Q1EO2f3O2O2Q1=Q11f3Q1EO3Q1Cf6Q1Ff2f3O2O2f8pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@pB112Af0Q1PQ1QQ1RQ1SQ1Tp,2rap,2spp,2gpp,2tpf@p,2t1p,2t2p,2s0p,2s1Q1UQ1;Q1KQ1LfAO2S2~O2S30Q1[Q1UQ1;Q1?Q1AfAO2S31O2S32f?f>Q1UQ1;Q1KQ2~Q1MQ15O1O2O2S33Q1\f=p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOS34p,1FQ1dp,2fcQ1fp,1mQ1gQ1QO1O7O3Q1DQ1EfAO2Q1=Q11f4Q1EO3f4Q1AfAf5f7f;O9i2B7__arithpB212Bi2C7__sat19pB212Ci2D7__sat20pB212Di2E7__sat21pB212Ei2F3z18pB212Fi2G3H18pB212Gi2H4cstrpB212Hi2I3Hk0pB212Ii2J2ABpB212Ji2K3HalpB012Ki2L2HNpB012Li2M2HipB012Mi2N2HkpB012NpB0120pB0121pB0122pB0123pB0124Q10Q1hQ11Q1<Q1<Q1<Q1<Q1=Q10Q1BQ2Qf6O1O3Q1GQ1Hf6O1Q1OQ1jQ1yg020bf9f3f2O3g01VWS35Q1nQ1nQ1=g00RXS36Q1nO1S37g022MS38Q1np,3bufQ1>f:O1O3g00R6S39Q1nf0O2S3:O3i2O1bpB012OO2Q35Q1nQ1nQ1=Q37Q38Q1np,3bufQ1>f;O1O3Q3:O3pB012OQ1PQ1QQ1RQ1SQ1Tp,2rap,2spp,2gpp,2tpf:p,2t1p,2t2p,2s0p,2s1Q1UQ1;Q1KQ1Lf;O2S3;O2Q1[Q1UQ1;Q2;O2f9f8Q1UQ1;Q1KQ3;Q1MQ15O1O2O2Q1\f7p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ1dp,2fcQ1fp,1mQ1gQ1QO1O7O3f0Q1nQ1=Q37Q38Q1np,3bufQ1>f=O1O3Q3:O3g02m?Q1np,3bufQ1>f>O1f1f0O5g02nYS3<Q1>f>O1Q1oO2g022kQ1Qp,1mQ1Lp,3buff?f2g024BQ1KQ1Lf?O2O1S3=p,3BUFf1Q1zQ3<Q1>f?O1Q1oO2Q1FQ1}Q1Ef?O2Q1pO2S3>Q20Q10Q11Q3<Q1lQ1Fg02o1S3?Q1>f?O1Q22f?O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24f?f?Q25Q11f?O2O<Q1oQ1pQ25Q11Q1pO2S3@O<f0O4Q3>Q1zQ1=Q10Q1>Q1?Q1Af@O2S3AO1S3BQ2QfBO1O3Q1=Q11Q1}Q1EQ3AO2Q1KQ1lfBO1Q1MQ15O1O2O3S3CQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q3BQ22Q3AO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q3AQ3AQ25Q11Q3AO2O<Q2QfBO1Q11Q1Kf0Q1MQ15O1O2pB0127S3DQ1lfBO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3Dg02oSS3EfBQ1lfBO1Q25Q11Q1lfBO1O2O<O<f;O4Q3CQ27fCO1Q1DQ1EQ1lfCO1O2Q28Q29Q2:Q1EQ1?Q1AfCO2S3FO2Q2<Q1CQ1FQ1EQ3FO2Q1=Q11Q1}Q1EQ3FO2S3GQ3FO3O2Q1CQ1DQ3FQ1EO2Q1=Q11Q3GQ1EO3O2O2Q1}Q1EQ1?Q1AfDO2O2Q11Q2:Q1EfEO2Q2<Q1CQ1FQ1EfEO2Q1=Q11Q1}Q1EfEO2S3HfEO3O2Q1CQ1DfEQ1EO2Q1=Q11Q3HQ1EO3O2O2Q1}Q1EfFO2S3IQ11Q2?Q2@Q2AQ2CQ2FQ2Gp-0Q11Q2WQ2IO1Q2XQ2IO1Q2[Q11f1O2S3JQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ2mO4Q2oO7S3KQ2tQ2_Q11O1Q2`Q2aQ2aQ2bf3O6O7Q1eQ2aO1Q3KO8Q2yQ2|pB2129pB212:pB212;pB012<pB012?S3Lp-0Q11Q1CQ1DQ1Ef0O2S3Mf1O2Q1DQ1Ef1O2S3NpB1000pB112<pB112?S3Of0Q1FfKQ1AO2fKfEO3pB212BpB212DpB212Ei2P7__sat22pB212Pi2Q3z19pB212Qi2R3H19pB212RpB212FpB212Gi2S5cstr0pB212SpB212HpB212Ii2T2H0pB212TQ25Q1<Q3=O2O;Q1=Q36Q2XQ1nO1S3PO1S3Qg025RS3RQ1Qp,1mQ3=Q2QQ1iO1O4Q39Q3PQ2HQ1nf2Q2WQ1nO1S3SO3O2O3g00;<S3TQ1<g00;ZS3UQ1UQ1;Q1KQ1Lf@O2S3VO2S3Wg00>9S3XQ13Q14Q2pO1S3YO1S3Zg00?FS3[Q3ZQ1Eg00?iS3\Q3ZQ1EO2O3S3]O2S3^O2Q1<Q1=Q36Q1<O1S3_Q36Q3PQ3_Q3RQ1Qp,1mf0Q2QQ1iO1O4Q39Q1<g026WS3`Q1mQ1;g027BS3aQ1;g027kS3bQ1mg028IS3cf0O1O4O3S3dO2S3eQ1fi2U2bsn10112700021112U00Q39Q1<Q1UQ1;Q1@Q1mf4O2O2S3fO2S3gO3pB012OS3hQ3TQ1<Q1UQ1;Q1KQ3VQ3^O2O2Q3hQ3TQ11Q3VQ11Q1=Q3_Q36Q3PQ3_Q3RQ1Qp,1mQ1UQ1;f0O2S3iQ2QQ1iO1O4Q3eQ1fn10112700021112U00Q3gO3i2V1zpB012VQ3TQ3QQ39Q3PQ2HQ1nf3Q3SO3S3jO2Q3QQ1=Q3_Q36Q3PQ3_f0Q3eQ1fn10112700021112U00Q3gO3i2W1opB012WQ3TQ1<g029IS3kf3O1Q1<Q1=Q3_Q39Q1<f0O2S3lQ3gO3pB012OQ25Q3_Q39Q1<Q1UQ1;Q1@Q1mf3O2O2O2S3mO2Q1=Q3_Q39Q1<Q3kf3O1O2Q3mO3eQ3`Q1mQ1;Q3aQ1;Q3bQ1mQ3cQ3jO1O4O3g02:Zf3O1O6Q3RQ1Qp,1mQ3WQ2QQ1iO1O4f0O6Q1KQ3VQ1EO2g00APS3nQ3VO1O6Q1UQ1;Q1KQ1@Q1;Q3WO2Q3^O2O2g00B1S3oQ3VQ3^O2O6g00`NS3pQ1;Q3Wg00DhS3qQ3ZQ1;Q3]O3S3rO3S3sg01CFQ3WQ3ZQ3]O3O6Q1=Q3_g02<9Q1Qp,1mQ3sQ2QQ1iO1Q3PQ3dpB012US3tO5S3uQ3mO3eQ1=Q3_Q3uQ3mQ3_eO3g00G1S3vQ1QQ1RQ34p,1FQ1dp,2fcQ1fp,1mQ1gQ1QO1Q3[Q13Q19O1S3wQ1MQ1]Q1]Q14Q14Q14Q14Q14Q14Q1]Q1]Q1]Q14Q14Q14Q1]Q14Q1]Q14Q15O1O1S3xO1S3yO1O1S3zO1O1S3{O1O1O1O1S3|O1O1O1O1O1O1O1O1S3}Q3\Q3wQ3}O2O3S3~g02=Xg02>Dg00T\S40Q3[Q13Q3xO1S41Q1MQ14Q1]Q1]Q15O1O1S42O1S43O1S44Q3\Q41Q1MQ3|O1O2O3S45Q3[Q41Q1MQ3yO1S46Q3\Q41Q46O2O3Q3]O5S47Q1MQ16O1S48Q1Sg00P\S49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<g00QIQ1<O1S4:Q39Q1<p,2t6O2Q4:O4S4;Q39Q1<Q33O2Q4:O4Q39Q1<p,2t2O2S4<Q49Q1<Q4:Q39Q1<p,2s7O2Q4:O4S4=O4Q39Q1<p,2gpO2S4>Q49Q1<Q49Q1<Q4:Q39Q1<p,2s3O2Q4:O4Q39Q1<Q1[O2Q49Q1<Q4:Q39Q1<p,3s11O2Q4:O4O4S4?O4Q39Q1<p,2raO2S4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<f=O2Q4:O4Q39Q1<p,2s1O2S4AQ49Q1<Q4:Q39Q1<p,2s9O2Q4:O4S4BO4Q39Q1<f@O2S4CQ49Q1<Q49Q1<Q4:Q39Q1<p,2s5O2Q4:O4S4DQ39Q1<f?O2S4EQ49Q1<Q4:Q39Q1<p,2t4O2Q4:O4S4FO4O4O4Q1fQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1\O2Q4:O4Q39Q1<p,2s0O2Q49Q1<Q4:Q39Q1<p,2s8O2Q4:O4O4S4GQ39Q1<p,2tpO2S4HQ49Q1<Q49Q1<Q4:Q39Q1<p,2s4O2Q4:O4S4IQ39Q1<Q32O2Q49Q1<Q4:Q39Q1<p,2t3O2Q4:O4S4JO4O4Q39Q1<p,2spO2S4KQ49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<p,2s2O2Q4:O4S4LQ39Q1<Q30O2Q49Q1<Q4:Q39Q1<p,3s10O2Q4:O4S4MO4Q39Q1<p,2t1O2S4NQ49Q1<Q49Q1<Q4:Q39Q1<p,2s6O2Q4:O4S4OQ39Q1<Q1nQ1UQ1;Q1@Q1mf0O2O2pB012OS4Pf4O1S4QO2Q49Q1<Q4:Q39Q1<p,2t5O2Q4:O4S4RO4O4O4O4p,1FQ1UQ1;Q1MQ14Q14Q1]Q1bO1O1O1O1O2S4Sp,2fcQ1fp,1mQ1gQ1QO1O7S4TQ25Q36Q12Q3wO1S4UO1S4VQ39Q4UQ3~O2S4WO2Q1=Q4Vg00S:S4XQ1QQ1dO2Q4WO3dQ25Q2zQ40O2S4YQ1=Q2zg00U<S4ZQ3~O1Q40O3dQ25Q36g00V<S4[g00V\S4\Q11O2S4]O1S4^Q39Q4]g00WHS4_Q4\Q11Q47Q48O4O2S4`O2Q1=Q4^g00WhS4aQ3~O1Q4`O3dg02?0Q1QQ1gQ1QO1p,1mQ3pQ1;Q30Q3rO3Q2QQ1iO1Q3tQ4QQ1<g00Z4S4bQ4[g02@RS4cQ1<Q37pB1000S4dO2Q4_Q4cQ4dg02A;g02AdQ41Q1<Q45f0Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LfBO2S4eQ1MQ15O1O2O2O2Q4:O4Q4<Q4=O4Q4>Q4?O4S4fQ4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<f>O2Q4:O4Q4AQ4BO4S4gQ39Q1<fAO2S4hQ49Q1<Q4DQ4CQ4FO4O4O4S4iQ1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1?Q1AfBO2O2S4jO2S4kQ4JO4O4S4lQ4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q4eO2O2Q4MO4S4mQ4NQ49Q1<Q4OQ4EQ4RO4O4O4O4O5p,1FQ3pQ1;Q1dQ1UQ1;Q48O2S4nO3p,2fcQ1fO5p,1mO4O2pB0127Q4bg00[<S4oQ4TO2S4pf0g02BTQ4pO1O;Q3TQ1<Q3UQ32Q3^O2Q1<Q1=Q4[Q1<Q1<O2S4qQ4_Q1<Q1<f0Q1UQ1;Q1@Q1mf5O2O2S4rO4Q4_Q1<Q1<Q4jQ4rO4S4sO3pB012OS4tQ3TQ1<Q1UQ1;Q1KQ31Q3^O2O2Q4tQ3TQ11Q31Q11Q1=Q4qQ4_Q1<Q1<Q3iQ4rO4Q4sO3pB012VQ25Q4qQ4_Q1<Q1<Q32Q3fO4S4uO2Q1=Q4qQ4uQ4uO3eQ1KQ31Q1EO2Q3nQ31O1O6Q1UQ1;Q1KQ1@Q1;Q32O2Q3^O2O2Q3oQ31Q3^O2O6g00CTS4vg00D<S4wQ32Q3rO3S4xg00ESS4yQ32Q3ZQ3]O3O6Q1=Q4qQ4_Q1<Q1<Q4xQ3fO4Q4uQ4qeO3Q3vQ1QQ1RQ49Q1<Q4iQ1fQ49Q1<Q4lQ4KQ49Q1<Q4mQ4NQ49Q1<Q4OQ39Q1<Q4Pf5O1O2Q4RO4O4O4O4p,1FQ4Sp,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q1]Q14Q14Q1]Q14Q1]Q1]Q14Q14Q14Q14Q3YO1O1O1O1S4zO1O1O1O1S4{O1O1O1O1O1O1O1O1S4|Q3\Q3wQ4|O2O3S4}g00N]S4~Q4wQ3[Q41Q1MQ1]Q2pO1S50O1S51Q3\Q41Q1MQ4{O1O2O3Q3[Q41Q1MQ3YO1S52Q3\Q41Q52O2O3S53Q3]O4S54Q48Q1SQ49Q1<Q49Q1<Q4fQ4@Q49Q1<Q4gQ4hQ49Q1<Q4DQ4kQ4FO4O4O4Q1fQ49Q1<Q4lQ4KQ49Q1<Q4mQ4NQ49Q1<Q4OQ39Q1<Q4rO2Q4RO4O4O4O4S55p,1FQ1UQ1;Q1MQ14Q14Q14Q14Q1]Q1aO1S56O1S57O1O1O1O1S58O2S59p,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ4}O2S5:O2Q1=Q4VQ4XQ1QQ4SO2Q5:O3dQ4YQ1=Q2zQ4ZQ4}O1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q54Q48O4O2S5;O2Q1=Q4^Q4aQ4}O1Q5;O3dg00XYS5<Q4qQ4qQ4bQ4oQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LfCO2S5=Q1MQ15O1O2O2O2Q4:O4Q4<Q4=O4Q4>Q4?O4S5>Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q4EQ4:O4Q4AQ4BO4S5?Q39Q1<fBO2S5@Q49Q1<Q4DQ39Q1<g02CnQ1<Q1<f0O3O2Q4FO4O4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q3FO2O2S5AQ4JO4O4S5BQ4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q5=O2O2Q4MO4S5CQ4NQ49Q1<Q4OQ39Q1<g02DKQ1<Q1<f0O3O2Q4RO4O4O4O4p,1FQ59p,2fcQ1fp,1mQ1gQ1QO1O7O2i2X1tpB012XQ4_Q1<Q1<Q4vQ4wQ4jQ3rO3Q4rO4Q4sf0O5Q3vQ1QQ1RQ55p,1FQ59p,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q14Q1]Q1]Q14Q14Q1]Q1]Q1]Q14Q14Q14Q14Q1]Q1]Q1]Q14Q1]Q1]Q14Q50O1O1O1S5DO1O1O1O1O1S5EO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5FQ3\Q3wQ5FO2O3S5Gg00\CS5Hg00\oS5IQ3[Q41Q44Q3\Q41Q1MQ5EO1O2O3Q3[Q41Q1MQ1]Q3xO1S5JO1Q3\Q41Q1MQ5DO1O2O3Q3[Q13Q50O1S5KQ1MQ14Q14Q1]Q1]Q42O1S5LO1S5MO1O1O1S5NQ3\Q5KQ5NO2O3S5OO4S5PQ48Q1SQ55p,1FQ2zQ1<g00]aS5QQ1;Q4rQ1[O3S5RQ1UQ1;Q1MQ14Q14Q1]Q1]Q14Q14Q14Q14Q1]Q1_O1O1O1O1O1O1O1O1O1O1S5SO2S5TQ1UQ1;Q1MQ14Q14Q1]Q57O1O1O1O1S5UO2S5Vn0100000020000S5Wp,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ5GO2S5XO2Q1=Q4VQ4XQ1QQ59O2Q5XO3dQ4YQ1=Q2zQ4ZQ5GO1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q5PQ48O4O2S5YO2Q1=Q4^Q4aQ5GO1Q5YO3dg00^NS5ZQ1<Q4bQ4oQ1SQ49Q1<Q49Q1<Q5>Q4@Q49Q1<Q5?Q5@Q49Q1<Q4DQ5AQ4FO4O4O4Q1fQ49Q1<Q5BQ4KQ49Q1<Q5CQ4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q1@Q1mf6O2O2S5[O2Q4RO4O4O4O4p,1Ff0p,2fcQ1fp,1mQ1gQ1QO1O7O2pB0126Q2zQ1<Q5RQ3pQ1;Q59Q3qQ5KQ1;Q5OO3O3Q3pQ1;Q59Q4nO3n0100000020101Q5Wg00a3S5\Q5RQ58Q5SQ5UQ48Q5KQ5OQ25Q11Q5SO2Q25Q11Q5UO2O9O4Q5RQ2zQ25Q2zf0O2S5]Q1=Q2zQ5QQ1;Q5[Q1[O3f0O3Q2zQ1=Q2zQ5QQ1;Q1UQ1;Q1@Q1mf8O2S5^O2S5_Q1[O3f0O3Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LfFO2S5`Q1MQ15O1O2O2O2Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q5@Q4:O4Q4AQ4BO4Q39Q1<fEO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q1?Q1AfFO2O2O2S5aQ4FO4O4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ5aQ4JO4O4Q4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q5`O2O2Q4MO4Q4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q1@Q1mf9O2S5bO2O2Q4RO4O4O4O4p,1FQ2zQ1<f1Q5TQ5Vn0100000020000p,2fcQ1fp,1mQ1gQ1QO1O7O3i2Y2KbpB112Yf1Q1=Q2zQ5QQ1;Q1UQ1;Q1@Q1mf7O2O2Q1[O3S5cQ2{O3g00daS5dQ11Q1@Q1;Q5_O2S5eQ11Q1=Q2zg00dDS5ff0Q1@Q1;Q1[O2S5gO2S5hQ2{O3pB012Vf0Q5^g00e=S5iQ5^g02DhQ1mf8Q1=g01hXS5jg01i>S5kg02F?S5lO3S5mf0Q5mQ5dQ5jQ5kQ5jQ5jp-0f0g01lAS5nQ2EQ5ni2Z1cn0112Z0003000000i2[1epB012[g01idS5oQ5lf0O6Q5ng01n7Q5nf0O2pB212Ti2\3HeqpB212\pB0127g02FeQ1mQ1;O2dO3O2S5pO6Q1=Q2zQ5fQ5^Q5gO2S5qQ2{O3Q5dQ11Q5gQ11Q1=Q2zQ5fQ1@Q1mf:O2f0O2S5rQ2{O3pB012Vf0Q1ZQ5iQ1Zg02GAQ1WQ1YQ1zQ3<Q1>fFO1Q1oO2Q1FQ3IQ1pO2S5sQ20Q10Q11Q3<Q1lQ1FQ3?Q1>fFO1Q22fFO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fFfFQ25Q11fFO2O<Q1oQ1pQ3@O<f7O4Q5sQ1zQ1=Q10Q1>Q1?Q1AfGO2S5tO1S5uQ2QfIO1O3Q1=Q11Q1}Q1EQ5tO2Q1KQ1lfIO1Q1MQ15O1O2O3S5vQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q5uQ22Q5tO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q5tQ5tQ25Q11Q5tO2O<Q2QfIO1Q3DQ1lfIO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfIQ1lfIO1Q25Q11Q1lfIO1O2O<O<fBO4Q5vQ27fJO1Q1DQ1EQ1lfJO1O2Q28Q29Q2:Q1EQ1?Q1AfJO2S5wO2Q2<Q1CQ1FQ1EQ5wO2Q1=Q11Q1}Q1EQ5wO2S5xQ5wO3O2Q1CQ1DQ5wQ1EO2Q1=Q11Q5xQ1EO3O2O2Q1}Q1EQ1?Q1AfKO2S5yO2Q11Q2:Q1EfLO2Q2<Q1CQ1FQ1EfLO2Q1=Q11Q1}Q1EfLO2S5zfLO3O2Q1CQ1DfLQ1EO2Q1=Q11Q5zQ1EO3O2O2Q1}Q1EfMO2S5{Q11Q2?Q2@Q2AQ2CQ2FQ2GQ2WQ2IO1Q2XQ2IO1Q2ZQ11O1Q2]Q11O1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2iQ2gQ11Q1YO2S5|O4Q2oO7Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q5|Q2sg0192Q11Q2gQ11Q1qO2S5}Q1;O3S5~O4Q2oO7O7Q2yQ2|pB2129pB212:pB212;Q1CQ1FQ1EQ1YO2S60Q1DQ1YQ1sO2O2f0pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO3O2S61O6Q1=Q2zQ5fQ5bQ1ZO2S62Q2{O3Q11Q11Q1CQ1=Q2zQ5ff1f0O2S63Q2{O3Q1=Q11f2f1O3S64pB1000S65Q1=Q11f1f0O3S66Q1=Q2zQ5ff2f1O2S67Q2{O3S68pB1000Q68Q1=Q11f3f2O3S69pB1000g01>Af1f0O2f1n2001000000120000000i2]1mpB012]i2^1npB012^S6:Q11Q11Q65pB112]pB112^S6;f0Q1@Q1mf;O2S6<Q1Zf1O3S6=Q1=Q11Q6<Q1ZO3S6>g01^nQ1>Q1?Q1AfIO2S6?O1S6@fIfHQ1UQ1;Q6?O2Q1UQ1;Q1@Q1mf<O2O2Q1UQ1;Q1KQ1KQ1LfIO2Q1MQ15O1O2O2Q1\fEg01a<S6AQ1=Q10Q6@Q6@O3Q1=Q11Q1}Q1EQ6?O2S6BQ6BO3Q20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q6@Q6BQ23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q6?Q6?Q25Q11Q6?O2O<S6CQ6@Q6BQ6CO<Q1zQ3<Q1>fIO1Q1oO2Q1FQ1}Q1EfIO2Q1pO2S6DQ20Q10Q11Q3<Q1lQ1FQ3?Q1>fIO1Q22fIO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fIfIQ25Q11fIO2O<Q1oQ1pQ3@O<f:O4S6EQ6DQ1zQ1=Q10Q1>Q5wO1S6FQ2QfLO1O3Q1=Q11Q5xQ1KQ1lfLO1Q1MQ15O1O2O3S6GQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q6FQ22Q5wO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q5wQ5wQ25Q11Q5wO2O<Q2QfLO1Q3DQ1lfLO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfLQ1lfLO1Q25Q11Q1lfLO1O2O<O<fEO4S6HQ6GQ27fMO1Q1DQ1EQ1lfMO1O2S6IQ28Q29Q2:Q1EQ1?Q1AfMO2S6JO2S6KQ2<Q1CQ1FQ1EQ6JO2Q1=Q11Q1}Q1EQ6JO2S6LQ6JO3O2Q1CQ1DQ6JQ1EO2Q1=Q11Q6LQ1EO3O2O2S6MQ1}Q1EQ1?Q1AfNO2S6NO2S6OQ11Q2:Q1EfOO2S6PQ2<Q1CQ1FQ1EfOO2Q1=Q11Q1}Q1EfOO2S6QfOO3O2Q1CQ1DfOQ1EO2Q1=Q11Q6QQ1EO3O2O2S6RQ1}Q1EfPO2S6SQ11Q2?Q2@Q2AQ2CQ2FQ2GQ11Q2WQ2IO1Q2XQ2IO1Q3JQ2]Q11O1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2mQ2rQ2mO4Q2oO7Q2yQ2|pB2129pB212:pB212;pB012<Q11Q1=Q11f0f0O3pB112<f0f6O1pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO4Q6EQ6DQ6HQ6GQ27fMO1Q6IQ28Q29Q6KQ6MQ6OQ11Q6PQ6RQ6SQ11Q2?Q2@Q2AQ2CQ2FQ2GQ11Q11Q2WQ2IO1Q2XQ2IO1Q2YQ11Q2[Q11f2O2S6Tf1Q2ZQ11O1O4S6UQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ3KQ2wO7S6VQ1eQ2aO1Q6VO8Q2yQ2|pB2129pB212:pB212;pB012<pB012=Q11Q11Q1CQ3MQ1Ff0f1O2O2S6WQ1CQ3NQ1Ff1f2O2S6XO2S6YpB1000pB112<pB112=f0Q1AfUfOO3pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TfBO;pB212YpB212TpB212YpB212YpB012YQ1=Q2zQ5cQ40O3Q5dQ11Q5eQ11Q1=Q2zQ5hQ40O3pB012Vf0Q5^Q5pO6Q1=Q2zQ5qQ40O3Q5dQ11Q5gQ11Q1=Q2zQ5rQ40O3pB012Vf0Q1ZQ61O6Q1=Q2zQ62Q40O3Q11Q11Q1CQ1=Q2zQ63Q40O3Q1IQ64O1pB1000S6ZQ1IQ66O1Q1=Q2zQ67Q40O3S6[pB1000Q6[Q1IQ69O1pB1000g01^Mf1f0O2f1n2001000000120000000pB0126pB0127S6\Q11Q11Q6ZpB1126pB1127S6]Q6=Q1IQ6>O1g0307fIf<Q6EQ6DQ6HQ6GQ27fMO1Q6IQ28Q29Q6KQ6MQ6OQ11Q6PQ6RQ6SQ11Q2?Q2@Q2AQ2CQ2FQ2GQ3LQ3Of0Q1FfUQ1AO2fUfOO3pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TfBf;f0O6Q1HQ1KfIQ1MQ15O1O2O1Q3TQ1<Q3UQ1UQ1;Q1KQ1LfJO2S6^O2S6_Q3XQ3ZQ3[Q3ZQ1MQ15O1Q3\Q3ZQ1MQ15O1O2O3S6`O2S6aO2Q1<Q1=Q1<f0Q1UQ1;Q1KQ1KQ1LfKO2S6bQ1MQ15O1O2O2S6cO3pB012OS6dQ3TQ1<Q1UQ1;Q1KQ6^Q6aO2O2Q6dQ25Q1<Q1UQ1;Q1KQ6^Q1MQ15O1O2O2S6eO2Q1=Q1<Q6eQ6eO3eQ1UQ1;Q1KQ1@Q1;Q6_O2Q6aO2O2Q3oQ6^Q6aO2O6Q4vQ4wQ6_Q3qQ3ZQ1;Q6`O3S6fO3S6gQ4yQ6_Q3ZQ6`O3O6Q1=Q1<Q6gQ6eQ1<eO3Q3vQ1QQ1RQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q6cO2S6hQ4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<fGO2Q4:O4Q4AQ4BO4Q39Q1<fJO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q5yO2S6iO2S6jQ4FO4O4O4S6kQ1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ6jQ4JO4O4S6lQ4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q6bO2S6mO2Q4MO4Q4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q1@Q1mf>O2O2O2Q4RO4S6nO4O4O4p,1FQ5Vp,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q1]Q14Q14Q14Q1]Q14Q1]Q14Q14Q3{O1O1O1O1O1O1S6oO1O1O1O1O1O1O1O1S6pQ3\Q3wQ6pO2O3S6qQ4~Q4wQ3[Q41Q46Q3\Q41Q1MQ6oO1O2O3Q3[Q41Q46Q3\Q41Q1MQ3zO1O2O3Q6`O4S6rQ48Q1SQ49Q1<Q6kQ1fQ49Q1<Q6lQ4KQ49Q1<Q49Q1<Q4LQ6hQ4MO4Q4NQ6nO4O4O4p,1FQ1UQ1;Q1MQ14Q14Q14Q1]Q56O1S6sO1O1O1O1O2S6tp,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ6qO2S6uO2Q1=Q4VQ4XQ1QQ5VO2Q6uO3dQ4YQ1=Q2zQ4ZQ6qO1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q6rQ48O4O2S6vO2Q1=Q4^Q4aQ6qO1Q6vO3dQ5<Q1<Q1<Q4bQ4oQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LfLO2Q1MQ15O1O2S6wO2S6xO2S6yQ4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<fHO2Q4:O4Q4AQ4BO4Q39Q1<fKO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q1?Q1AfLO2S6zO2S6{O2S6|Q4FO4O4O4S6}Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ6|Q4JO4O4S6~Q4KQ49Q1<Q49Q1<Q4LQ3lQ4MO4Q4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q1@Q1mf?O2O2O2Q4RO4S70O4O4O4p,1FQ6tp,2fcQ1fp,1mQ1gQ1QO1O7O2pB012XQ4vQ4wQ6mQ6fO3Q6cf0O5Q3TQ1<Q3UQ6iQ3XQ3ZQ3[Q3ZQ1MQ1]Q1]Q1]Q1]Q1]Q1]Q1]Q5MO1S71O1S72O1O1O1O1O1S73O1S74Q3\Q3ZQ74O2O3S75O2S76O2Q1<Q1=Q1<f0Q1UQ1;Q1KQ6zQ2OQ15O1O2O2S77O3pB012OS78Q3TQ1<Q1UQ1;Q1KQ5yQ76O2O2Q78Q25Q1<Q1UQ1;Q1KQ5yQ2OQ15O1O2O2S79O2Q1=Q1<Q79Q79O3eQ1UQ1;Q1KQ1@Q1;Q6iO2Q76O2O2Q3oQ5yQ76O2O6Q4vQ4wQ6iQ3qQ3ZQ1;Q75O3S7:O3S7;Q4yQ6iQ3ZQ75O3O6Q1=Q1<Q7;Q79Q1<eO3Q3vQ1QQ1RQ49Q1<Q6}Q1fQ49Q1<Q6~Q4KQ49Q1<Q49Q1<Q4LQ6yQ4MO4Q4NQ70O4S7<O4O4p,1FQ6tp,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q1]Q14Q14Q14Q14Q1]Q1]Q14Q14Q14Q14Q1]Q14Q1]Q1]Q14Q73O1O1O1O1O1S7=O1O1O1O1O1O1O1O1S7>O1O1O1O1O1O1O1O1S7?Q3\Q3wQ7?O2O3S7@Q4~Q4wQ3[Q41Q52Q3\Q41Q1MQ7>O1O2O3Q3[Q41Q51Q3\Q41Q1MQ7=O1O2O3Q75O4S7AQ48Q1SQ49Q1<Q6}Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q77O2Q4JO4O4Q4KQ7<O4O4p,1FQ1UQ1;Q1MQ14Q14Q1]Q6sO1O1O1O1O2S7Bp,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ7@O2S7CO2Q1=Q4VQ4XQ1QQ6tO2Q7CO3dQ4YQ1=Q2zQ4ZQ7@O1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q7AQ48O4O2S7DO2Q1=Q4^Q4aQ7@O1Q7DO3dQ5<Q1<Q1<Q4bQ4oQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LfMO2Q1MQ15O1O2S7EO2S7FO2S7GQ4:O4Q4<Q4=O4Q4>Q4?O4S7HQ4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<fIO2Q4:O4Q4AQ4BO4Q39Q1<fLO2S7IQ49Q1<Q4DQ39Q1<Q1UQ1;Q6JO2O2Q4FO4S7JO4O4S7KQ1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ3lQ4JO4O4Q4KQ49Q1<Q49Q1<Q4LQ7GQ4MO4Q4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q1@Q1mf@O2O2O2Q4RO4O4S7LO4O4p,1FQ7Bp,2fcQ1fp,1mQ1gQ1QO1O7O2pB012XQ4vQ4wQ6{Q7:O3Q77f0O5Q3TQ1<g031_Q6xQ3XQ3ZQ3[Q3ZQ1MQ42O1S7MQ3\Q3ZQ7MO2O3S7NO2O2Q1<Q1=Q1<f0Q1UQ1;g033;S7OQ1JQ7EQ1MQ14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q1XO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7PO2Q7MO2O2S7QO3pB012OQ3TQ11Q1JQ6wQ1sO2Q11Q1=Q1<Q1UQ1;Q7Of0Q7MO2O2Q7QO3pB012VQ25Q1<Q1UQ1;Q7OQ1JQ6wQ7PO2Q7MO2O2S7RO2Q1@Q1;Q6xO2S7Sg033YQ6wO1O6Q1=Q1<Q1UQ1;Q7OQ7SQ7MO2O2Q7RO3eQ4vg035;S7TQ6xQ3qQ3ZQ1;Q7NO3S7UO3S7Vg035gQ6xQ3ZQ7NO3O6Q1=Q1<Q7VQ7RQ1<eO3Q3vQ1QQ1RQ49Q1<Q7KQ1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1KQ6JQ2OQ15O1O2S7WO2S7XO2Q4JO4O4Q4KQ7LO4S7YO4p,1FQ7Bp,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q1]Q14Q14Q1]Q14Q14Q14Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q43O1O1O1O1S7ZO1O1O1O1O1O1O1O1S7[O1O1O1O1O1O1O1O1S7\Q3\Q3wQ7\O2O3S7]Q4~Q7TQ3[Q41Q1MQ1]Q17O1S7^O1S7_Q3\Q41Q1MQ7[O1O2O3Q3[Q41Q1MQ5LO1S7`Q3\Q41Q1MQ7ZO1O2O3Q7NO4S7aQ48Q1SQ49Q1<Q49Q1<Q7HQ4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q7QO2Q4:O4Q4AQ4BO4Q7IQ7JO4O4Q1fQ7YO4p,1FQ1UQ1;Q1MQ14Q14Q14Q14Q14Q1]Q1`O1S7bO1S7cO1S7dO1O1O1O1O2S7ep,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ7]O2S7fO2Q1=Q4VQ4XQ1QQ7BO2Q7fO3dQ4YQ1=Q2zQ4ZQ7]O1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q7aQ48O4O2S7gO2Q1=Q4^Q4aQ7]O1Q7gO3dQ5<Q1<Q1<Q4bQ4oQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LfNO2Q1MQ15O1O2S7hO2O2S7iQ4:O4Q4<Q4=O4Q4>Q4?O4S7jQ4@Q49Q1<Q49Q1<Q49Q1<Q4:Q3lQ4:O4Q4AQ4BO4Q39Q1<fMO2S7kQ49Q1<Q4DQ39Q1<Q1UQ1;Q6NO2O2Q4FO4S7lO4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1KQ6NQ2OQ15O1O2S7mO2S7nO2Q4JO4O4S7oQ4KQ49Q1<Q49Q1<Q4LQ7iQ4MO4S7pQ4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q1@Q1mfAO2O2O2Q4RO4O4O4S7qO4p,1FQ7ep,2fcQ1fp,1mQ1gQ1QO1O7O2pB012XQ4vQ7TQ7FQ7UO3Q7Qf0O5Q3TQ1<g037ES7rg00_iS7sQ7XO2Q1<Q1=Q1<f0Q1UQ1;g038aS7tg02L0S7uQ1EQ7mO2O1O2S7vO3pB012OS7wQ3TQ1<Q1UQ1;Q7tQ7uQ1@Q1;Q1UQ1;Q1EO2S7xO2S7yQ1@Q1;Q7XO2S7zO2O1O2S7{Q7wQ3TQ11Q1EQ11Q1=Q1<Q1UQ1;Q7tQ7uf0Q1@Q1;Q7nO2O2O1O2Q7vO3pB012VQ3TQ11Q7WQ11Q1=Q1<Q1UQ1;Q7tQ7uQ1Ef0O2O1O2S7|Q7vO3pB012VQ25Q1<Q1UQ1;Q7tQ7uQ1EQ7WO2O1O2S7}O2Q7zQ5iQ7Wg00faS7~Q7WQ1zQ3<Q1>fMO1Q1oO2Q1FQ5{Q1pO2S80Q20Q10Q11Q3<Q1lQ1FQ3?Q1>fMO1Q22fMO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fMfMQ25Q11fMO2O<Q1oQ1pQ3@O<f>O4S81Q80Q1zQ1=Q10Q1>Q6NO1S82Q2QfPO1O3Q1=Q11Q6OQ1KQ1lfPO1Q1MQ15O1O2O3S83Q20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q82Q22Q6NO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q6NQ6NQ25Q11Q6NO2O<Q2QfPO1Q3DQ1lfPO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfPQ1lfPO1Q25Q11Q1lfPO1O2O<O<fIO4S84Q83Q27fQO1Q1DQ1EQ1lfQO1O2S85Q28Q29Q2:Q1EQ1?Q1AfQO2S86O2S87Q2<Q1CQ1FQ1EQ86O2Q1=Q11Q1}Q1EQ86O2S88Q86O3O2Q1CQ1DQ86Q1EO2Q1=Q11Q88Q1EO3O2O2S89Q1}Q1EQ1?Q1AfRO2S8:O2S8;Q11Q2:Q1EfSO2S8<Q2<Q1CQ1FQ1EfSO2Q1=Q11Q1}Q1EfSO2S8=fSO3O2Q1CQ1DfSQ1EO2Q1=Q11Q8=Q1EO3O2O2S8>Q1}Q1EfTO2S8?Q11Q2?Q2@Q2AQ2CQ2FQ2Gp-0p-0p-0p-0Q11Q11Q2HQ2IQ2JQ2KQ11Q2LQ11Q2QQ2RO1S8@O2S8AQ2KQ11Q2SQ2MO3S8BO3Q2VO2Q2WQ2IO1O3S8CQ2XQ2IO1Q6UQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2tQ2_Q11O1Q2`Q2aQ2aQ2bf4O6S8DQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2uQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2vQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2mQ2iQ5~O4Q2oO7O7Q2xO7O7O7S8EQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ2lO4Q2oO7S8FQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2lQ2iQ2mO4Q2oO7S8GO7S8HQ1eQ2aO1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sg02XcS8IQ11Q2jQ11Q2mQ2lO3S8JQ2gQ11Q2OQ15O1O2O3S8KO4Q2oO7Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q8KQ2iQ5~O4Q2oO7O7O8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=pB012?pB012@pB012Ai2_4__p4pB012_p-0p-0p-0p-0Q11Q11Q1Cf2Q1Cf3Q1CQ1Cf4Q1Ff0Q1sO2O2f5O2O2O2S8LQ1CQ1DQ1Ef2O2S8MQ1Ff2f1O2S8NO2S8OQ1CQ1DQ1EQ1KQ1?f2f3O2S8PQ2OQ15O1O2S8QO2Q1FQ8QQ1sO2O2pB1000pB1000pB112<pB112=pB112?pB112@pB112ApB112_f0Q1wQ1uQ1tQ1kfYQ1AfPfSO8pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO2O2O6Q7yQ5iQ1EQ7~Q1EQ81Q80Q84Q83Q27fQO1Q85Q28Q29Q87Q89Q8;Q11Q8<Q8>Q8?Q11Q2?Q2@Q2AQ2CQ2FQ2GQ2WQ2IO1Q2XQ2IO1Q2ZQ11O1Q2]Q11O1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ2hO4Q2oO7Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2iQ5~O4Q2oO7O7Q2yQ2|pB2129pB212:pB212;Q1CQ1DQ1EQ1EO2Q2BO2f0pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO2O2O6Q1=Q1<Q7{Q7}O3eQ7rQ7xQ7XO2g039>Q7xQ7XO2O6Q4vg03:ZS8RQ7sQ7XO3S8Sg03;FQ7sQ7XO2O6Q1=Q1<Q8SQ7}Q1<eO3Q3vQ1QQ1RQ49Q1<Q49Q1<Q7jQ4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ1JQ7hQ7PO2Q7MO2O2S8TO2Q4:O4Q4AQ4BO4Q7kQ7lO4O4S8UQ1fQ7qO4p,1FQ7ep,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q1]Q1]Q14Q14Q1]Q1]Q1]Q14Q1]Q1]Q14Q14Q4zO1S8VO1O1O1O1O1O1O1O1S8WO1O1O1O1O1O1O1O1S8XQ3\Q3wQ8XO2O3S8Yg03<dQ8RQ3[Q41Q44Q3\Q41Q1MQ8WO1O2O3Q3[Q41Q1EQ3\Q41Q1MQ8VO1O2O3Q53O4S8ZQ48Q1SQ49Q1<Q8UQ1fQ49Q1<Q7oQ4KQ49Q1<Q7pQ4NQ49Q1<Q4OQ39Q1<Q7vO2Q4RO4O4O4O4S8[p,1FQ1UQ1;Q1MQ14Q14Q1]Q7dO1O1O1O1S8\O2S8]p,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ8YO2S8^O2Q1=Q4VQ4XQ1QQ7eO2Q8^O3dQ4YQ1=Q2zQ4ZQ8YO1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q8ZQ48O4O2S8_O2Q1=Q4^Q4aQ8YO1Q8_O3dQ5<Q1<Q1<Q4bQ4oQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LfOO2Q1MQ15O1O2S8`O2O2S8aQ4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ1JQ8`Q7PO2Q7MO2O2S8bO2Q4:O4Q4AQ4BO4Q39Q1<fNO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q1?Q1AfOO2S8cO2O2Q4FO4O4O4S8dQ1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1KQ8cQ2OQ15O1O2S8eO2O2Q4JO4O4S8fQ4KQ49Q1<Q49Q1<Q4LQ8aQ4MO4S8gQ4NQ49Q1<Q4OQ3lQ4RO4O4O4O4p,1FQ8]p,2fcQ1fp,1mQ1gQ1QO1O7O2pB012XQ4vQ8RQ7sQ7nO3Q7vf0O5Q3vQ1QQ1RQ8[p,1FQ8]p,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q14Q1]Q1]Q14Q14Q1]Q1]Q14Q14Q14Q14Q7^O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S8hQ3\Q3wQ8hO2O3S8iQ5HQ5IQ3[Q41Q7_Q3\Q41Q7_O2O3Q3[Q41Q1EQ3\Q41Q1EO2O3Q3[Q5KQ52Q3\Q5KQ52O2O3S8jO4S8kQ48Q1SQ8[p,1FQ2zQ1<Q5QQ1;Q8TQ7xO3S8lQ1UQ1;Q1MQ14Q14Q14Q14Q1]Q7bO1O1O1O1O1O1S8mO2S8nQ1UQ1;Q1MQ14Q14Q14Q1]Q7cO1S8oO1O1O1O1S8pO2S8qn0100000020000S8rp,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ8iO2S8sO2Q1=Q4VQ4XQ1QQ8]O2Q8sO3dQ4YQ1=Q2zQ4ZQ8iO1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q8kQ48O4O2S8tO2Q1=Q4^Q4aQ8iO1Q8tO3dQ5ZQ1<Q4bQ4oQ1SQ49Q1<Q8dQ1fQ49Q1<Q8fQ4KQ49Q1<Q8gQ4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q7tQ7uQ1EQ8eO2O1O2O2Q4RO4O4O4O4p,1Ff0p,2fcQ1fp,1mQ1gQ1QO1O7O2pB0126Q2zQ1<Q5QQ1;Q8TQ7sO3Q3pQ1;Q8]Q3qQ5KQ1;Q8jO3O3Q3pQ1;Q8]Q4nO3n0100000020101Q8rQ5\Q8lQ8\Q8mQ8pQ48Q5KQ8jQ25Q11Q8mO2S8uQ25Q11Q8pO2O9O4Q8lQ2zQ5]Q1=Q2zQ5QQ1;Q8bQ7xO3f0O3Q2zQ1=Q2zQ5QQ1;Q1UQ1;Q7OQ1JQ1KQ1KQ1LfQO2Q1MQ15O1O2Q7PO2Q7MO2O2Q7xO3f0O3Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LfRO2Q1MQ15O1O2S8vO2O2S8wQ4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ1JQ8vQ7PO2Q7MO2O2S8xO2Q4:O4Q4AQ4BO4Q39Q1<fQO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q8:O2O2Q4FO4O4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1KQ8:Q2OQ15O1O2S8yO2O2Q4JO4O4Q4KQ49Q1<Q49Q1<Q4LQ8wQ4MO4Q4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q7tQ7uQ1EQ8yO2O1O2O2Q4RO4O4O4O4p,1FQ2zQ1<f1Q8nQ8qn0100000020000p,2fcQ1fp,1mQ1gQ1QO1O7O3i2`3KalpB112`f1Q1=Q2zQ5QQ1;Q1UQ1;Q7OQ1JQ1KQ1KQ1LfPO2Q1MQ15O1O2Q7PO2Q7MO2O2Q7xO3S8zQ2{O3Q26Q1=Q11Q1EQ7yO3S8{dS8|Q8{Q3TQ11Q7yQ11Q1=Q2zQ5fQ1@Q1;Q1UQ1;Q7OQ1JQ1KQ1KQ1LfSO2Q1MQ15O1O2Q7PO2S8}Q7MO2S8~O2O2S90f0O2S91Q2{O3pB012Vf1Q1Ef0O6Q1=Q2zQ5fQ1@Q1;Q8xO2Q1EO2S92Q2{O3Q5dQ11Q90Q11Q1=Q2zQ5ff0Q1EO2S93Q2{O3pB012Vf0Q8~Q5iQ8~g03=PQ8}Q7MQ1zQ3<Q1>fSO1Q1oO2Q1FQ8=Q1pO2S94Q20Q10Q11Q3<Q1lQ1FQ3?Q1>fSO1Q22fSO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fSfSQ25Q11fSO2O<Q1oQ1pQ3@O<fDO4Q94Q1zQ1=Q10Q1>Q1?Q1AfTO2S95O1S96Q2QfVO1O3Q1=Q11Q1}Q1EQ95O2Q1KQ1lfVO1Q1MQ15O1O2O3S97Q20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q96Q22Q95O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q95Q95Q25Q11Q95O2O<Q2QfVO1Q3DQ1lfVO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfVQ1lfVO1Q25Q11Q1lfVO1O2O<O<fOO4Q97Q27fWO1Q1DQ1EQ1lfWO1O2Q28Q29Q2:Q1EQ1?Q1AfWO2S98O2Q2<Q1CQ1FQ1EQ98O2Q1=Q11Q1}Q1EQ98O2S99Q98O3O2Q1CQ1DQ98Q1EO2Q1=Q11Q99Q1EO3O2O2Q1}Q1EQ1?Q1AfXO2S9:O2S9;Q11Q2:Q1EfYO2Q2<Q1CQ1FQ1EfYO2Q1=Q11Q1}Q1EfYO2S9<fYO3O2Q1CQ1DfYQ1EO2Q1=Q11Q9<Q1EO3O2O2Q1}Q1EfZO2Q11Q2?Q2@Q2AQ2CQ2FQ2GQ2>Q1KQ1KQ1Lf^O2Q1MQ15O1O2S9=Q7PO2Q1DQ1EQ9=O2Q1DQ1EQ7PO2S9>Q1DQ1EQ1JQ1KQ1KQ1Lf`O2S9?Q1MQ15O1O2S9@Q7PO2O2pB1000pB1000Q2WQ2IO1Q2XQ2IO1Q2ZQ11O1Q2]Q11O1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ2gQ11Q7MO2S9AO4Q2oO7Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q9AQ2iQ5~O4Q2oO7O7Q2yQ2|pB2129pB212:pB212;Q1CQ1DQ1EQ7MO2Q1FQ7MQ1sO2O2f0pB212BpB212DpB212EpB212Pi2a7__sat23pB212apB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO3O2S9BO6Q1=Q2zQ5fQ8~Q1EO2S9CQ2{O3Q6:Q6;f0Q7OQ1JQ1KQ1KQ1LfUO2Q1MQ15O1O2Q7PO2Q7MO2S9DQ1Ef1O3S9EQ1=Q11Q9DQ1EO3S9FQ1zQ3<Q1>fVO1Q1oO2Q1FQ1}Q1EfVO2Q1pO2S9GQ20Q10Q11Q3<Q1lQ1FQ3?Q1>fVO1Q22fVO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fVfVQ25Q11fVO2O<Q1oQ1pQ3@O<fGO4Q9GQ1zQ1=Q10Q1>Q98O1S9HQ2QfYO1O3Q1=Q11Q99Q1KQ1lfYO1Q1MQ15O1O2O3S9IQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q9HQ22Q98O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q98Q98Q25Q11Q98O2O<Q2QfYO1Q3DQ1lfYO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfYQ1lfYO1Q25Q11Q1lfYO1O2O<O<fRO4Q9IQ27fZO1Q1DQ1EQ1lfZO1O2Q28Q29Q2:Q1EQ1?Q1AfZO2S9JO2Q2<Q1CQ1FQ1EQ9JO2Q1=Q11Q1}Q1EQ9JO2S9KQ9JO3O2Q1CQ1DQ9JQ1EO2Q1=Q11Q9KQ1EO3O2O2Q1}Q1EQ1?Q1Af[O2S9LO2S9MQ11Q2:Q1Ef\O2Q2<Q1CQ1FQ1Ef\O2Q1=Q11Q1}Q1Ef\O2S9Nf\O3O2Q1CQ1Df\Q1EO2Q1=Q11Q9NQ1EO3O2O2Q1}Q1Ef]O2S9OQ11Q2?Q2@Q2AQ2CQ2FQ2GQ2>Q1KQ1KQ1LfaO2S9PQ1MQ15O1O2S9QQ7PO2Q1DQ1EQ9QO2Q9>Q1DQ1EQ1JQ1KQ1KQ1LfcO2S9RQ1MQ15O1O2S9SQ7PO2S9TO2pB1000pB1000Q11Q11Q2WQ2IO1Q2XQ2IO1Q6UQ2]Q11O1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q8IQ11Q2mQ8IQ11Q2lQ2gQ11Q1MQ15O1O2S9UO3S9VO3S9WQ2rQ8IQ11Q8IQ11Q2mQ2lO3S9XQ9UO3O4Q2oO7Q2yQ2|pB2129pB212:pB212;pB012<pB012=S9YQ11Q11Q1=Q11Q1Kf0Q1Kf1Q1MQ15O1O2S9ZO2S9[Q1KQ1Kf0f1O2S9\Q1MQ15O1O2O3pB112<pB112=S9]f0fcQ1LO2pB212BpB212DpB212EpB212PpB212apB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TQ1=Q11Q1KQ1LQ1KfVQ1MQ15O1O2O2Q1KQ1KQ1LfVO2S9^Q1MQ15O1O2S9_O3Q5dQ11Q1KQ1LQ1KfWQ1MQ15O1O2S9`O2Q11Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q3iO2S9aQ4:O4Q4<Q4=O4Q4>Q4?O4S9bQ4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ1Jf0Q7PO2Q7MO2O2O2Q4:O4Q4AQ4BO4S9cQ39Q1<fWO2S9dQ49Q1<Q4DQ39Q1<Q1UQ1;Q9:O2S9eO2Q4FO4S9fO4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1KQ9:Q2OQ15O1O2S9gO2O2Q4JO4O4S9hQ4KQ49Q1<Q49Q1<Q4LQ9aQ4MO4S9iQ4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q7tQ7uQ1EQ9gO2O1O2O2Q4RO4S9jO4O4O4p,1FQ8np,2fcQ1fp,1mQ1gQ1QO1O7O3pB012VQ1zQ3<Q1>fWO1Q1oO2Q1FQ1}Q1EfWO2Q1pO2S9kQ20Q10Q11Q3<Q1lQ1FQ3?Q1>fWO1Q22fWO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fWfWQ25Q11fWO2O<Q1oQ1pQ3@O<fHO4Q9kQ1zQ1=Q10Q1>Q9:O1S9lQ2QfZO1O3Q1=Q11Q9;Q1KQ1lfZO1Q1MQ15O1O2O3S9mQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q9lQ22Q9:O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q9:Q9:Q25Q11Q9:O2O<Q2QfZO1Q3DQ1lfZO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfZQ1lfZO1Q25Q11Q1lfZO1O2O<O<fSO4Q9mQ27f[O1Q1DQ1EQ1lf[O1O2Q28Q29Q2:Q1EQ9LO2Q2<Q1CQ1FQ1EQ9LO2Q1=Q11Q9MQ9LO3O2Q1CQ1DQ9LQ1EO2Q1=Q11Q9MQ1EO3O2O2Q1}Q1EQ1?Q1Af\O2S9nO2S9oQ11Q2:Q1Ef]O2Q2<Q1CQ1FQ1Ef]O2Q1=Q11Q9Of]O3O2Q1CQ1Df]Q1EO2Q1=Q11Q9OQ1EO3O2O2Q1}Q1Ef^O2S9pQ11Q2?Q2@Q2AQ2CQ2FQ2GQ2>Q1KQ1KQ1LfbO2S9qQ1MQ15O1O2S9rQ7PO2Q1DQ1EQ9rO2Q9>Q1DQ1EQ1JQ1KQ1KQ1LfdO2Q1MQ15O1O2Q7PO2S9sO2pB1000pB1000Q11Q11Q2WQ2IO1Q2XQ2IO1Q6UQ2]Q11O1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2jQ11Q2mQ9VO3S9tQ2rQ8KO4Q2oO7Q2yQ2|pB2129pB212:pB212;pB012<pB012=S9uQ11Q11Q1=Q11Q1?f0Q9ZO2Q1KQ1?f0f1O2S9vQ2OQ15O1O2O3pB112<pB112=S9wf0fdQ1AO2pB212BpB212DpB212EpB212PpB212apB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TQ1=Q11Q1?Q1AQ9`O2Q1KQ98Q2OQ15O1O2S9xO3Q5dQ11Q1?Q1AQ1KfXQ1MQ15O1O2S9yO2S9zQ11Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1LQ1KfYQ1MQ15O1O2S9{O2S9|O2O2S9}Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ1JQ9|Q7PO2Q7MO2O2O2Q4:O4Q4AQ4BO4Q39Q1<fXO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q1?Q1AfYO2S9~O2S:0O2Q4FO4O4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ9aQ4JO4O4S:1Q4KQ49Q1<Q49Q1<Q4LQ9}Q4MO4Q4NQ49Q1<Q4OQ39Q1<Q7|O2Q4RO4S:2O4O4O4p,1FQ8np,2fcQ1fp,1mQ1gQ1QO1O7O3pB012Vg03>mS:3Q9yfWQ9eQ1UQ1;Q7tQ7uQ1EQ9zO2S:4O1O2S:5Q1UQ1;Q1KQ1LQ9yO2S:6O2Q1\Q1UQ1;Q7OQ1JQ:6Q7PO2Q7MO2O2Q1zQ3<Q1>fXO1Q1oO2Q1FQ1}Q1EfXO2Q1pO2S:7Q20Q10Q11Q3<Q1lQ1FQ3?Q1>fXO1Q22fXO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fXfXQ25Q11fXO2O<Q1oQ1pQ3@O<fIO4S:8Q:7Q1zQ1=Q10Q1>Q9~O1S:9Q2Qf[O1O3Q1=Q11Q1}Q1EQ9~O2Q1KQ1lf[O1Q1MQ15O1O2O3S::Q20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q:9Q22Q9~O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q9~Q9~Q25Q11Q9~O2O<Q2Qf[O1Q3DQ1lf[O1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3Ef[Q1lf[O1Q25Q11Q1lf[O1O2O<O<fTO4S:;Q::Q27f\O1Q1DQ1EQ1lf\O1O2S:<Q28Q29Q2:Q1EQ9nO2S:=Q2<Q1CQ1FQ1EQ9nO2Q1=Q11Q9oQ9nO3O2Q1CQ1DQ9nQ1EO2Q1=Q11Q9oQ1EO3O2O2S:>Q1}Q1EQ1?Q1Af]O2S:?O2S:@Q11Q2:Q1Ef^O2S:AQ2<Q1CQ1FQ1Ef^O2Q1=Q11Q9pf^O3O2Q1CQ1Df^Q1EO2Q1=Q11Q9pQ1EO3O2O2S:BQ1}Q1Ef_O2S:CQ11Q2?Q2@Q2AQ2CQ2FQ2GQ2>Q9SQ7PO2S:DQ1DQ1EQ9SO2Q9>Q1DQ1EQ1JQ1KQ1KQ1LfeO2Q1MQ15O1O2Q7PO2S:EO2pB1000pB1000S:FQ11Q11Q2WQ2IO1Q2XQ2IO1Q6UQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ6VQ1eQ2aO1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ8IQ11Q2mQ9UO3S:GO4Q2oO7S:HQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q:GQ2sQ2lO4Q2oO7O7O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=S:IQ11Q11Q6WQ1CQ1DQ1EQ9ZO2Q1DQ9Zf2O2O2pB1000pB112<pB112=S:Jf0Q1Afef_O3pB212BpB212DpB212EpB212PpB212apB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212Tf>g01l^S:KQ1=Q11Q1@Q1;Q:5O2Q1EO3Q1=Q2zQ:4Q40O3S:LO2g03@ZS:Mp-0Q:Kg03ATS:NQ1=Q11Q1@Q1;Q1UQ1;Q7tQ7uQ1EQ1?Q1AQ9{O2S:OO2S:PO1O2O2Q1EO3Q1=Q2zQ:PQ40O3S:Qf0Q1=Q11Q9{Q1AO3S:RQ:Rg01NFS:Sp-0Q:RO2S:TO9i2b5lemmapB012bg03BES:UQ:4O1Q:KQ:LQ1DQ9zQ1EO2O2Q:Mp-0Q:KQ:NQ:QQ1DQ:OQ1EO2f0Q:RQ:RQ:TO9pB012bg02LmS:VQ1EQ9zO2Q:8Q:7Q:;Q::Q27f\O1Q:<Q28Q29Q:=Q:>Q:@Q11Q:AQ:BQ:CQ11Q2?Q2@Q2AQ2CQ2FQ2GQ:DQ:Fp-0Q11Q11Q11Q2HQ2IQ2JQ2KQ11Q2NQ11Q2PQ2UO3S:WQ2MO3Q2VO2S:XQ2HQ2IQ:XQ2WQ2IO1O3O3Q2XQ2IO1Q2YQ11Q6Tf1Q2\O4Q2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ2kQ11Q1]Q15O1O2S:YO4Q2oO7Q2uO7Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ8HQ1eQ2aO1g01nVQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q9tQ2sQ2hO4Q2oO7Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q9VQ2rQ2mO4Q2oO7O7S:ZO8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=pB012>pB012?p-0Q11Q11Q11Q1CQ8Mf3O2Q8OQ:KQ1DQ1?f2Q1Kf3Q1MQ15O1O2S:[O2Q1EO2Q1=Q11Q:[f2O3O2S:\pB1000pB1000pB112<pB112=pB112>pB112?f0Q1xQ1LfeQ1Af\f_O6pB212BpB212DpB212EpB212PpB212apB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO2O2g03D9Q1=Q11Q9yQ1AO3Q1=Q11Q1JQ:6Q1NO2Q1EO3g03DSS:]Q11Q7OQ1JQ1KQ1KQ1LfXO2S:^Q1MQ15O1O2S:_Q7PO2S:`Q7MO2S:aQ1JQ:`Q1NO2S:bg03DoS:cQ:`Q1MQ1]Q15O1O1S:dQ:8Q:7Q:;Q::Q27f\O1Q:<Q28Q29Q:=Q:>Q:@Q11Q:AQ:BQ:CQ11Q2?Q2@Q2AQ2CQ2FQ2GQ2WQ2IO1Q2XQ2IO1Q2ZQ11O1Q2]Q11O1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ2gQ11Q:dO2O4Q2oO7Q2yQ2|pB2129pB212:pB212;Q1DQ1EQ:dO2f0pB212BpB212DpB212EpB212PS:epB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO3O4Q1=Q11Q:bQ:aO3Q5dQ11Q1JQ1JQ1KQ1KQ1LfYO2Q1MQ15O1O2Q7PO2S:fQ1NO2S:gQ11Q1=Q11f0Q1EO3S:hQ1=Q11Q1JQ1KQ1LQ1Kf[Q1MQ15O1O2O2S:iQ1NO2S:jQ1EO3pB112`pB012VQ1=Q11Q:gQ1EO3g01fVS:kQ1KQ1LQ1KfZQ1MQ15O1O2O2Q1NO2Q1IQ1=Q11Q1NQ1EO3S:lO1S:mQ1=Q11Q:iQ1Kg01g7S:nQ1Ng01gTS:oQ:iQ1NO2O2Q:jO2O3pB1000g01h1S:pQ:iQ1NO2Q1FQ1EQ1NO2S:qQ1CQ1DQ1EQ1JQ1KQ1LQ1Kf\Q1MQ15O1O2O2S:rQ1NO2S:sO2Q1FQ:sQ1NO2O2pB1000g03FMS:tQ:rQ1NO2Q1FQ1NQ1EO2S:uQ1CQ1FQ1NQ1JQ1KQ1LQ1Kf]Q1MQ15O1O2O2S:vQ1NO2S:wO2Q1DQ:wQ1EO2O2pB1000g03G4S:xQ:vQ1NO2Q:lQ1=Q11Q:oQ1KQ1LQ1Kf^Q1MQ15O1O2O2S:yQ1NO2Q1EO3pB1000g03GZS:zQ:yQ1NO2Q:lQ1=Q11Q1JQ1KQ1LQ1Kf_Q1MQ15O1O2O2S:{Q1NO2Q:{O3pB1000Q:oQ:{Q1NO2Q11Q1JQ1KQ1LQ1Kf`Q1MQ15O1O2O2S:|Q1NO2Q11Q:kQ1JQ9QQ7PO2Q1NO2Q:mQ1=Q11Q1JQ9rQ7PO2S:}Q1KQ:nQ1NQ:oQ:}Q1NO2O2Q1JQ:}Q1NO2O2O3pB1000Q:pQ:}Q1NO2Q:qQ1CQ1DQ1EQ1JQ9TQ1NO2S:~O2Q1FQ:~Q1NO2O2pB1000Q:tQ9TQ1NO2Q:uQ1CQ1FQ1NQ1JQ9sQ1NO2S;0O2Q1DQ;0Q1EO2O2pB1000Q:xQ9sQ1NO2Q:lQ1=Q11Q:oQ:EQ1NO2Q1EO3pB1000Q:zQ:EQ1NO2Q:lQ1=Q11Q1JQ1JQ1KQ1KQ1LffO2Q1MQ15O1O2Q7PO2S;1Q1NO2Q;1O3pB1000Q:oQ;1Q1NO2Q11Q1JQ1JQ1KQ1KQ1LfgO2Q1MQ15O1O2Q7PO2Q1NO2Q11Q:kQ1KQ1KQ1LfhO2Q1MQ15O1O2Q7PO2Q1IQ1=Q11Q7PQ1EO3S;2O1S;3Q1=Q11Q1KQ1KQ1LfiO2Q1MQ15O1O2S;4Q1KQ:nQ7PQ:oQ;4Q7PO2O2Q1JQ;4Q7PO2O2O3pB1000Q:pQ;4Q7PO2Q1FQ1EQ7PO2S;5Q1CQ1DQ1EQ1JQ1KQ1KQ1LfjO2Q1MQ15O1O2S;6Q7PO2S;7O2Q1FQ;7Q7PO2O2pB1000Q:tQ;6Q7PO2Q1FQ7PQ1EO2S;8Q1CQ1FQ7PQ1JQ1KQ1KQ1LfkO2Q1MQ15O1O2S;9Q7PO2S;:O2Q1DQ;:Q1EO2O2pB1000Q:xQ;9Q7PO2Q;2Q1=Q11Q:oQ1KQ1KQ1LflO2S;;Q1MQ15O1O2S;<Q7PO2Q1EO3pB1000Q:zQ;<Q7PO2Q;2Q1=Q11Q1JQ1KQ1KQ1LfmO2Q1MQ15O1O2S;=Q7PO2S;>Q;=O3pB1000Q:oQ;=Q7PO2Q11Q1JQ1KQ1KQ1LfnO2S;?Q1MQ15O1O2Q7PO2S;@Q11Q:kQ1WQ1YO2S;AQ1IQ1=Q11Q1YQ1EO3S;BO1Q1=Q11Q1WQ1KQ:nQ1YQ:oQ1WQ1YO2S;CO2Q1ZO2O3pB1000S;DQ:pQ1WQ1YO2S;EQ60Q1wpB1000S;FQ:tQ1WQ1YO2S;GQ1FQ1YQ1EO2Q1CQ1FQ1YQ1ZO2Q1DQ1ZQ1EO2O2pB1000S;HQ:xQ1WQ1YO2S;IQ;BQ1=Q11Q;CQ1EO3pB1000S;JQ:zQ1WQ1YO2S;KQ;BQ1=Q11Q1ZQ1WO3pB1000S;LQ;CQ11Q1ZQ11Q:kQ1KQ1LfvO2S;MQ1NO2Q:mQ1=Q11Q1KQ1LfwO2S;NQ1KQ:nQ1NQ:oQ;NQ1NO2O2Q1JQ;NQ1NO2O2O3pB1000Q:pQ;NQ1NO2Q:qQ1CQ1DQ1EQ1JQ1KQ1LfxO2S;OQ1NO2S;PO2Q1FQ;PQ1NO2O2pB1000Q:tQ;OQ1NO2Q:uQ1CQ1FQ1NQ1JQ1KQ1LfyO2S;QQ1NO2S;RO2Q1DQ;RQ1EO2O2pB1000Q:xQ;QQ1NO2Q:lQ1=Q11Q:oQ1KQ1LfzO2S;SQ1NO2Q1EO3pB1000Q:zQ;SQ1NO2Q:lQ1=Q11Q1JQ1KQ1Lf{O2S;TQ1NO2Q;TO3pB1000Q:oQ;TQ1NO2Q11Q1JQ1KQ1Lf|O2Q1NO2Q11Q1zQ3<Q1>f}O1Q1oO2Q1FQ1}Q1Ef}O2Q1pO2S;UQ20Q10Q11Q3<Q1lQ1FQ3?Q1>f}O1Q22f}O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24f}f}Q25Q11f}O2O<Q1oQ1pQ3@O<fnO4Q;UQ1zQ1=Q10Q1>Q1?Q1Af~O2S;VO1S;WQ2Qp+01AO1O3Q1=Q11Q1}Q1EQ;VO2Q1KQ1lp+01AO1Q1MQ15O1O2O3S;XQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q;WQ22Q;VO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q;VQ;VQ25Q11Q;VO2O<Q2Qp+01AO1Q3DQ1lp+01AO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3Ep+01AQ1lp+01AO1Q25Q11Q1lp+01AO1O2O<O<fyO4Q;XQ27p+01BO1Q1DQ1EQ1lp+01BO1O2Q28Q29Q2:Q1EQ1?Q1Ap+01BO2S;YO2Q2<Q1CQ1FQ1EQ;YO2Q1=Q11Q1}Q1EQ;YO2S;ZQ;YO3O2Q1CQ1DQ;YQ1EO2Q1=Q11Q;ZQ1EO3O2O2Q1}Q1EQ1?Q1Ap+01CO2O2Q11Q2:Q1Ep+01DO2Q2<Q1CQ1FQ1Ep+01DO2Q1=Q11Q1}Q1Ep+01DO2S;[p+01DO3O2Q1CQ1Dp+01DQ1EO2Q1=Q11Q;[Q1EO3O2O2Q1}Q1Ep+01EO2Q11Q2AQ2CQ2FQ2Gp-0p-0Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q2HQ2Ig03H@S;\Q2KQ11Q2NQ11Q2PQ2LQ11Q2QQ2QQ2QQ2QQ2QQ8@O1S;]O1S;^O1S;_O1S;`O1S;aO2S;bO3Q2KQ11Q2NQ11Q2PQ2LQ11Q;`O2S;cO3Q2KQ11Q2LQ11Q;^O2S;dQ2KQ11Q2LQ11Q;]O2S;eQ2NQ11Q2PQ8AO3O3O3O3O3Q;\Q2KQ11Q2LQ11Q2QQ;aO1S;fO2S;gQ2KQ11Q;bQ2KQ11Q2NQ11Q2PQ;dO3S;hQ2KQ11Q;eQ2UO3O3O3O3Q2JQ2KQ11Q2UQ2MO3Q2VO2S;iO2O2Q2WQ2IO1O3Q2XQ2IO1Q2YQ11Q2YQ11Q2YQ11Q2ZQ11O1f4Q2[Q11f9O2O4f2Q2YQ11Q2[Q11f7O2f:Q2ZQ11O1O4O4f1Q2YQ11Q2YQ11Q2[Q11f6O2f5Q2[Q11f:O2O4f3Q2YQ11Q2[Q11f8O2f:Q2ZQ11O1O4O4O4S;jQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2iQ2gQ11Q1NO2S;kO4Q2oO7S;lQ1eQ2aO1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ2kQ11Q16O2S;mO4Q2oO7Q2tQ2_Q11O1Q2`Q2aQ2aQ2bf<O6O7O8S;nQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2^Q2_Q11O1Q2`Q2aQ2aQ2bg01k]S;oQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2gQ11Q7PO2S;pQ2rQ2hO4Q2oO7O6Q1eQ2aO1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q8IQ11Q8IQ11Q2kQ11Q3xO2S;qQ2lO3Q9UO3Q2rQ8IQ11g03HlS;rQ11Q;pQ2kQ11Q50O2O3Q2kQ11Q5JO2S;sO3O4Q2oO7O8S;tQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;oQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q;kQ2rQ2hO4Q2oO7O6S;uQ1eQ2aO1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q;sQ2rQ8IQ11Q;rQ11Q;kQ2kQ11Q3YO2O3Q2kQ11Q1^O2S;vO3O4Q2oO7O8S;wQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;lQ1eQ2aO1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ3KQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2mQ2iQ;kO4Q2oO7O7O8Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;uQ1eQ2aO1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q8IQ11Q;qQ9VO3Q2rQ8IQ11Q;rQ11Q;kQ2kQ11Q3yO2O3Q2mO3O4Q2oO7O8S;xQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q;vQ2rQ2hO4Q2oO7S;yQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;oQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q;mQ2rQ2hO4Q2oO7O6S;zQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2tQ2_Q11O1Q2`Q2aQ2aQ2bf=O6Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2lQ2iQ:YO4Q2oO7O7S;{Q1eQ2aO1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2mQ2rQ2hO4Q2oO7S;|O8O8O8O8O8O8O8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=pB012>i2c4__x4pB012ci2d4__x5pB012di2e4__x6pB012ei2f4__x7pB012fi2g4__x8pB012gi2h4__x9pB012hi2i5__x10pB012ipB012?pB012@p-0p-0Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q:qQ1CQ1DQ1Ef4O2S;}f;O2pB1000S;~Q;2Q5npB1000Q1=Q11Q1KQ1Kf6f3O2Q1MQ15O1O2Q1KQ:nQ7Pf;O2f9O2O3pB1000S<0Q:lQ5npB1000S<1Q1=Q11f:Q1KQ:nQ1Nf;O2S<2f8O2O3pB1000Q:qQ1CQ;}Q1Ff4Q1NO2O2pB1000Q<1Q1=Q11Q1Kf9Q1Kf6Q1MQ15O1O2O2Q1KQ<2f5O2O3pB1000S<3Q1=Q11f:Q1EO3S<4Q1=Q11f9Q1EO3Q5npB1000S<5Q1CfBQ1Ff8f9O2O2Q1=Q11f8Q1EO3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112cpB112dpB112epB112fpB112gpB112hpB112ipB112?pB112@f0Q1DQ1Ep+01IO2Q1Ff;Q1NO2S<6fJfQfIfXfPQ1Lf;Q1Ap+01IfWf@fOfVf\f]f^p+01Ap+01CODpB212Bi2j7__sat27pB212ji2k7__sat28pB212ki2l3z26pB212li2m3H26pB212mi2n3z25pB212ni2o3H25pB212opB212SpB212HpB212IpB212oi2p2r3pB212pi2q2q3pB212qi2r3H24pB212ri2s3H23pB212si2t3H22pB212ti2u3H21pB212ui2v3H20pB212vi2w2r2pB212wi2x2q2pB212xpB212RpB212Gi2y3H17pB212yi2z3H16pB212zi2{3H15pB212{i2|2r1pB212|i2}2q1pB212}i2~3H14pB212~i303H13pB2130i313H12pB2131i323H11pB2132i333H10pB2133i342r0pB2134i352q0pB2135i362H9pB2136i372H8pB2137i382H7pB2138i392H6pB2139i3:2H5pB213:i3;1rpB213;i3<1qpB213<i3=2H4pB213=i3>2H3pB213>i3?2H2pB213?i3@2H1pB213@pB212TpB012`Q7OQ:fQ7MO2f0O6pB212Tf2O1O3O;Q9gf0O6pB212TQ1KQ1KQ1LfWO2S<7Q1MQ15O1O2S<8f0O6pB212TpB212`pB212TpB212`pB212`pB212TpB012`Q1=Q2zQ8zQ40O3Q8|Q8{Q3TQ11Q7yQ11Q1=Q2zQ91Q40O3pB012Vf1Q1Ef0O6Q1=Q2zQ92Q40O3Q5dQ11Q90Q11Q1=Q2zQ93Q40O3pB012Vf0Q8~Q9BO6Q1=Q2zQ9CQ40O3Q6\Q6]Q9EQ1IQ9FO1Q3TQ1<Q3UQ1UQ1;Q9_O2S<9Q6aO2Q1<Q1=Q1<f0Q1UQ1;Q1KQ<7Q1qO2S<:O2S<;O3pB012OS<<Q3TQ1<Q1UQ1;Q1KQ9_Q6aO2O2Q<<g03IOQ9^Q1MQ15O1Q1MQ15O1O3Q1=Q11Q1KQ9^Q1qO2S<=Q1KQ9_Q1MQ15O1O2O3Q5dQ11Q<:Q11Q1=Q1<Q3iQ1UQ1;Q1KQ:^Q1qO2O2S<>O3pB012VQ25Q1<Q<;O2Q1=Q1<Q<;Q<;O3eQ1KQ<8Q1MQ15O1O2f0O6pB212TQ1UQ1;Q1KQ1@Q1;Q<9O2Q6aO2O2Q3oQ9_Q6aO2O6Q4vQ4wQ<9Q6fO3S<?Q4yQ<9Q3ZQ6`O3O6Q1=Q1<Q<?Q1UQ1;Q<=O2Q1<eO3Q3vQ1QQ1RQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q<8O2S<@O2S<AQ4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ1JQ<8Q7PO2Q7MO2O2O2Q4:O4Q4AQ4BO4Q39Q1<fVO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q98O2S<BO2Q4FO4O4S<CO4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q9xO2O2Q4JO4O4Q4KQ49Q1<Q49Q1<Q4LQ<AQ4MO4Q4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q7tQ7uQ1EQ9xO2O1O2O2Q4RO4O4O4S<DO4p,1FQ8qp,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q1]Q14Q14Q1]Q1]Q1]Q1]Q14Q14Q14Q14Q1]Q1]Q5JO1O1S<EO1O1O1O1O1O1O1O1S<FO1O1O1O1O1O1O1O1S<GQ3\Q3wQ<GO2O3S<HQ4~Q4wQ3[Q41Q7`Q3\Q41Q1MQ<FO1O2O3Q3[Q41Q7`Q3\Q41Q1MQ<EO1O2O3Q6`O4S<IQ48Q1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q<;O2Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q<CO4Q1fQ<DO4S<Jp,1FQ1UQ1;Q1MQ14Q14Q1]Q8oO1O1O1O1S<KO2S<Lp,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ<HO2S<MO2Q1=Q4VQ4XQ1QQ8qO2Q<MO3dQ4YQ1=Q2zQ4ZQ<HO1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q<IQ48O4O2S<NO2Q1=Q4^Q4aQ<HO1Q<NO3dQ5<Q1<Q1<Q4bQ4oQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q3lQ4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q:aO2O2Q4:O4Q4AQ4BO4Q9dQ9fO4S<OO4Q1fQ49Q1<Q9hQ4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q:_O2O2Q4MO4Q4NQ9jO4O4S<PO4p,1FQ<Lp,2fcQ1fp,1mQ1gQ1QO1O7O2pB012XQ4vQ4wQ<@Q6fO3Q<;f0O5Q3vQ1QQ1RQ<Jp,1FQ<Lp,2fcQ1fp,1mQ1gQ1QO1Q3[Q3wQ1MQ1]Q1]Q14Q14Q14Q1]Q1]Q1]Q14Q1]Q1]Q1]Q1]Q14Q14Q1]Q14Q1]Q1]Q14Q14Q14Q14Q14Q1]Q14Q71O1O1O1O1O1O1S<QO1O1O1O1O1S<RO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S<SQ3\Q3wQ<SO2O3S<TQ5Hg03J2Q3[Q41Q51Q3\Q41Q1MQ<RO1O2O3Q3[Q41Q1MQ18O1Q3\Q41Q1MQ<QO1O2O3Q3[Q5KQ1MQ14Q14Q1]Q1]Q1]Q14Q72O1O1O1O1O1O1O1S<UQ3\Q5KQ<UO2O3S<VO4S<WQ48Q1SQ<Jp,1FQ2zQ1<g03JdS<XQ5QQ1;Q<BQ1\O3O1S<YQ1dQ8nn0100000020000S<Zp,2fcQ1fp,1mQ1gQ1QO1O7Q25Q4VQ39Q4UQ<TO2S<[O2Q1=Q4VQ4XQ1QQ<LO2Q<[O3dQ4YQ1=Q2zQ4ZQ<TO1Q40O3dQ25Q4^Q39Q4]Q4_Q4\Q11Q<WQ48O4O2S<\O2Q1=Q4^Q4aQ<TO1Q<\O3dQ5ZQ1<Q4bQ4oQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q<>O2Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q<OO4Q1fQ<PO4p,1Ff0p,2fcQ1fp,1mQ1gQ1QO1O7O2pB0126Q2zQ1<Q<YQ3pQ1;Q<LQ3qQ5KQ1;Q<VO3O3Q3pQ1;Q<LQ4nO3n0100000020101Q<ZQ5\Q<YQ<KQ1cQ8mQ48Q5KQ<VQ25Q11Q1cO2Q8uO9O4Q<YQ2zQ5]Q1=Q2zQ<XQ5QQ1;Q9eQ1\O3O1f0O3Q2zQ1=Q2zQ<XQ5QQ1;Q1UQ1;Q9JO2Q1\O3O1f0O3Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1Lf[O2S<]Q1qO2O2O2Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ1JQ1KQ<]Q1MQ15O1O2S<^Q7PO2Q7MO2O2O2Q4:O4Q4AQ4BO4Q39Q1<fZO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q9LO2S<_O2Q4FO4O4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1KQ9LQ2OQ15O1O2S<`O2O2Q4JO4O4Q4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q<^O2O2Q4MO4Q4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q7tQ7uQ1EQ<`O2O1O2O2Q4RO4O4O4O4p,1FQ2zQ1<f1Q1dQ8nn0100000020000p,2fcQ1fp,1mQ1gQ1QO1O7O3i3A2K1pB113Af1Q1=Q2zQ<XQ5QQ1;Q:0Q1\O3O1S<aQ2{O3Q25Q11Q1MQ15O1O2Q1=Q11Q1MQ15O1Q1@Q1;Q1\O2S<bO3S<cdS<dQ<cQ3TQ11Q<bQ11Q1=Q2zQ<XQ5fQ1@Q1;Q1UQ1;Q9nO2O2S<ef0O2O1S<fQ2{O3pB012Vf1Q1MQ15O1f0O6Q1=Q2zQ<XQ5fQ1@Q1;Q<_O2Q1MQ15O1O2O1S<gQ2{O3Q5dQ11Q<eQ11Q1=Q2zQ<XQ5ff0Q1MQ15O1O2O1S<hQ2{O3pB012Vf0Q9nQ5iQ9nQ7~Q9nQ1zQ3<Q1>f\O1Q1oO2Q1FQ9NQ1pO2S<iQ20Q10Q11Q3<Q1lQ1FQ3?Q1>f\O1Q22f\O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24f\f\Q25Q11f\O2O<Q1oQ1pQ3@O<fMO4Q<iQ1zQ1=Q10Q1>Q:?O1S<jQ2Qf_O1O3Q1=Q11Q:@Q1KQ1lf_O1Q1MQ15O1O2O3S<kQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q<jQ22Q:?O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q:?Q:?Q25Q11Q:?O2O<Q2Qf_O1Q3DQ1lf_O1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3Ef_Q1lf_O1Q25Q11Q1lf_O1O2O<O<fXO4Q<kQ27f`O1Q1DQ1EQ1lf`O1O2Q28Q29Q2:Q1EQ1?Q1Af`O2S<lO2Q2<Q1CQ1FQ1EQ<lO2Q1=Q11Q1}Q1EQ<lO2S<mQ<lO3O2Q1CQ1DQ<lQ1EO2Q1=Q11Q<mQ1EO3O2O2Q1}Q1EQ1?Q1AfaO2S<nO2S<oQ11Q2:Q1EfbO2Q2<Q1CQ1FQ1EfbO2Q1=Q11Q1}Q1EfbO2S<pfbO3O2Q1CQ1DfbQ1EO2Q1=Q11Q<pQ1EO3O2O2Q1}Q1EfcO2S<qQ11Q2?Q2@Q2AQ2CQ2FQ2Gp-0p-0p-0p-0Q11Q11Q8CQ2XQ2IO1Q6UQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ8EQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ8HQ1eQ2aO1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ8JO4Q2oO7Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q8JQ2iQ5~O4Q2oO7O7O8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=pB012?pB012@pB012ApB012_p-0p-0p-0p-0Q11Q11Q8LQ8OQ1CQ1DQ1EQ8PO2Q1FQ8PQ1sO2O2pB1000pB1000pB112<pB112=pB112?pB112@pB112ApB112_f0Q1wQ1uQ1tQ1kfhQ1Af_fbO8pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO2O2S<rO6Q1=Q2zQ<XQ5fQ9nQ1MQ15O1O2O1S<sQ2{O3g03KBS<tQ1=Q2zQ<XQ5fQ:?Q1MQ15O1O2S<uO1S<vQ2{O3Q1=Q2zQ5fQ1?Q1Af^O2Q1MQ15O1O2S<wQ40O3pB1000Q1=Q2zQ<uQ40O3S<xQ1=Q2zQ<XQ<wO1S<yQ2{O3pB1000g03K]Q<uO1f0O4Q<xQ6\Q6]f0Q1?Q1Af_O2S<zQ1MQ15O1f1O3S<{Q1IQ1=Q11Q<zQ1MQ15O1O3S<|O1Q1zQ3<Q1>f`O1Q1oO2Q1FQ1}Q1Ef`O2Q1pO2S<}Q20Q10Q11Q3<Q1lQ1FQ3?Q1>f`O1Q22f`O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24f`f`Q25Q11f`O2O<Q1oQ1pQ3@O<fQO4S<~Q<}Q1zQ1=Q10Q1>Q<nO1S=0Q2QfcO1O3Q1=Q11Q<oQ1KQ1lfcO1Q1MQ15O1O2O3S=1Q20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q=0Q22Q<nO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q<nQ<nQ25Q11Q<nO2O<Q2QfcO1Q3DQ1lfcO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfcQ1lfcO1Q25Q11Q1lfcO1O2O<O<f\O4S=2Q=1Q27fdO1Q1DQ1EQ1lfdO1O2S=3Q28Q29Q2:Q1EQ1?Q1AfdO2S=4O2S=5Q2<Q1CQ1FQ1EQ=4O2Q1=Q11Q1}Q1EQ=4O2S=6Q=4O3O2Q1CQ1DQ=4Q1EO2Q1=Q11Q=6Q1EO3O2O2S=7Q1}Q1EQ1?Q1AfeO2S=8O2S=9Q11Q2:Q1EffO2S=:Q2<Q1CQ1FQ1EffO2Q1=Q11Q1}Q1EffO2S=;ffO3O2Q1CQ1DffQ1EO2Q1=Q11Q=;Q1EO3O2O2S=<Q1}Q1EfgO2S==Q11Q2?Q2@Q2AQ2CQ2FQ2GQ11Q11Q2WQ2IO1Q2XQ2IO1Q6UQ2]Q11O1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q8IQ11Q9WQ9UO3Q2rQ8IQ11Q9XQ5}O3O4Q2oO7Q2yQ2|pB2129pB212:pB212;pB012<pB012=Q11Q11Q1=Q11Q1KQ9[Q1MQ15O1O2Q1KQ9\Q1qO2O3pB112<pB112=f0flQ1LO2S=>pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TQ1=Q11Q1KQ:|Q1MQ15O1O2Q1KQ9?Q1qO2O3Q5dQ11Q1KQ1KQ1LQ1KfaQ1MQ15O1O2S=?O2S=@Q1MQ15O1O2Q11Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q9bQ4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ:}Q7MO2O2O2Q4:O4Q4AQ4BO4Q39Q1<faO2S=AQ49Q1<Q4DQ39Q1<Q1UQ1;Q1?Q1AfbO2S=BO2S=CO2Q4FO4S=DO4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1KQ=BQ2OQ15O1O2S=EO2O2Q4JO4O4S=FQ4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q9rO2O2Q4MO4Q4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q7tQ7uQ1EQ=EO2O1O2O2Q4RO4S=GO4O4O4p,1FQ1dp,2fcQ1fp,1mQ1gQ1QO1O7O3pB012VQ1zQ3<Q1>faO1Q1oO2Q1FQ1}Q1EfaO2Q1pO2S=HQ20Q10Q11Q3<Q1lQ1FQ3?Q1>faO1Q22faO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fafaQ25Q11faO2O<Q1oQ1pQ3@O<fRO4S=IQ=HQ1zQ1=Q10Q1>Q=BO1S=JQ2QfdO1O3Q1=Q11Q1}Q1EQ=BO2Q1KQ1lfdO1Q1MQ15O1O2O3S=KQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q=JQ22Q=BO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q=BQ=BQ25Q11Q=BO2O<Q2QfdO1Q3DQ1lfdO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfdQ1lfdO1Q25Q11Q1lfdO1O2O<O<f]O4S=LQ=KQ27feO1Q1DQ1EQ1lfeO1O2S=MQ28Q29Q2:Q1EQ=8O2S=NQ2<Q1CQ1FQ1EQ=8O2Q1=Q11Q=9Q=8O3O2Q1CQ1DQ=8Q1EO2Q1=Q11Q=9Q1EO3O2O2S=OQ1}Q1EQ1?Q1AffO2S=PO2S=QQ11Q2:Q1EfgO2S=RQ2<Q1CQ1FQ1EfgO2Q1=Q11Q==fgO3O2Q1CQ1DfgQ1EO2Q1=Q11Q==Q1EO3O2O2S=SQ1}Q1EfhO2S=TQ11Q2?Q2@Q2AQ2CQ2FQ2GQ9YQ9]f0fmQ1LO2pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TQ1=Q11Q=@Q9QO3Q5dQ11Q1KQ1LQ1KfbQ1MQ15O1O2S=UO2S=VQ11Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LQ1KfcQ1MQ15O1O2S=WO2S=XQ1MQ15O1O2O2O2Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q9cQ39Q1<fbO2S=YQ49Q1<Q4DQ39Q1<Q1UQ1;Q1?Q1AfcO2S=ZO2S=[O2Q4FO4S=\O4O4Q1fQ49Q1<Q49Q1<Q4GQ4HQ49Q1<Q4IQ39Q1<Q1UQ1;Q1KQ=ZQ2OQ15O1O2S=]O2O2Q4JO4O4Q4KQ49Q1<Q9iQ4NQ49Q1<Q4OQ39Q1<Q1UQ1;Q7tQ7uQ1EQ=]O2O1O2O2Q4RO4O4O4O4p,1FQ1dp,2fcQ1fp,1mQ1gQ1QO1O7O3pB012VQ1zQ3<Q1>fbO1Q1oO2Q1FQ<pQ1pO2S=^Q20Q10Q11Q3<Q1lQ1FQ3?Q1>fbO1Q22fbO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fbfbQ25Q11fbO2O<Q1oQ1pQ3@O<fSO4S=_Q=^Q1zQ1=Q10Q1>Q=ZO1S=`Q2QfeO1O3Q1=Q11Q1}Q1EQ=ZO2Q1KQ1lfeO1Q1MQ15O1O2O3S=aQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q=`Q22Q=ZO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q=ZQ=ZQ25Q11Q=ZO2O<Q2QfeO1Q3DQ1lfeO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EfeQ1lfeO1Q25Q11Q1lfeO1O2S=bO<O<f^O4S=cQ=aQ27ffO1Q1DQ1EQ1lffO1O2S=dQ28Q29Q2:Q1EQ=PO2S=eQ2<Q1CQ1FQ1EQ=PO2Q1=Q11Q=QQ=PO3O2Q1CQ1DQ=PQ1EO2Q1=Q11Q=QQ1EO3O2O2S=fQ1}Q1EQ1?Q1AfgO2S=gO2S=hQ11Q2:Q1EfhO2S=iQ2<Q1CQ1FQ1EfhO2Q1=Q11Q=TfhO3O2Q1CQ1DfhQ1EO2Q1=Q11Q=TQ1EO3O2O2S=jQ1}Q1EfiO2S=kQ11Q2?Q2@Q2AQ2CQ2FQ2GQ9uQ9wf0fnQ1AO2pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TQ1=Q11Q1?Q1AQ=UO2S=lQ=EO3Q5dQ11Q1?Q1AQ=WO2S=mQ11Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ1KQ1LQ1KfdQ1MQ15O1O2O2S=nQ1MQ15O1O2O2O2Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q1UQ1;Q7OQ1JQ=nQ7PO2Q7MO2O2O2Q4:O4Q4AQ4BO4Q39Q1<fcO2Q49Q1<Q4DQ39Q1<Q1UQ1;Q=4O2O2Q4FO4O4O4Q1fQ49Q1<Q:1Q4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q=nO2O2Q4MO4Q4NQ:2O4O4O4p,1FQ1dp,2fcQ1fp,1mQ1gQ1QO1O7O3pB012VfdQ=WfbQ=[Q1UQ1;Q7tQ7uQ1EQ=mO2S=oO1O2S=pQ1UQ1;Q7OQ1JQ=XQ7PO2Q7MO2O2S=qQ6AQ1=Q10Q1>Q=mO1S=rfeO3Q1=Q11Q1}Q1EQ=mO2S=sQ1lfeO1O3Q20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q=rQ=sQ23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q=mQ=mQ25Q11Q=mO2O<feQ1lfeO1Q=bO<Q1zQ3<Q1>fcO1Q1oO2Q1FQ<qQ1pO2S=tQ20Q10Q11Q3<Q1lQ1FQ3?Q1>fcO1Q22fcO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24fcfcQ25Q11fcO2O<Q1oQ1pQ3@O<fTO4S=uQ=tQ1zQ1=Q10Q1>Q=4O1S=vQ2QffO1O3Q1=Q11Q=6Q1KQ1lffO1Q1MQ15O1O2O3S=wQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q=vQ22Q=4O1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q=4Q=4Q25Q11Q=4O2O<Q2QffO1Q3DQ1lffO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3EffQ1lffO1Q25Q11Q1lffO1O2O<O<f_O4S=xQ=wQ27fgO1Q1DQ1EQ1lfgO1O2S=yQ28Q29Q2:Q1EQ1?Q1AQ1KfgQ1MQ15O1O2S=zO2S={O2Q2<Q1CQ1FQ1EQ={O2Q1=Q11Q1}Q1EQ={O2S=|Q={O3O2Q1CQ1DQ={Q1EO2Q1=Q11Q=|Q1EO3O2O2Q1}Q1EQ1?Q1AQ1KfhQ1MQ15O1O2S=}O2O2Q11Q2:Q1EQ1?Q1AfiO2S=~O2Q2<Q1CQ1FQ1EQ=~O2Q1=Q11Q1}Q1EQ=~O2S>0Q=~O3O2Q1CQ1DQ=~Q1EO2Q1=Q11Q>0Q1EO3O2O2Q1}Q1EQ1?Q1AfjO2O2Q11Q2:Q1EfkO2Q2<Q1CQ1FQ1EfkO2Q1=Q11Q1}Q1EfkO2S>1fkO3O2Q1CQ1DfkQ1EO2Q1=Q11Q>1Q1EO3O2O2Q1}Q1EflO2Q11Q2?Q2@Q2AQ2CQ2FQ2Gp-0p-0p-0p-0Q11Q11Q11Q11Q11Q2HQ2IQ2JQ2KQ11Q;hQ2KQ11Q;eQ8BO3O3Q2VO2Q2HQ2IQ2JQ2KQ11Q;dQ2KQ11Q2NQ11Q2PQ;eO3Q2KQ11Q2TQ2MO3O3O3S>2Q2VO2Q2HQ2IQ2JQ2KQ11Q2LQ11Q;_O2S>3Q>2O3Q2VO2Q2HQ2IQ2JQ2KQ11Q;eQ2KQ11Q8AQ2MO3O3Q2VO2Q2WQ2IO1O3O3O3O3Q2XQ2IO1Q2YQ11Q2YQ11Q2[Q11f4O2f2Q2ZQ11O1O4f1Q2YQ11Q2YQ11Q2[Q11f5O2f5Q2ZQ11O1O4f3Q2ZQ11O1O4O4Q2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2cQ2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2xQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q;vQ2rQ2jQ11Q;mQ:YO3S>4O4Q2oO7O7Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q>4Q2sQ2hO4Q2oO7Q2tQ2_Q11O1Q2`Q2aQ2aQ2bf8O6O7O7Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2cQ2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2tQ2_Q11O1Q2`Q2aQ2aQ2bf9O6Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2mQ2rQ2jQ11Q;mQ8IQ11Q:YQ9UO3O3S>5O4Q2oO7O7Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q>5Q2sQ2hO4Q2oO7Q;|O7O7Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ8FQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q;vQ2rQ9VO4Q2oO7Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2tQ2_Q11O1Q2`Q2aQ2aQ2bf:O6Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q:YQ2iQ;mO4Q2oO7O7Q1eQ2aO1Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2mQ2rQ2lO4Q2oO7O8O8O8O8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=pB012>pB012cpB012dpB012?pB012@pB012ApB012_p-0p-0p-0p-0Q11Q11Q11Q11Q11Q2<Q1Cf5Q1=Q11f4Q1?f3f2O2S>6O3O2Q1CQ1DQ>6Q1EO2f6O2O2Q2<Q1Cf8Q1=Q11f1Q1?f4Q:[O2S>7O3O2Q1CQ1DQ>7Q1EO2Q1=Q11f1Q1EO3O2O2Q1DQ1Ef3O2Q1=Q11f7Q1Kf4Q1MQ15O1O2O3Q1Cf<Q1Ff6f7O2O2Q1=Q11f5f6O3pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112cpB112dpB112?pB112@pB112ApB112_f0Q1DQ1EfqO2Q1FQ1EQ1?Q1AQ1KfqQ1MQ15O1O2O2O2Q1=Q11f6Q1EO3Q1FQ1EQ1?Q1AfqO2O2f6Q1AfqQ1lfsO1f8f7f9f;f<fkO>pB212BpB212EpB212PpB212ai3B3z20pB213BpB212vpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO4Q=uQ=tQ=xQ=wQ27fgO1Q=yQ28Q29Q2:Q1EQ=gO2S>8Q2<Q1CQ1FQ1EQ=gO2Q1=Q11Q=hQ=gO3O2Q1CQ1DQ=gQ1EO2Q1=Q11Q=hQ1EO3O2O2S>9Q1}Q1EQ1?Q1AfhO2O2S>:Q11Q2:Q1EfiO2S>;Q2<Q1CQ1FQ1EfiO2Q1=Q11Q=kfiO3O2Q1CQ1DfiQ1EO2Q1=Q11Q=kQ1EO3O2O2S><Q1}Q1EfjO2S>=Q11Q2?Q2@Q2>Q;;Q1NO2Q1DQ1EQ;;O2Q1DQ1EQ1NO2S>>Q1DQ1EQ1JQ;?Q1NO2O2pB1000pB1000Q2AQ2CQ2FQ2GQ2>Q1KQ1KQ1LfoO2Q1MQ15O1O2S>?Q7PO2Q1DQ1EQ>?O2Q9>Q1DQ1EQ1JQ1KQ1KQ1LfqO2Q1MQ15O1O2S>@Q7PO2S>AO2S>BpB1000pB1000Q:kQ1KQ1KQ1LfpO2Q1MQ15O1O2S>CQ7PO2Q;3Q1=Q11Q>@Q1KQ:nQ7PQ:oQ>@Q7PO2O2Q>AO2O3pB1000Q:pQ>@Q7PQ25Q5jQ5kO2S>DQ;5eO3Q1CQ>BQ1FQ>AQ7PO2O2Q5og01j@S>EQ1KQ1KQ1LfrO2Q1MQ15O1O2S>FQ7PO2S>GeQ>GQ:kQ1KQ1LfsO2S>HQ1NO2Q:mQ1=Q11Q1KQ1LftO2S>IQ1KQ:nQ1NQ:oQ>IQ1NO2O2Q1JQ>IQ1NO2S>JO2O3pB1000Q:pQ>IQ1NQ>DQ:qeO3Q1CQ1DQ1EQ>JO2Q1FQ>JQ1NO2O2Q5oQ>EQ1KQ1LfuO2S>KQ1NO2S>LeQ>LQ;AQ;DQ:pQ1WQ1YQ>DQ60eO3Q1wQ5oQ>EQ1WQ1YO2S>MeQ>MQ11Q11Q2WQ2IO1Q2XQ2IO1Q6UQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;oQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2nQ2rQ9UO4Q2oO7S>NO6Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ6VQ1eQ2aO1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ:HQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q:GQ2iQ2lO4Q2oO7O7O8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=Q11Q11Q1=Q11Q2}Q1MQ15O1O3S>OQ5npB1000Q6YQ1CQ1DQ1EQ1Kf2Q1MQ15O1O2S>PO2Q1FQ>Pf3O2O2pB1000pB1000pB112<pB112=f0Q1AfzfJftO4pB212BQ1CQ1DQ1EQ1KfyQ1MQ15O1O2S>QO2Q1FQ>QQ1AO2O2epB2137pB2138pB2139pB213:pB213=pB213>pB213?pB213@pB212TpB212DpB212EpB212PpB212ai3C7__sat24pB213CpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TfIQ:]Q11Q7OQ9TQ7MO2S>RQ:~Q:cQ9TQ:dQ=uQ=tQ=xQ=wQ27fgO1Q=yQ28Q29Q>8Q>9Q>:Q11Q>;Q><Q>=Q11Q:epB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO3O4Q1=Q11Q:~Q>RO3Q5dQ11Q;0Q11Q1IQ:hO1Q1IQ1=Q11Q1JQ1KQ1LQ1KffQ1MQ15O1O2O2S>SQ1NO2S>TQ1EO3O1pB112`pB012VQ1IQ1=Q11Q;0Q1EO3O1Q:kQ1KQ1LQ1KfeQ1MQ15O1O2O2Q1NO2Q:mQ1=Q11Q>SQ1KQ:nQ1NQ:oQ>SQ1NO2O2Q>TO2O3pB1000Q:pQ>SQ1NO2Q:qQ1CQ1DQ1EQ1JQ1KQ1LQ=zO2S>UQ1NO2S>VO2Q1FQ>VQ1NO2O2pB1000Q:tQ>UQ1NO2Q:uQ1CQ1FQ1NQ1JQ1KQ1LQ=}O2S>WQ1NO2S>XO2Q1DQ>XQ1EO2O2pB1000Q:xQ>WQ1NO2Q:lQ1=Q11Q:oQ1KQ1LQ1KfiQ1MQ15O1O2O2S>YQ1NO2Q1EO3pB1000Q:zQ>YQ1NO2Q:lQ1=Q11Q1JQ1KQ1LQ1KfjQ1MQ15O1O2O2S>ZQ1NO2Q>ZO3pB1000Q:oQ>ZQ1NO2Q11Q1JQ1KQ1LQ1KfkQ1MQ15O1O2O2Q1NO2Q11Q:kQ1JQ;<Q7PO2Q1NO2Q:mQ1=Q11Q;>Q1KQ:nQ1NQ:oQ;>Q1NO2O2Q1JQ;>Q1NO2O2O3pB1000Q:pQ;>Q1NO2Q:qQ1CQ1DQ1EQ1JQ;@Q1NO2S>[O2Q1FQ>[Q1NO2O2pB1000Q:tQ;@Q1NO2Q:uQ1CQ1FQ1NQ1JQ1JQ>?Q7PO2S>\Q1NO2S>]O2Q1DQ>]Q1EO2O2pB1000Q:xQ>\Q1NO2Q:lQ1=Q11Q:oQ1JQ>CQ7PO2S>^Q1NO2Q1EO3pB1000Q:zQ>^Q1NO2Q:lQ1=Q11Q1JQ>AQ1NO2Q>AO3pB1000Q:oQ>AQ1NO2Q11Q1JQ1JQ>FQ7PO2Q1NO2Q11Q:kQ1KQ>HQ1MQ15O1O2Q7PO2Q;3Q1=Q11Q1KQ>IQ1MQ15O1O2S>_Q1KQ:nQ7PQ:oQ>_Q7PO2O2Q1JQ>_Q7PO2O2O3pB1000Q:pQ>_Q7PO2Q;5Q1CQ1DQ1EQ1JQ1KQ>KQ1MQ15O1O2S>`Q7PO2S>aO2Q1FQ>aQ7PO2O2pB1000Q:tQ>`Q7PO2Q;8Q1CQ1FQ7PQ1JQ1KQ;MQ1MQ15O1O2S>bQ7PO2S>cO2Q1DQ>cQ1EO2O2pB1000Q:xQ>bQ7PO2Q;2Q1=Q11Q:oQ1KQ;NQ1MQ15O1O2S>dQ7PO2Q1EO3pB1000Q:zQ>dQ7PO2Q;2Q1=Q11Q1JQ1KQ;OQ1MQ15O1O2S>eQ7PO2Q>eO3pB1000Q:oQ>eQ7PO2Q11Q1JQ1KQ;QQ1MQ15O1O2Q7PO2Q11Q;AQ;DQ;EQ;FQ;GQ;HQ;IQ;JQ;KQ;LQ;CQ11Q1ZQ11Q:kQ1KQ1Lp+01BO2Q1NO2Q:mQ1=Q11Q1KQ1Lp+01CO2S>fQ1KQ:nQ1NQ:oQ>fQ1NO2O2Q1JQ>fQ1NO2O2O3pB1000Q:pQ>fQ1NO2Q:qQ1CQ1DQ1EQ1JQ1KQ1Lp+01DO2S>gQ1NO2S>hO2Q1FQ>hQ1NO2O2pB1000Q:tQ>gQ1NO2Q:uQ1CQ1FQ1NQ1JQ1KQ1Lp+01EO2S>iQ1NO2S>jO2Q1DQ>jQ1EO2O2pB1000Q:xQ>iQ1NO2Q:lQ1=Q11Q:oQ1KQ1Lp+01FO2S>kQ1NO2Q1EO3pB1000Q:zQ>kQ1NO2Q:lQ1=Q11Q1JQ1KQ1Lp+01GO2S>lQ1NO2Q>lO3pB1000Q:oQ>lQ1NO2Q11Q1JQ1KQ1Lp+01HO2Q1NO2Q11Q1zQ3<Q1>p+01IO1Q1oO2Q1FQ1}Q1Ep+01IO2Q1pO2S>mQ20Q10Q11Q3<Q1lQ1FQ3?Q1>p+01IO1Q22p+01IO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24p+01Ip+01IQ25Q11p+01IO2O<Q1oQ1pQ3@O<fyO4Q>mQ1zQ1=Q10Q1>Q1?Q1Ap+01JO2S>nO1S>oQ2Qp+01LO1O3Q1=Q11Q1}Q1EQ>nO2Q1KQ1lp+01LO1Q1MQ15O1O2O3S>pQ20Q10Q11Q1=Q10O1Q1lQ1=Q11O1Q21Q>oQ22Q>nO1Q23Q11Q10Q11Q11Q1>Q11f0pB0127Q1lQ22Q24Q>nQ>nQ25Q11Q>nO2O<Q2Qp+01LO1Q3DQ1lp+01LO1O1Q23Q10Q10Q11Q11Q2QQ1lQ1lQ3DQ3Ep+01LQ1lp+01LO1Q25Q11Q1lp+01LO1O2O<O<p+01EO4Q>pQ27p+01MO1Q1DQ1EQ1lp+01MO1O2Q28Q29Q2:Q1EQ1?Q1Ap+01MO2S>qO2Q2<Q1CQ1FQ1EQ>qO2Q1=Q11Q1}Q1EQ>qO2S>rQ>qO3O2Q1CQ1DQ>qQ1EO2Q1=Q11Q>rQ1EO3O2O2Q1}Q1EQ1?Q1Ap+01NO2O2Q11Q2:Q1Ep+01OO2Q2<Q1CQ1FQ1Ep+01OO2Q1=Q11Q1}Q1Ep+01OO2S>sp+01OO3O2Q1CQ1Dp+01OQ1EO2Q1=Q11Q>sQ1EO3O2O2Q1}Q1Ep+01PO2Q11Q2AQ2CQ2FQ2Gp-0p-0Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q2HQ2IQ;\Q2KQ11Q2NQ11Q2PQ;gO3Q2KQ11Q2NQ11Q2PQ>3O3S>tQ2KQ11Q;dQ2KQ11Q;eQ2MO3O3O3O3Q;\Q2KQ11Q2LQ11Q2QQ;fO1O2Q2KQ11Q;bQ2KQ11Q;cQ2KQ11Q>tQ:WO3O3O3O3Q;iO2O2Q2WQ2IO1O3Q2XQ2IO1Q;jQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;nQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;tQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;lQ1eQ2aO1Q2dQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2hQ2sQ;vO4Q2oO7Q2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q;vQ2iQ;kO4Q2oO7O7O8Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;wQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;xQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;oQ2_Q11O1Q2`Q2aQ2aQ2bQ;yO6Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;oQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q2jQ11Q:YQ2lO3Q2rQ9UO4Q2oO7O6Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;zQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ;{Q1eQ2aO1Q;oQ2_Q11O1Q2`Q2aQ2aQ2bQ;|O6O8O8O8O8O8O8O8O8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=pB012>pB012cpB012dpB012epB012fpB012gpB012hpB012ipB012?pB012@p-0p-0Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q;~Q<0Q:qQ1CQ1DQ1Ef8O2Q1Ff8Q1NO2O2pB1000Q<1Q1=Q11f;Q1KQ:nQ1Nf<O2f9O2O3pB1000Q<3Q<4Q5npB1000S>uQ1=Q11Q1?f8f7O2Q1MQ15O1O3Q5npB1000Q>uQ1CfCQ1Ff9f:O2O2Q<5pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112cpB112dpB112epB112fpB112gpB112hpB112ipB112?pB112@f0Q1DQ1Ep+01TO2Q<6fJfQfIfXfPQ1Lf;Q1Ap+01TfWf@fOfUfVf]f^fcp+01Lp+01NOEpB212BpB212jpB212kpB212lpB212mpB212npB212opB212SpB212HpB212IpB212opB212ppB212qpB212rpB212spB212tpB212upB212vpB212wpB212xpB212RpB212GpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB2131pB2132pB2133pB2134pB2135pB2136pB2137pB2138pB2139pB213:pB213;pB213<pB213=pB213>pB213?pB213@pB212TpB012`Q7OQ9sQ7MO2f0O6pB212Tf=O1O9Q=]f0O6pB212TQ9rf0O6pB212TQ1KQ9PQ1qO2f0O6pB212TpB213ApB212TpB213ApB213ApB213ApB212TpB013AQ1=Q2zQ<aQ40O3Q<dQ<cQ3TQ11Q<bQ11Q1=Q2zQ<fQ40O3pB012Vf1Q1MQ15O1f0O6Q1=Q2zQ<gQ40O3Q5dQ11Q<eQ11Q1=Q2zQ<hQ40O3pB012Vf0Q9nQ<rO6Q1=Q2zQ<sQ40O3Q<tQ1=Q2zQ<vQ40O3Q1=Q2zQ<wQ2{O3pB1000Q1=Q2zQ<uQ2{O3S>vQ1=Q2zQ<yQ40O3pB1000g03L>Q<uO1f0O4Q>vQ6:Q6;Q<{Q<|Q<~Q<}Q=2Q=1Q27fdO1Q=3Q28Q29Q=5Q=7Q=9Q11Q=:Q=<Q==Q11Q2?Q2@Q2AQ2CQ2FQ2GQ9YQ9]Q=>pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TQ1=Q11Q:|Q9@O3Q5dQ11Q=@Q11Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ9qQ1qO2O2S>wO2Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q9cQ=AQ=DO4O4Q1fQ49Q1<Q=FQ4KQ49Q1<Q9iQ4NQ=GO4O4O4p,1FQ8np,2fcQ1fp,1mQ1gQ1QO1O7O3pB012VQ=IQ=HQ=LQ=KQ27feO1Q=MQ28Q29Q=NQ=OQ=QQ11Q=RQ=SQ=TQ11Q2?Q2@Q2AQ2CQ2FQ2GQ9uQ9wf0fmQ1AO2pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TQ1=Q11Q1?Q1AQ=?O2Q1KQ<nQ2OQ15O1O2O3Q5dQ11Q=lQ11Q1PQ1QQ1RQ1SQ49Q1<Q49Q1<Q49Q1<Q49Q1<Q49Q1<Q4;Q39Q1<Q1UQ1;Q1KQ9RQ1qO2O2O2Q4:O4Q4<Q4=O4Q4>Q4?O4Q4@Q49Q1<Q49Q1<Q49Q1<Q4:Q39Q1<Q=qO2Q4:O4Q4AQ4BO4Q=YQ=\O4O4Q1fQ49Q1<Q:1Q4KQ49Q1<Q49Q1<Q4LQ39Q1<Q1UQ1;Q=XO2O2Q4MO4Q4NQ:2O4O4O4p,1FQ8np,2fcQ1fp,1mQ1gQ1QO1O7O3pB012VQ:3Q=UfaQ=CQ1UQ1;Q7tQ7uQ1EQ=lO2S>xO1O2S>yQ>wQ1\Q1UQ1;Q7OQ1JQ=VQ7PO2Q7MO2O2Q=_Q=^Q=cQ=aQ27ffO1Q=dQ28Q29Q=eQ=fQ=hQ11Q=iQ=jQ=kQ11Q2?Q2@Q2AQ2CQ2FQ2GQ:IQ:Jf0Q1AfnfhO3pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TfHQ:KQ1=Q11Q1@Q1;Q>yO2Q1EO3Q1=Q2zQ>xQ40O3S>zO2Q:Mp-0Q:KQ:NQ1=Q11Q1@Q1;Q=pO2Q1EO3Q1=Q2zQ=oQ40O3S>{f0Q1=Q11Q=WQ1AO3S>|Q>|Q:Sp-0Q>|O2S>}O9pB012bQ:UQ>xO1Q:KQ>zQ1DQ=lQ1EO2O2Q:Mp-0Q:KQ:NQ>{Q1DQ=mQ1EO2f0Q>|Q>|Q>}O9pB012bQ:VQ1EQ=lO2Q=_Q=^Q=cQ=aQ27ffO1Q=dQ28Q29Q=eQ=fQ=hQ11Q=iQ=jQ=kQ11Q2?Q2@Q2AQ2CQ2FQ2Gp-0Q11Q11Q2WQ2IO1Q2XQ2IO1Q6UQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q8JQ2rQ9UO4Q2oO7Q1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ8DQ8GO7Q1eQ2aO1Q:ZO8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=pB012?p-0Q11Q11Q1=Q11Q9vQ1MQ15O1O3Q1Cf3Q8NO2Q:\pB1000pB1000pB112<pB112=pB112?f0Q1DQ1EfnO2fnQ1Af>fhO5pB212BpB212DpB212EpB212PpB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO2O2Q=_Q=^Q=cQ=aQ27ffO1Q=dQ28Q29Q=eQ=fQ=hQ11Q=iQ=jQ=kQ11Q2>Q>ZQ1NO2Q1DQ1EQ>ZO2Q>>Q1DQ1EQ1JQ1KQ1LQ1KflQ1MQ15O1O2O2Q1NO2O2pB1000pB1000Q2?Q2@Q2AQ2CQ2FQ2Gp-0p-0Q11Q11Q2WQ2IO1Q2XQ2IO1Q6UQ2]Q11O1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ>NQ1eQ2aO1Q2^Q2_Q11O1Q2`Q2aQ2aQ2bQ2dQ2_Q11O1Q2`Q2aQ2aQ2bQ8DQ2wO7Q1eQ2aO1Q2cQ2_Q11O1Q2`Q2aQ2aQ2bQ2eQ2_Q11O1Q2`Q2aQ2aQ2bQ2fQ11Q:GQ2rQ2lO4Q2oO7Q2uO7O8O8Q2yQ2|pB2129pB212:pB212;pB012<pB012=pB012?pB012@p-0p-0Q11Q11Q>OQ1Cf3Q6XO2Q2<Q1=Q11Q>Pf3O3f5O2pB1000pB1000pB112<pB112=pB112?pB112@f0Q1=Q11Q1JQ1KQ1LQ1KfoQ1MQ15O1O2O2Q1NO2Q1EO3Q1DQ1EfoO2Q1Afof?fiO6pB212BpB212DpB212EpB212PpB212apB212QpB212RpB212FpB212GpB212SpB212HpB212IpB212TO;Q=Ef0O6pB212TQ9Qf0O6pB212TpB213ApB212TpB213ApB213ApB213ApB212TpB013An0112O01020101f0O1pB213Ai3D2b0pB213DOBOBi3E3sfEpB213EpB212`pB212TpB212`pB212`pB212TpB012`n0112O01020101f0O1pB212`pB213DOBOBpB213EOBpB213EOBpB213EOBpB213Ei3F3HN1pB213FpB212YpB212TpB212YpB212YpB012Yn0112O01020101f0O1pB212YpB213DOBOBpB213EOBpB213Ei3G2RDpB213Gi3H1HpB213Hi3I2HnpB013IpB012Of1f0O2n2001000010121127000pB212[pB212JpB012KpB012LpB012MpB012NpB0120pB0121pB0122pB0123pB0124i3J2IHpB013JpB0125f0O4pB0125o").
Qed.

  
  Lemma memchr_body :
    evt psegs POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 0x27a6c) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1 (kr_t_Str_memset ()) [] "p%1p%2p%3p%4p%5p%6p'2g006>g002YS10g0034S11g003PS12g003nS13g0011S14g001OS15Q15Q15Q15Q15Q15g0024S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<p,2a0O2S1=O2S1>Q10Q11g007hS1?Q1=g008ES1@g008eg000NS1AQ14Q18O1O1p,3bufO2S1BO1S1CO2g009ES1Dg009bS1EQ15Q16O1O1S1FQ1EQ1;O1S1GO2S1HO2S1IQ10Q10Q11Q12Q13Q1<p,2a2O2S1JO2g00:@S1KQ1JQ1HO2S1LO2Q10Q11Q12g00:\S1MQ13Q1<p,2a1O2S1NQ1EQ15Q15Q1;O1O1S1OO1S1PO2S1QO2S1RQ1KQ1QQ1PO2O2S1SO2O2O2g03L`p,2a1O1g03N9Q1NO1g00;<S1TQ1AQ1<O1S1Ug031_S1Vp,2a1g00>9S1WQ14Q15Q15g00>aS1XQ16O1O1S1YO1S1ZO1S1[g00?FS1\Q1[Q1EQ1XQ1XQ1XQ1XQ1XQ1XQ1XQ16O1O1S1]O1S1^O1O1O1O1S1_O1S1`g00?iS1aQ1[Q1`O2O3S1bO2O2Q1Ug00@\S1cQ1Uf0g00=6S1dQ1<g033;S1eQ1NQ1`O2S1fO2S1gO3i201bpB0120g00A6S1hQ1UQ1gO2Q1cQ1UQ1gQ1gO3eg00CTS1ig035;S1jp,2a1g00DhS1kQ1[Q1<Q1bO3O3S1lg035gS1mp,2a1Q1[Q1bO3O6Q1cQ1UQ1lQ1gQ1UeO3g00G1S1ng00HOS1og00Idp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,1Fp,2fcp,2a0p,2a1p,2a2p,3bufp,1mOGS1pg00KKS1qp,2rap,2spp,2gpp,2tpp,2t0p,2t1p,2t2p,2s0p,2s1p,2a0p,2a1p,2a2p,2a3p,2a4p,2a5p,2a6p,2a7p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ1dQ1<Q1EQ15Q15Q1XQ1XQ15Q1XQ1XQ15Q15Q1XQ15Q1XQ1XQ1XQ1XQ17O1O1O1O1O1O1O1S1rO1O1O1S1sO1O1O1O1O1O1O2S1tp,2fcg00L^S1uQ1UO1S1vp,1mg00M@S1wQ1oO1Q1\Q14Q1:O1S1xQ1EQ1XQ1XQ15Q15Q1XQ15Q15Q1XQ1XQ15Q1XQ15Q1XQ1XQ1XQ1XQ1XQ15Q1XQ15Q1_O1O1O1O1O1S1yO1O1O1O1O1O1O1O1S1zO1O1O1O1O1O1O1O1S1{Q1aQ1xQ1{O2O3S1|g00N]S1}Q1jQ1\Q14Q1XQ15Q16O1O1S1~O1S20Q1EQ1XQ1~O1O1S21Q1aQ20Q1EQ1zO1O2O3Q1\Q20Q21Q1aQ20Q1EQ1yO1O2O3Q1bO4S22Q1EQ17O1S23g00OIS24g00P\S25Q1UQ25Q1UQ25Q1UQ25Q1UQ25Q1UQ25Q1Ug00QIQ1UO1S26g00R6S27Q1Up,2t6O2Q26O4S28Q27Q1Up,2a5O2Q26O4Q27Q1Up,2t2O2S29Q25Q1UQ26Q27Q1Up,2s7O2Q26O4S2:O4S2;Q27Q1Up,2gpO2S2<Q25Q1UQ25Q1UQ26Q27Q1Up,2s3O2Q26O4S2=Q27Q1UQ1gO2Q25Q1UQ26Q27Q1Up,3s11O2Q26O4S2>O4O4Q27Q1Up,2raO2S2?Q25Q1UQ25Q1UQ25Q1UQ26Q27Q1Up,2a7O2Q26O4Q27Q1Up,2s1O2Q25Q1UQ26Q27Q1Up,2s9O2Q26O4O4S2@Q27Q1Up,2t0O2S2AQ25Q1UQ25Q1UQ26Q27Q1Up,2s5O2Q26O4S2BQ27Q1Up,2a3O2Q25Q1UQ26Q27Q1Up,2t4O2Q26O4S2CO4O4S2DO4Q1vQ25Q1UQ25Q1UQ25Q1UQ25Q1UQ26Q27Q1Up,2a6O2Q26O4Q27Q1Up,2s0O2S2EQ25Q1UQ26Q27Q1Up,2s8O2Q26O4S2FO4S2GQ27Q1Up,2tpO2S2HQ25Q1UQ25Q1UQ26Q27Q1Up,2s4O2Q26O4S2IQ27Q1Up,2a2O2Q25Q1UQ26Q27Q1Up,2t3O2Q26O4S2JO4S2KO4S2LQ27Q1Up,2spO2S2MQ25Q1UQ25Q1UQ25Q1UQ26Q27Q1Up,2s2O2Q26O4S2NQ27Q1Up,2a0O2Q25Q1UQ26Q27Q1Up,3s10O2Q26O4S2OO4S2PQ27Q1Up,2t1O2S2QQ25Q1UQ25Q1UQ26Q27Q1Up,2s6O2Q26O4S2RQ27Q1Up,2a4O2Q25Q1UQ26Q27Q1Up,2t5O2Q26O4S2SO4O4O4S2TO4p,1FQ1dQ1<Q1EQ15Q15Q15Q15Q1XQ1sO1S2UO1S2VO1O1O1O1O2S2Wp,2fcQ1vp,1mQ1wQ1oO1O7Q1hg00RXS2XQ1AQ1xO1S2YO1S2ZQ27Q2YQ1|O2S2[O2Q1cQ2Zg00S:S2\Q1oQ1tO2Q2[O3dQ1hg00T<S2]g00T\S2^O2S2_Q1cQ2]g00U<S2`Q1|O1Q2^O3dQ1hQ2Xg00V<g00V\S2ag0000S2bO2S2cO1S2dQ27Q2cg00WHS2eQ2aQ2bQ22Q23O4O2S2fO2Q1cQ2dg00WhS2gQ1|O1Q2fO3dg00XYS2hQ1UQ1Ug00Z4S2ig00[<S2jQ24Q25Q1UQ25Q1UQ25Q1UQ2;Q2<Q25Q1UQ2=Q27Q1Uf0O2S2kQ2>O4O4Q2?Q2DO4Q1vQ2TO4p,1FQ2Wp,2fcQ1vp,1mQ1wQ1oO1O7O2i211tpB0121Q1lQ1gf0O5Q1TQ2bQ1MQ1NQ1DQ1FQ1EQ18O1S2lO2S2mO2S2nQ2bQ1cQ2bQ1Qf0O3i221zpB0122Q1hQ2bQ2nO2Q1eQ1Ng00=\S2oQ2mQ1EQ16O1O2O2g03DoS2pQ1NQ2lg00h9Q1BO1S2qQ11Q12Q1CO2S2rg00h^S2sQ1NQ1PO2S2tQ11Q12Q1NO2Q11Q12Q1PO2Q1RpB1000pB1000S2ug00iOQ1FQ1GO2S2vQ1KQ12Q1FO2Q11Q12Q1GO2Q1KQ12Q1HO2S2wpB1000pB1000S2xQ11Q12Q1FO2S2yg00j7S2zg00jSQ1FQ1Gf1O3pB0000i232HapB0123S2{Q2yQ2zQ11Q12Q1HO2pB1000pB1123S2|g00okS2}g00kWS2~O1g010KS30Q2~O1g011gS31Q2bO1g012ES32Q2bO1g016YS33g013GS34Q2bO1g0142S35g014QS36Q36g0151S37g017=S38Q2bg019US39Q2bQ12O2S3:g01:XS3;Q39Q2bQ2lO2O4g01:8S3<O7g01;bQ34Q2bO1Q37O2S3=g01<Df0f2Q1hQ2]g00cdS3>O2Q1cQ2]g01=6f0f2O2Q3>O3dg01=bQ2bQ12f1O3O4S3?i244__ffpB2124i258__varmappB2125i265__witpB2126Q11Q12Q2lO2S3@f0i277__arithpB2127i287__sat12pB2128i297__sat13pB2129i2:7__sat14pB212:i2;4cstrpB212;O3O6Q1cQ2bQ1QQ1fO3g00daS3AQ2bQ1QQ2bg00bRS3BQ1oQ1pQ24Q25Q1UQ25Q1UQ25Q1UQ2;Q2<Q25Q1UQ2=Q27Q1UQ1dQ1<f0O2O2S3CQ2>O4O4Q2?Q2DO4Q1vQ2TO4p,1FQ2Wp,2fcQ1vp,1mQ1wQ1oO1O7O3pB0122Q1TQ1UQ1Vp,2a0Q1WQ1[Q1\Q1[Q1EQ1]O1S3DQ1aQ1[Q3DO2O3S3EO2O2Q1UQ1cQ1Uf0Q1dQ1<Q1eQ1=Q3DO2S3FO2S3GO3pB0120Q1hQ1UQ3GO2Q1cQ1UQ3GQ3GO3eQ1iQ1jp,2a0Q1kQ1[Q1<Q3EO3O3S3HQ1mp,2a0Q1[Q3EO3O6Q1cQ1UQ3HQ3GQ1UeO3Q1nQ1oQ1pQ25Q1UQ25Q1UQ25Q1UQ2;Q2<Q25Q1UQ2=Q27Q1UQ1dQ1<Q1QO2S3IO2Q2>O4S3JO4S3KQ2?Q2DO4Q1vQ2TO4p,1FQ2Wp,2fcQ1vp,1mQ1wQ1oO1Q1\Q1xQ1EQ1XQ1XQ15Q15Q1XQ15Q15Q1XQ15Q1XQ1XQ15Q1XQ1XQ1XQ15Q1XQ15Q1XQ15Q1]O1S3LO1O1O1O1S3MO1O1O1O1O1O1O1O1S3NO1O1O1O1O1O1O1O1S3OQ1aQ1xQ3OO2O3S3PQ1}Q1jQ1\Q20Q1EQ1XQ1YO1S3QO1S3RQ1aQ20Q1EQ3NO1O2O3Q1\Q20Q1EQ15Q1~O1S3SO1S3TQ1aQ20Q1EQ3MO1O2O3Q3EO4S3UQ23Q24Q25Q1UQ25Q1UQ3KQ2?Q25Q1UQ2@Q2AQ25Q1UQ2BQ27Q1UQ3GO2Q2CO4O4S3VO4S3WQ1vQ2TO4S3Xp,1FQ1dQ1<Q1EQ15Q15Q1XQ2VO1O1O1O1O2S3Yp,2fcQ1vp,1mQ1wQ1oO1O7Q1hQ2ZQ27Q2YQ3PO2S3ZO2Q1cQ2ZQ2\Q1oQ2WO2Q3ZO3dQ2_Q1cQ2]Q2`Q3PO1Q2^O3dQ1hQ2dQ27Q2cQ2eQ2aQ2bQ3UQ23O4O2S3[O2Q1cQ2dQ2gQ3PO1Q3[O3dQ2hQ1UQ1UQ2iQ2jQ24Q25Q1UQ25Q1UQ3KQ2?Q25Q1UQ2@Q2AQ25Q1UQ2BQ2kQ2CO4O4O4Q1vQ2TO4p,1FQ3Yp,2fcQ1vp,1mQ1wQ1oO1O7O2pB0121Q3HQ3Gf0O5Q1TQ1Ug037ES3\g00_iS3]p,2a2O2Q1UQ1cQ1Uf0Q1dQ1<g038aS3^g02L0S3_Q12Q1JO2S3`O1O2S3aO3pB0120S3bQ1TQ1UQ1dQ1<Q3^Q3_Q13Q1<Q1dQ1<Q12O2S3cO2S3dQ1JO2O1O2S3eQ3bQ1TQ2bQ12Q2bQ1cQ1UQ1dQ1<Q3^Q3_f0Q1JO2O1O2Q3aO3pB0122Q1hQ1UQ3aO2Q3dg00e=S3fQ12g00faQ12Q2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|Q2}Q2~O1Q30Q2~O1Q31Q2bO1Q32Q2bO1g015QS3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3;Q3:O4Q3<O7S3hQ33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:g018KS3ig0192Q2bQ39Q2bQ1FO2Q1<O3S3jO4Q3<O7O7Q3=Q3?pB2124pB2125pB2126Q10Q11Q12Q12O2S3kQ2wO2f0pB2127pB2128pB2129pB212:pB212;O2O2O6Q1cQ1UQ3eQ3aO3eQ3\Q3cp,2a2O2g039>Q3cp,2a2O2O6Q1ig03:ZS3lQ3]p,2a2O3S3mg03;FQ3]p,2a2O2O6Q1cQ1UQ3mQ3aQ1UeO3Q1nQ1oQ1pQ3Xp,1FQ3Yp,2fcQ1vp,1mQ1wQ1oO1Q1\Q1xQ1EQ1XQ1XQ15Q15Q1XQ1XQ15Q15Q1XQ1XQ1XQ15Q1XQ1XQ15Q15Q15Q15Q15Q15Q1ZO1O1O1O1O1S3nO1O1O1O1O1O1O1O1S3oO1O1O1O1O1O1O1O1S3pQ1aQ1xQ3pO2O3S3qg03<dQ3lQ1\Q20Q1EQ3LO1Q1aQ20Q1EQ3oO1O2O3Q1\Q20Q12Q1aQ20Q1EQ3nO1O2O3Q1\Q20Q1EQ1ZO1S3rQ1aQ20Q3rO2O3O4S3sQ23Q24Q25Q1UQ3WQ1vQ25Q1UQ2LQ2MQ25Q1UQ2PQ2QQ25Q1UQ2RQ27Q1UQ3aO2Q2SO4S3tO4S3uO4S3vO4S3wp,1FQ1dQ1<Q1EQ15Q15Q15Q1XQ2UO1S3xO1O1O1O1S3yO2S3zp,2fcQ1vp,1mQ1wQ1oO1O7Q1hQ2ZQ27Q2YQ3qO2S3{O2Q1cQ2ZQ2\Q1oQ3YO2Q3{O3dQ2_Q1cQ2]Q2`Q3qO1Q2^O3dQ1hQ2dQ27Q2cQ2eQ2aQ2bQ3sQ23O4O2S3|O2Q1cQ2dQ2gQ3qO1Q3|O3dQ2hQ1UQ1UQ2iQ2jQ24Q25Q1UQ3WQ1vQ25Q1UQ2LQ2MQ25Q1UQ2PQ2QQ25Q1UQ2RQ2kQ2SO4O4O4O4p,1FQ3zp,2fcQ1vp,1mQ1wQ1oO1O7O2pB0121Q3mQ3af0O5Q1nQ1oQ1pQ3wp,1FQ3zp,2fcQ1vp,1mQ1wQ1oO1Q1\Q1xQ1EQ1XQ1XQ15Q15Q15Q1XQ1XQ15Q15Q15Q1XQ1XQ15Q15Q15Q1XQ15Q1XQ1XQ1;O1O1O1S3}O1S3~O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S40Q1aQ1xQ40O2O3S41g00\CS42g00\oS43Q1\Q20Q3RQ1aQ20Q1EQ3~O1O2O3Q1\Q20Q12Q1aQ20Q1EQ1:O1O2O3S44Q1\Q14Q3QO1S45Q1EQ15Q15Q3LO1O1O1S46Q1aQ45Q46O2O3S47O4S48Q23Q24Q3wp,1FQ2]Q1Ug00]aS49Q1<Q3GQ3cO3S4:Q1dQ1<Q1EQ15Q15Q15Q15Q1XQ1XQ15Q1XQ1rO1O1S4;O1O1O1O1O1O1O1S4<O2S4=Q1dQ1<Q1EQ15Q15Q1XQ3xO1O1O1O1S4>O2S4?n0100000020000S4@p,2fcQ1vp,1mQ1wQ1oO1O7Q1hQ2ZQ27Q2YQ41O2S4AO2Q1cQ2ZQ2\Q1oQ3zO2Q4AO3dQ2_Q1cQ2]Q2`Q41O1Q2^O3dQ1hQ2dQ27Q2cQ2eQ2aQ2bQ48Q23O4O2S4BO2Q1cQ2dQ2gQ41O1Q4BO3dg00^NS4CQ1UQ2iQ2jQ24Q3wp,1Ff0p,2fcQ1vp,1mQ1wQ1oO1O7O2i2<1ypB012<S4DQ2]Q1UQ49Q1<Q3GQ3]O3g00`NS4EQ1<Q3zQ1kQ45Q1<Q47O3O3Q4EQ1<Q3zQ1dQ1<Q23O2S4FO3n0100000020101Q4@g00a3S4GQ4:Q3yQ4<Q4>Q23Q45Q47Q1hQ2bQ4<O2S4HQ1hQ2bQ4>O2O9O4Q4:Q2]Q1hQ2]f0O2S4IQ1cQ2]Q4:f0O3S4JQ2]Q4JQ3BQ1oQ1pQ24Q3wp,1FQ2]Q1Uf1Q4=Q4?n0100000020000p,2fcQ1vp,1mQ1wQ1oO1O7O3i2=3KalpB112=f1Q1cQ2]Q4:Q3>O3Q1hQ2bQ12O2Q1cQ2bQ12Q3dO3S4KdS4LQ4KQ1TQ2bQ3dQ2bQ1cQ2]g00dDS4MQ13Q1<Q3GO2S4Nf0O2S4OQ3>O3pB0122f1Q12f0O6Q1cQ2]Q4MQ4NQ12O2S4PQ3>O3Q3AQ2bQ4NQ2bQ1cQ2]Q4Mf0Q12O2S4QQ3>O3pB0122f0Q3FQ3fQ3Fg03=PQ1=Q3DQ2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|Q2}Q2~O1Q30Q2~O1Q31Q2bO1Q32Q2bO1Q3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3;Q39Q2bQ3DO2S4RO4Q3<O7Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ4RQ3iQ3jO4Q3<O7O7Q3=Q3?pB2124pB2125pB2126Q10Q11Q12Q3DO2Q1KQ3DQ1HO2O2f0pB2127pB2128pB2129pB212:pB212;O3O2S4SO6Q1cQ2]Q4MQ3FQ12O2S4TQ3>O3Q2bQ2bQ10Q1cQ2]Q4Mf1f0O2S4UQ3>O3Q1cQ2bf2f1O3S4VpB1000S4WQ1cQ2bf1f0O3S4XQ1cQ2]Q4Mf2f1O2S4YQ3>O3S4ZpB1000Q4ZQ1cQ2bf3f2O3S4[pB1000g01>Af1f0O2f1n2001000000120000000i2>1mpB012>i2?1npB012?S4\Q2bQ2bQ4WpB112>pB112?S4]f0Q3FQ12f1O3S4^Q1cQ2bQ3FQ12O3S4_g03OPS4`Q1oQ1pQ24Q3wp,1FQ4=p,2fcQ1vp,1mQ1wQ1oO1O7S4aQ24Q1qp,2rap,2spp,2gpp,2tpp,2t0p,2t1p,2t2p,2s0p,2s1Q1dQ1<Q1?Q1=Q12O2S4bO2S4cQ3IQ1dQ1<Q2oQ1JQ12O2S4dO2S4eQ3GQ3ap,2a5p,2a6p,2a7p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ4=p,2fcQ1vp,1mQ1wQ1oO1O7S4fQ1TQ1Up,2a0Q1UQ1cQ2jQ4aQ24Q25Q1UQ3WQ1vQ25Q1UQ25Q1UQ2GQ2HQ25Q1UQ2IQ27Q1UQ4eO2Q2JO4S4gO4Q2MQ25Q1UQ25Q1UQ2NQ2kQ2OO4Q2QQ3tO4S4hO4O4p,1FQ4=p,2fcQ1vp,1mQ1wQ1oO1O7O3pB0120Q1TQ2bQ1JQ2bQ1cQ2jQ4aQ24Q25Q1UQ3WQ1vQ25Q1UQ25Q1UQ2GQ2HQ25Q1UQ2IQ3CQ2JO4S4iO4Q2MQ3uO4O4p,1FQ4=p,2fcQ1vp,1mQ1wQ1oO1O7O3pB0122Q1TQ1Up,2a2Q1UQ1cQ2jQ4aQ24Q25Q1UQ3WQ1vQ25Q1UQ25Q1UQ2GQ2HQ25Q1UQ2IQ2kQ2JO4S4jO4Q2MQ3uO4O4p,1FQ4=p,2fcQ1vp,1mQ1wQ1oO1O7O3pB0120Q1hQ2jQ4aO2Q1dQ1<Q1JO2S4kg03PeS4lp,2a2O1O6Q4dg03RIQ1JO1S4mO6Q4cg03RjS4np,2a0O1O6Q1cQ2jQ4aQ4fO3eS4og03>mS4pQ12p,2t0Q3GQ3ap,2a5p,2a6p,2a7Q2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|p-0p-0p-0p-0Q2bQ2}Q2~O1Q30Q2~O1g011IS4qQ2bf1O2S4rQ32Q2bO1g012cS4sQ34Q2bO1Q35Q36Q36Q37Q3gQ34Q2bO1Q35Q36Q36Q37g0165S4tQ34Q2bO1Q35Q36Q36Q37f3O6Q3gQ34Q2bO1Q35Q36Q36Q37Q4tQ34Q2bO1Q35Q36Q36Q37f4O6S4uQ3gQ34Q2bO1Q35Q36Q36Q37Q3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3;g017hS4vQ2bQ16O2S4wO4Q3<O7S4xQ4tQ34Q2bO1Q35Q36Q36Q37f5O6S4yO7Q4tQ34Q2bO1Q35Q36Q36Q37f6O6S4zO7O7O7S4{Q1uQ36O1Q3gQ34Q2bO1Q35Q36Q36Q37Q3hQ4xO7O8Q3=Q3?pB2124pB2125pB2126i2@4__x1pB012@i2A4__p1pB012Ai2B4__p2pB012Bi2C4__p3pB012Ci2D4__p4pB012DS4|p-0p-0p-0p-0Q2bQ10f1Q10f2Q10Q10Q11Q12f0O2f3O2f4O2O2O2Q10Q3kQ11Q12f1O2S4}O2pB1000pB112@pB112ApB112BpB112CpB112DS4~f0Q1SQ1LQ1IQ1>Q1JfBO6pB2127pB2128pB2129pB212:pB212;g03THS50g01l^S51Q1cQ2bQ13Q1<Q3aO2Q12O3S52Q1cQ2]Q3`Q2^O3S53O2g03@ZS54p-0Q51g03ATS55Q52Q53f0Q1cQ2bQ12Q1JO3S56Q56g01NFp-0Q56O2S57O9i2E5lemmapB012ES58g03BEQ3`O1S59Q51Q53Q11Q1JQ12O2S5:O2Q54p-0Q51Q55Q53Q5:f0Q56Q56Q57O9pB012ES5;g02LmQ12Q1JO2S5<Q2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|p-0p-0p-0p-0p-0Q2bQ2bg00k7S5=Q2~g00lCS5>g00loS5?Q2bg01o:S5@Q2bg01ocQ2bg020DQ16O1O2S5Ag00mXS5BQ2bg00nAS5Cg00n`S5DO1O2O3Q5BQ2bQ5DO2S5EO3g00o?S5FO2S5GQ5=Q2~Q5GQ2}Q2~O1O3O3Q30Q2~O1g010kS5HQ2bQ31Q2bO1f1Q5HQ2bQ4qQ2bf2O2S5If2Q31Q2bO1O4O4Q32Q2bO1Q4sQ34Q2bO1Q35Q36Q36Q37Q3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3;Q4vQ2bQ1~O2S5JO4Q3<O7Q4uO7Q1uQ36O1Q4sQ34Q2bO1Q35Q36Q36Q37Q3gQ34Q2bO1Q35Q36Q36Q37Q4yQ3gQ34Q2bO1Q35Q36Q36Q37Q4zQ3gQ34Q2bO1Q35Q36Q36Q37Q3gQ34Q2bO1Q35Q36Q36Q37Q4xQ4tQ34Q2bO1Q35Q36Q36Q37f7O6S5KO7Q4tQ34Q2bO1Q35Q36Q36Q37f8O6O7O7O7Q1uQ36O1g01nVQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ4wQ3;Q3:O4Q3<O7Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:g01T?S5LQ4wO4Q3<O7S5MO7S5NO8O8Q3=Q3?pB2124pB2125pB2126pB012@i2F4__x2pB012FpB012ApB012BpB012CpB012Di2G4__p5pB012Gp-0p-0p-0p-0p-0Q2bQ2bQ10Q4}f2O2Q10f4Q10f5Q10Q10Q4}f6O2f7O2O2O2Q51Q11f2Q12O2Q1cQ2bQ12f2O3S5OO2S5PpB1000pB1000pB112@pB112FpB112ApB112BpB112CpB112DpB112Gf0Q1SQ1LQ1IQ1>Q1KQ1NQ1HO2S5QQ1NQ1JfAfBO9pB2127pB2128pB2129pB212:pB212;O2O2g03D9Q56Q1cQ2bQ1MQ4bQ2lO2S5RQ12O3S5Sg03DSQ2bQ3FQ1MQ1=Q2lO2S5TQ2pQ1=Q1EQ1XQ16O1O1S5UQ2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|Q2}Q2~O1Q30Q2~O1Q31Q2bO1Q32Q2bO1Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3;Q39Q2bQ5UO2O4Q3<O7Q3=Q3?pB2124pB2125pB2126Q11Q12Q5UO2f0pB2127pB2128pB2129pB212:pB212;O3O4S5VQ1cQ2bQ5TQ3FO3S5WQ3AQ2bQ5TQ2bQ1cQ2bf0Q12O3S5XQ5SpB112=pB0122Q1cQ2bQ5TQ12O3S5YQ1TQ2bQ1=Q2bQ1cQ2bQ1Mf0Q2lO2Q12O3S5ZpB0122f0Q4bg00APQ1=O1S5[O6pB012=Q3Ff0O6i2H1HpB212Hf0O1O3O;O6pB212=pB212HpB212=pB212=pB212HpB012=Q1cQ2]Q4:Q2^O3Q4LQ4KQ1TQ2bQ3dQ2bQ1cQ2]Q4OQ2^O3pB0122f1Q12f0O6Q1cQ2]Q4PQ2^O3Q3AQ2bQ4NQ2bQ1cQ2]Q4QQ2^O3pB0122f0Q3FQ4SO6Q1cQ2]Q4TQ2^O3Q2bQ2bQ10Q1cQ2]Q4UQ2^O3g01^4S5\Q4VO1pB1000S5]Q5\Q4XO1Q1cQ2]Q4YQ2^O3S5^pB1000Q5^Q5\Q4[O1pB1000g01^Mf1f0O2f1n2001000000120000000pB012<i2I1xpB012IS5_Q2bQ2bQ5]pB112<pB112IS5`Q4^Q5\Q4_O1Q1nQ1oQ1pQ3wp,1FQ4?p,2fcQ1vp,1mQ1wQ1oO1Q1\Q1xQ1EQ1XQ1XQ15Q15Q15Q1XQ1XQ15Q15Q1XQ15Q1XQ15Q15Q15Q15Q3}O1S5aO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5bQ1aQ1xQ5bO2O3S5cQ42Q43Q1\Q20Q3rQ1aQ20Q1EQ5aO1O2O3Q44Q1\Q45Q1EQ15Q15Q3QO1O1O1S5dQ1aQ45Q5dO2O3S5eO4S5fQ23Q24Q3wp,1FQ2]Q1UQ49Q1<p,2a2Q3cO3S5gQ4=Q1dQ1<Q1EQ15Q15Q15Q15Q15Q15Q4;O1O1S5hO1S5iO1O1O1O1S5jO2S5kn0100000020000S5lp,2fcQ1vp,1mQ1wQ1oO1O7Q1hQ2ZQ27Q2YQ5cO2S5mO2Q1cQ2ZQ2\Q1oQ4?O2Q5mO3dQ2_Q1cQ2]Q2`Q5cO1Q2^O3dQ1hQ2dQ27Q2cQ2eQ2aQ2bQ5fQ23O4O2S5nO2Q1cQ2dQ2gQ5cO1Q5nO3dQ4CQ4DQ2]Q1UQ49Q1<p,2a2Q3]O3Q4EQ1<Q4?Q1kQ45Q1<Q5eO3O3Q4EQ1<Q4?Q4FO3n0100000020101Q5lQ4GQ5gQ4>Q4<Q5jQ23Q45Q5eQ4HQ1hQ2bQ5jO2O9O4Q5gQ2]Q4IQ1cQ2]Q5gf0O3S5oQ2]Q5oQ3BQ1oQ1pQ24Q3wp,1FQ2]Q1Uf1Q4=Q5kn0100000020000p,2fcQ1vp,1mQ1wQ1oO1O7O3i2J2K0pB112Jf1Q1cQ2]Q5gQ3>O3Q4LQ4KQ1TQ2bQ3dQ2bQ1cQ2]Q4MQ1Jf0O2S5pQ3>O3pB0122f1Q12f0O6Q1cQ2]Q4MQ1JQ12O2S5qQ3>O3Q4\Q4]f0Q1JQ12f1O3S5rQ1cQ2bQ1JQ12O3S5sQ4`Q1oQ1pQ4aQ4fQ4oQ4pQ12p,2t0Q3GQ3ap,2a5p,2a6p,2a7Q2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|Q4|Q4~f0Q1SQ1LQ1IQ1>Q1JfIO6pB2127pB2128pB2129pB212:pB212;Q50Q58Q59Q5;Q5<Q2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|p-0p-0p-0p-0Q2bQ2}Q2~O1Q30Q2~O1Q4rQ32Q2bO1Q4sQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ4wQ5LQ3:O4Q3<O7S5tQ1uQ36O1Q4sQ34Q2bO1Q35Q36Q36Q37Q4{Q1uQ36O1Q5NO8O8Q3=Q3?pB2124pB2125pB2126pB012@pB012ApB012BpB012CpB012Dp-0p-0p-0p-0Q2bQ5XQ10f2Q10f3Q10Q10Q4}f4O2f5O2O2O2S5uQ5PpB1000pB1000pB112@pB112ApB112BpB112CpB112Df0Q1SQ1LQ1IQ1>Q1Jf5fIO7pB2127pB2128pB2129pB212:pB212;O2O2Q2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|Q2sQ4bQ2lO2Q11Q12Q4bO2Q3@Q11Q12Q5RO2pB1000pB1000p-0p-0p-0p-0p-0Q2bQ2}Q2~O1Q30Q2~O1Q4rQ32Q2bO1Q4sQ34Q2bO1Q35Q36Q36Q37Q5tQ1uQ36O1Q4sQ34Q2bO1Q35Q36Q36Q37Q4{Q1uQ36O1g02l[S5vQ34Q2bO1Q35Q36Q36Q37Q5MQ5KO7O8O8Q3=Q3?pB2124pB2125pB2126pB012@pB012ApB012BpB012CpB012DpB012Gp-0p-0p-0p-0p-0Q2bQ5XQ5ug01f<S5wQ5Of7O2pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112Gf0Q5SQ1SQ1LQ1IQ1>Q1Jf6fJO8pB2127pB2128pB2129pB212:i2K7__sat15pB212KpB212;O;O6pB212JpB212HpB212JpB212HpB012JQ1cQ2]Q5gQ2^O3Q4LQ4KQ1TQ2bQ3dQ2bQ1cQ2]Q5pQ2^O3pB0122f1Q12f0O6Q1cQ2]Q5qQ2^O3Q5_Q5`Q5rQ5\Q5sO1Q1TQ1Ug00;ZS5xp,2a0Q1WQ1[Q1\Q1[Q1EQ16O1Q1aQ1[Q1EQ16O1O2O3S5yO2S5zO2Q1UQ1cQ1Uf0Q1dQ1<Q1?Q1=Q1EQ16O1O2O2S5{O3pB0120Q1hQ1UQ5{O2Q1cQ1UQ5{Q5{O3eQ1ig00D<S5|p,2a0Q1kQ1[Q1<Q5yO3S5}O3S5~g00ESS60p,2a0Q1[Q5yO3O6Q1cQ1UQ5~Q5{Q1UeO3Q1nQ1oQ1pQ3wp,1FQ5kp,2fcQ1vp,1mQ1wQ1oO1Q1\Q1xQ1EQ1XQ1XQ15Q15Q1XQ15Q15Q1XQ1XQ1XQ1XQ15Q15Q15Q15Q15Q1XQ3SO1O1S61O1O1O1O1O1O1O1O1S62O1O1O1O1O1O1O1O1S63Q1aQ1xQ63O2O3S64Q1}Q5|Q1\Q20Q1EQ1^O1Q1aQ20Q1EQ62O1O2O3Q1\Q20Q3TQ1aQ20Q1EQ61O1O2O3Q5yO4S65Q23Q24Q25Q1UQ25Q1UQ25Q1UQ25Q1UQ25Q1UQ28Q27Q1UQ5{O2Q26O4Q29Q2:O4Q2<Q3JO4Q2?Q3VO4S66Q1vQ3vO4S67p,1FQ1dQ1<Q1EQ15Q15Q1XQ5iO1O1O1O1O2S68p,2fcQ1vp,1mQ1wQ1oO1O7Q1hQ2ZQ27Q2YQ64O2S69O2Q1cQ2ZQ2\Q1oQ5kO2Q69O3dQ2_Q1cQ2]Q2`Q64O1Q2^O3dQ1hQ2dQ27Q2cQ2eQ2aQ2bQ65Q23O4O2S6:O2Q1cQ2dQ2gQ64O1Q6:O3dQ2hQ1UQ1UQ2iQ2jQ24Q25Q1UQ25Q1UQ25Q1UQ25Q1UQ25Q1UQ28Q2kQ26O4Q29Q2:O4Q2<Q3JO4Q2?Q3VO4Q1vQ3vO4p,1FQ68p,2fcQ1vp,1mQ1wQ1oO1O7O2pB0121Q5~Q5{f0O5Q1TQ1UQ5xQ3]Q5zO2Q1UQ1cQ1Uf0Q1dQ1<Q1EQ16O1O2S6;O3pB0120S6<Q1TQ1UQ1dQ1<Q1?Q12Q5zO2O2Q6<Q1hQ1UQ6;O2Q1cQ1UQ6;Q6;O3eQ1dQ1<Q1?Q3dQ5zO2O2g00B1Q12Q5zO2O6Q1iQ5|Q3]Q5}O3S6=Q60Q3]Q1[Q5yO3O6Q1cQ1UQ6=Q6;Q1UeO3Q1nQ1oQ1pQ67p,1FQ68p,2fcQ1vp,1mQ1wQ1oO1Q1\Q1xQ1EQ1XQ1XQ15Q15Q1XQ15Q15Q15Q15Q15Q15Q1XQ1OO1O1O1O1O1S6>O1O1O1O1O1O1O1O1S6?Q1aQ1xQ6?O2O3S6@Q1}Q5|Q1\Q20Q1EQ19O1Q1aQ20Q1EQ6>O1O2O3Q44Q5yO4S6AQ23Q24Q25Q1UQ66Q1vQ25Q1UQ25Q1UQ25Q1UQ25Q1UQ26Q27Q1UQ6;O2Q26O4Q2EQ2FO4S6BQ2HQ2KO4Q2MQ3uO4S6CO4p,1FQ1dQ1<Q1EQ15Q15Q15Q1XQ5hO1O1O1O1O1O2S6Dp,2fcQ1vp,1mQ1wQ1oO1O7S6EQ1hQ2ZQ27Q2YQ6@O2S6FO2Q1cQ2ZQ2\Q1oQ68O2Q6FO3dQ2_Q1cQ2]Q2`Q6@O1Q2^O3dQ1hQ2dQ27Q2cQ2eQ2aQ2bQ6AQ23O4O2S6GO2Q1cQ2dQ2gQ6@O1Q6GO3dQ2hQ1UQ1UQ2iQ2jQ24Q25Q1UQ66Q1vQ25Q1UQ25Q1UQ25Q1UQ25Q1UQ26Q2kQ26O4Q2EQ2FO4Q2HQ2KO4Q2MQ3uO4O4p,1FQ6Dp,2fcQ1vp,1mQ1wQ1oO1O7O2pB0121Q6=Q6;f0O5Q4`Q1oQ1pQ6EQ24Q1qp,2rap,2spp,2gpp,2tpp,2t0p,2t1p,2t2p,2s0p,2s1Q4cQ3IQ4eQ3GQ3aQ1dQ1<Q1?Q4bQ1EQ16O1O2O2S6HQ6;p,2a7p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ6Dp,2fcQ1vp,1mQ1wQ1oO1O7S6IQ1TQ1Up,2a0Q1UQ1cQ2jQ6EQ24Q25Q1UQ25Q1UQ25Q1UQ25Q1UQ25Q1UQ28Q27Q1UQ6HO2Q26O4Q29Q2:O4Q2<Q3JO4Q2?Q3VO4S6JQ1vQ25Q1UQ25Q1UQ6BQ2HQ4gO4Q2MQ4hO4O4p,1FQ6Dp,2fcQ1vp,1mQ1wQ1oO1O7O3pB0120Q1TQ2bQ1JQ2bQ1cQ2jQ6EQ24Q25Q1UQ6JQ1vQ25Q1UQ25Q1UQ6BQ2HQ4iO4Q2MQ3uO4O4p,1FQ6Dp,2fcQ1vp,1mQ1wQ1oO1O7O3pB0122Q1TQ1Up,2a2Q1UQ1cQ2jQ6EQ24Q25Q1UQ6JQ1vQ25Q1UQ25Q1UQ6BQ2HQ4jO4Q2MQ3uO4O4p,1FQ6Dp,2fcQ1vp,1mQ1wQ1oO1O7O3pB0120Q1TQ2bQ1=Q2bQ1cQ2jQ6EQ24Q25Q1UQ25Q1UQ25Q1UQ25Q1UQ25Q1UQ28Q27Q1UQ1dQ1<Q1?f0Q1EQ16O1O2O2O2Q26O4Q29Q2:O4Q2<Q3JO4Q2?Q3VO4Q1vQ6CO4p,1FQ6Dp,2fcQ1vp,1mQ1wQ1oO1O7O3pB0122Q1hQ2jQ6EO2Q4bQ5[O6Q4kQ4lp,2a2O1O6Q4dQ4mO6Q4cQ4np,2a0O1O6Q1cQ2jQ6EQ6IO3eg03V0g01`\S6KQ1JO1S6LQ12p,2t0Q3GQ3ap,2a7g01a<Q1cg01agS6MQ6KQ4dO1S6NQ6LO3Q1cQ2bg01bFS6OQ12Q4dO2S6PQ6OQ12Q1JO2S6QO3g01bcQ6MQ2bQ1cQ6MO1Q1@Q1cQ2bO1Q6MQ6Mg01cHQ1cQ2bQ1@f1O1Q1@f0O1O3Q1cQ6Mf1f0O3g01cef1f0O2O3pB012<pB012IQ6NQ6Pg01dHS6RQ2bQ6MQ2bQ2bQ6KQ2bf0pB012IQ1@Q2bQ6OQ12f0O2pB012IS6Sg01dmS6TQ4dQ4dQ1hQ2bQ4dO2O<Q6LQ6QQ6RQ2bQ6MQ2bQ2bQ6KQ2bf0pB012IQ1@Q6SQ6TQ1JQ1JQ1hQ2bQ1JO2O<O<Q2qQ2rg01eZS6UQ12Q1JO2Q5wQ10Q1KQ12Q1JO2S6VQ1cQ2bQ6QQ1JO3O2Q10Q5:Q1cQ2bQ6QQ12O3O2O2Q6QQ2bQ6UQ12Q4dO2Q5wQ10Q1KQ12Q4dO2Q1cQ2bQ6PQ4dO3O2Q10Q11Q4dQ12O2Q1cQ2bQ6PQ12O3O2O2Q6PQ2bQ2tQ2uQ2vQ2xQ2{Q2|p-0Q2bQ2bQ2bQ2bQ5=Q2~Q5>Q5?Q2bQ5BQ2bQ5CQ5CQ5CQ5CQ5DO1O1S6WO1O1O2S6XQ5?Q2bQ5@Q2bQ5AQ5BQ2bQ6WO2S6YO3Q5EO3O3Q5FO2S6ZQ5=Q2~Q5>Q5?Q2bQ5@Q2bQ5AQ6XO3Q5?Q2bQ6YQ5EO3O3Q5FO2S6[Q5=Q2~Q6ZQ5=Q2~Q6[Q2}Q2~O1O3O3O3O3Q30Q2~O1Q5HQ2bQ5If1Q5HQ2bQ4qQ2bf3O2f4Q4qQ2bf4O2O4O4Q32Q2bO1Q4sQ34Q2bO1Q35Q36Q36Q37Q5vQ34Q2bO1Q35Q36Q36Q37Q3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3ig01;?Q2bQ5JQ3:O3S6\O4Q3<O7Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ4wQ5LQ6\O4Q3<O7O7Q3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ6\Q3;Q3:O4Q3<O7Q5tO7O7Q1uQ36O1Q4sQ34Q2bO1Q35Q36Q36Q37Q5vQ34Q2bO1Q35Q36Q36Q37Q3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3iQ5JO4Q3<O7Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ4vQ2bQ15Q16O1O2S6]Q5LQ5JO4Q3<O7O7Q3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ5JQ3;Q3:O4Q3<O7Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ6]Q5LQ3:O4Q3<O7O7O7Q1uQ36O1Q4sQ34Q2bO1Q35Q36Q36Q37Q3gQ34Q2bO1Q35Q36Q36Q37Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3;Q4vQ2bQ1]O2O4Q3<O7Q4zO7Q1uQ36O1Q33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ4wQ5LQ6]O4Q3<O7O8O8O8Q3=Q3?pB2124pB2125pB2126pB012@pB012Fi2L4__x3pB012Li2M4__x4pB012MpB012Ap-0Q2bQ2bQ2bQ2bQ5wQ10Q1KQ12Q2of2Q12O2S6^O2Q1cQ2bf0Q6^O3O2Q10Q11Q6^Q12O2Q5XO2O2Q5wQ10Q1KQ12f3O2Q1cQ2bf2f3O3O2Q10Q11f3Q12O2Q1cQ2bf2Q12O3O2O2Q10Q11Q12f5O2f6O2Q1cQ2bf3f4O3pB1000pB1000pB1000pB112@pB112FpB112LpB112MpB112Af0Q5QQ1NQ1Jf6f4f5f7fNO8pB2127pB212:pB212Ki2N7__sat16pB212Ni2O3z13pB212Oi2P3H13pB212Pi2Q3z12pB212Qi2R3H12pB212RpB212;O4Q2qQ2rQ2tQ2uQ2vQ2xQ2{Q2|g01fVQ1NQ1PO2Q5\Q1cQ2bQ1PQ12O3O1Q1cQ2bQ1NQ1?g01g7Q1Pg01gTQ1NQ1PO2O2Q1QO2O3pB1000g01h1Q1NQ1PQ1hg01hXg01i>O2Q1KQ12Q1PO2eO3Q1Sg01idg01j@Q1NQ1PO2S6_eQ6_p-0p-0p-0p-0Q2bQ2}Q2~O1Q30Q2~O1Q4rQ32Q2bO1Q4sQ34Q2bO1Q35Q36Q36Q37g01k]Q34Q2bO1Q35Q36Q36Q37Q5tO6Q1uQ36O1Q4sQ34Q2bO1Q35Q36Q36Q37Q4{Q1uQ36O1Q3gQ34Q2bO1Q35Q36Q36Q37Q3hQ33Q34Q2bO1Q35Q36Q36Q37Q38Q2bQ3:Q3iQ4wO4Q3<O7O7O8O8Q3=Q3?pB2124pB2125pB2126pB012@pB012ApB012BpB012CpB012Dp-0p-0p-0p-0Q2bQ5Xg01lApB1000Q5uQ10Q3kQ1KQ12f2O2O2pB1000pB1000pB112@pB112ApB112BpB112CpB112Df0Q1SQ1LQ1IQ1>Q1Jf:fNO7pB2127Q10Q3kQ6VO2ei2S2H1pB212Si2T2H0pB212TpB212HpB2128pB2129pB212:pB212;Q50Q5VQ5WQ3AQ2bQ5TQ2bQ5\Q5XO1Q5\Q5SO1pB112=pB0122Q5\Q5YO1Q1TQ2bQ1=Q2bQ5\Q5ZO1pB0122f0Q4bQ5[O6pB012=Q3Ff0O6pB212Hf9O1O:O6OBi2U3sfEpB212UOBpB212UpB212JpB212HpB212JpB212HpB012Jn0112001020101f0O1pB212JpB2120OBpB212=pB212HpB212=pB212=pB212HpB012=n0112001020101f0O1pB212=pB2120OBOBpB212UOBpB212UQ1ff0O6pB212HOBpB212Ui2V2R1pB212Vi2W2ABpB212Wo").
Qed.
End Proofs.

Lemma memchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (buf : list byte),
  bytes_at psegs m (bv_unsigned a0) buf ->
  memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf ->
  mem_inv psegs m ->
  evt psegs (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x27a6c) fc None m (seg_rom psegs)).
Proof. intros until buf. intros BUF OK MI. apply memchr_body; assumption. Qed.
End F_memchr.

Module F_strnlen.



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import StrFun.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.F_memchr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope bv_scope.

Definition strnlen_entry := 0x27a28%Z.


Definition strnlen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 : word) (buf : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1
                 (Z_to_bv 64 (strnlen_res (bv_unsigned a1) buf))
                 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ bytes_at psegs m' (bv_unsigned a0) buf.

Lemma strnlen_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (buf : list byte) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  bytes_at psegs m (bv_unsigned a0) buf ->
  memchr_ok (bv_unsigned a0) 0 (bv_unsigned a1) buf ->
  mem_inv psegs m ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (bv_unsigned a0 + Z.of_nat (length buf) <= bv_unsigned sp - 32 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (0 < bv_unsigned a0)%Z ->
  evt psegs (strnlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 buf lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x27a28) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST BUF OK MI LO SEP A0.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ BUF) as AB.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  carve_frame 32%nat ST.
  do 9 zstep.
  call memchr_spec.
  1:{ exact BUF. }
  1:{ rewrite unsigned_lit by lia. exact OK. }
  1:{ assumption. }
  rewrite unsigned_lit by lia. change (0 mod 256)%Z with 0%Z.
  unfold memchr_res.
  destruct (find_byte 0 (firstn (Z.to_nat (bv_unsigned a1)) buf)) as [i|] eqn:FB.
  - pose proof (find_byte_Some _ _ _ FB) as (Hl & _). rewrite firstn_length in Hl.
    zstep. if_cases K; zify_cond K. { exfalso. lia. }
    do 7 zstep.
    replace (bv_unsigned a0 + Z.of_nat i - bv_unsigned a0)%Z with (strnlen_res (bv_unsigned a1) buf)
      by (unfold strnlen_res; rewrite FB; lia).
    release_frame FR ST (bv_unsigned sp). finish.
  - zstep. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
    do 6 zstep.
    lazymatch goal with |- evt _ ?Q _ => set (P := Q) end.
    replace a1 with (Z_to_bv 64 (strnlen_res (bv_unsigned a1) buf))
      by (unfold strnlen_res; rewrite FB; apply Z_to_bv_bv_unsigned).
    release_frame FR ST (bv_unsigned sp). finish.
Qed.
End F_strnlen.

Module InitMem.



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import StrFun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope bv_scope.


Lemma extract_byte_eq : forall (v : word) (k : N),
  bv_extract k 8 v = Z_to_bv 8 (Z.shiftr (bv_unsigned v) (Z.of_N k)).
Proof. intros v k. apply bv_eq. rewrite bv_extract_unsigned, Z_to_bv_unsigned. reflexivity. Qed.

Lemma word_le8_le8 : forall v : word, word_le8 v = le8 v.
Proof.
  intros v. unfold word_le8, le8, word_to_le_bytes. cbn [Z_to_le_bytes].
  rewrite !extract_byte_eq. rewrite !Z.shiftr_shiftr by lia. cbn [Z.of_N Z.add].
  rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma flat_map_word_le8 : forall ws, flat_map word_le8 ws = u64s ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn [flat_map u64s]. rewrite word_le8_le8, IH. reflexivity. Qed.

Section WithSegs.
Variable segs : list Segment.

Fixpoint rw_bytes_b (A : Z) (bs : list byte) : bool :=
  match bs with
  | [] => true
  | b :: bs' =>
      match seg_rom segs (wa A), wview segs (fun _ => None) (wa A) with
      | Some b', Some _ => bv_eqb b b' && rw_bytes_b (A + 1) bs'
      | _, _ => false
      end
  end.

Lemma rw_bytes_b_sound : forall bs A (m : word -> option byte),
  rw_bytes_b A bs = true ->
  (forall a : word, (A <= bv_unsigned a < A + Z.of_nat (length bs))%Z -> m a = None) ->
  (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  forall i b, nth_error bs i = Some b ->
    mrd segs m (wa (A + Z.of_nat i)) = Some b /\ wview segs m (wa (A + Z.of_nat i)) <> None.
Proof.
  induction bs as [|b0 bs IH]; intros A m Hb Hm HA Hl i b Hn; [destruct i; discriminate|].
  cbn [rw_bytes_b] in Hb.
  destruct (seg_rom segs (wa A)) as [b'|] eqn:Er; [|discriminate].
  destruct (wview segs (fun _ => None) (wa A)) as [bw|] eqn:Ew; [|discriminate].
  apply andb_prop in Hb. destruct Hb as [Hbe Hb]. unfold bv_eqb in Hbe. apply Z.eqb_eq in Hbe. apply bv_eq in Hbe. subst b'.
  cbn [length] in Hl, Hm.
  destruct i as [|i].
  - cbn in Hn. injection Hn as ->. rewrite Z.add_0_r.
    assert (Hnone : m (wa A) = None). { apply Hm. rewrite wa_unsigned by lia. lia. }
    split. { unfold mrd. rewrite Hnone. exact Er. }
    unfold wview in *. rewrite Hnone. intros C. rewrite C in Ew. discriminate.
  - cbn in Hn. replace (A + Z.of_nat (S i))%Z with ((A + 1) + Z.of_nat i)%Z by lia.
    apply (IH (A + 1)%Z m Hb); try lia; [|exact Hn]. intros a Ha. apply Hm. lia.
Qed.

Lemma rw_cells_image0 : forall (m : word -> option byte) A bs,
  (forall a : word, (A <= bv_unsigned a < A + Z.of_nat (length bs))%Z -> m a = None) ->
  rw_bytes_b A bs = true -> (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  rw_cells segs m A [CB (length bs) bs].
Proof.
  intros m A bs Hm Hb HA Hl. pose proof (rw_bytes_b_sound bs A m Hb Hm HA Hl) as G.
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [lia|].
    intros i Hi. destruct (nth_error bs i) as [b|] eqn:E. { apply (proj1 (G i b E)). } apply nth_error_None in E. lia.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:E. { apply (proj2 (G _ b E)). } apply nth_error_None in E. lia.
Qed.

Lemma rw_cells_recast : forall m A cs cs',
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells segs m A cs'.
Proof. intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb Es. split; [split; [exact Hwf'| rewrite Eb; exact Hb] | rewrite Es; exact Hw]. Qed.

Lemma wr_at_sub : forall m a n a' n', wr_at segs m a n -> (a <= a')%Z -> (a' + n' <= a + n)%Z -> wr_at segs m a' n'.
Proof.
  intros m a n a' n' (Ha & Hn & H) H1 H2. split; [lia|]. split; [lia|].
  intros i Hi. replace (a' + i)%Z with (a + (a' - a + i))%Z by lia. apply H. lia.
Qed.

Lemma rw_cells_of_parts : forall m A cs,
  cells_wf cs -> bytes_at segs m A (cells_bytes cs) -> wr_at segs m A (Z.of_nat (cells_size cs)) -> rw_cells segs m A cs.
Proof. intros m A cs Hwf Hb Hw. split; [split; assumption| exact Hw]. Qed.

Lemma bytes_at_eqa : forall m a b bs, bytes_at segs m a bs -> a = b -> bytes_at segs m b bs.
Proof. intros m a b bs H E. subst b. exact H. Qed.

Lemma bytes_at_slice : forall m a bs off k,
  bytes_at segs m a bs -> (off + k <= length bs)%nat ->
  bytes_at segs m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite firstn_length in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Fixpoint segs_top (sg : list Segment) : Z :=
  match sg with
  | [] => 0
  | s0 :: rest => Z.max (Z.of_N (seg_base s0) + Z.of_N (seg_size s0)) (segs_top rest)
  end.

Lemma find_segment_high : forall sg a n, (1 <= n)%Z -> (segs_top sg <= a)%Z -> find_segment sg a n = None.
Proof.
  induction sg as [|s0 sg IH]; intros a n Hn Ha; [reflexivity|]. cbn [find_segment segs_top] in *.
  replace (Z.leb (a + n) (Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite andb_false_r. apply IH; lia.
Qed.


Section Init.

  Variables (inp : ProcInput) (mbase : word) (ph : PhdrInfo) (entry sp : word) (draw : EntryDraw).
  Notation m0 := (wrap_mem inp mbase ph entry sp draw).
  Notation ent := (entry_stack_image inp mbase ph entry sp draw).
  Notation wlo := (stack_window_lo (in_kernel inp) mbase draw).

  Lemma init_at : forall a : word,
    m0 a = if (Z.leb (bv_unsigned sp) (bv_unsigned a)) then
             (if Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))
              then nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp)) else None)
           else if Z.leb wlo (bv_unsigned a) then Some (Z_to_bv 8 0) else None.
  Proof.
    intros a. unfold wrap_mem, stack_to_mem.
    destruct (Z.leb_spec0 (bv_unsigned sp) (bv_unsigned a)).
    - destruct (Z.ltb_spec0 (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))).
      + destruct (nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp))) eqn:E; [reflexivity|].
        apply nth_error_None in E. lia.
      + replace (Z.ltb (bv_unsigned a) (bv_unsigned sp)) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite andb_false_r. reflexivity.
    - replace (Z.ltb (bv_unsigned a) (bv_unsigned sp)) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite andb_true_r. reflexivity.
  Qed.

  Lemma init_at_block : forall a : word,
    (bv_unsigned sp <= bv_unsigned a < bv_unsigned sp + Z.of_nat (length ent))%Z ->
    m0 a = nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp)).
  Proof.
    intros a Ha. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  Qed.

  Lemma init_none : forall a : word,
    (bv_unsigned a < bv_unsigned sp)%Z -> (bv_unsigned a < wlo)%Z -> m0 a = None.
  Proof.
    intros a H1 H2. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb wlo (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    reflexivity.
  Qed.

  Lemma init_none_above : forall a : word, (bv_unsigned sp + Z.of_nat (length ent) <= bv_unsigned a)%Z -> m0 a = None.
  Proof.
    intros a Ha. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))) with false by (symmetry; apply Z.ltb_ge; lia).
    reflexivity.
  Qed.

  Lemma init_stk : forall lo, (wlo <= lo)%Z -> (0 <= lo)%Z -> stk segs m0 lo (bv_unsigned sp).
  Proof.
    intros lo Hlo H0. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros a Ha.
    assert (E : m0 (wa a) = Some (Z_to_bv 8 0)).
    { rewrite init_at, wa_unsigned by lia.
      replace (Z.leb (bv_unsigned sp) a) with false by (symmetry; apply Z.leb_gt; lia).
      replace (Z.leb wlo a) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
    split. { unfold wview. rewrite E. discriminate. } exists (Z_to_bv 8 0). unfold mrd. rewrite E. reflexivity.
  Qed.

  Section Inv.
    Variable L : Z.
    Hypothesis SEGS_LOW : forall a : word, (L <= bv_unsigned a)%Z -> find_segment segs (bv_unsigned a) 1 = None.
    Hypothesis LSP : (L <= bv_unsigned sp)%Z.
    Hypothesis LWLO : (L <= wlo)%Z.
    
    Hypothesis IMGTOP : (bv_unsigned sp + Z.of_nat (length ent) <= UTOP)%Z.

    Lemma init_mem_inv : mem_inv segs m0.
    Proof.
      apply mem_inv_intro.
      - intros a Hs. unfold seg_addr in Hs.
        destruct (Z.lt_ge_cases (bv_unsigned a) L) as [Hl|Hh].
        + pose proof (Nat2Z.is_nonneg (length ent)). lia.
        + rewrite SEGS_LOW in Hs by lia. discriminate.
      - intros a b H. unfold ro_addr.
        destruct (Z.lt_ge_cases (bv_unsigned a) L) as [Hl|Hh].
        + rewrite init_none in H by lia. discriminate.
        + rewrite SEGS_LOW by lia. split; [reflexivity|].
          destruct (Z.lt_ge_cases (bv_unsigned a) (bv_unsigned sp + Z.of_nat (length ent))) as [Hl'|Hh']; [lia|].
          rewrite init_none_above in H by lia. discriminate.
    Qed.
  End Inv.

  Hypothesis IMGHI : (bv_unsigned sp + Z.of_nat (length ent) <= 2^64)%Z.

  Lemma init_stack_bytes : bytes_at segs m0 (bv_unsigned sp) ent.
  Proof.
    pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros i Hi. unfold mrd.
    assert (EA : bv_unsigned (wa (bv_unsigned sp + Z.of_nat i)) = (bv_unsigned sp + Z.of_nat i)%Z) by (apply wa_unsigned; lia).
    rewrite init_at_block by (rewrite EA; lia). rewrite EA.
    replace (Z.to_nat (bv_unsigned sp + Z.of_nat i - bv_unsigned sp)) with i by lia.
    destruct (nth_error ent i) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
  Qed.

  Lemma init_stack_wr : wr_at segs m0 (bv_unsigned sp) (Z.of_nat (length ent)).
  Proof.
    pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros i Hi. unfold wview.
    assert (EA : bv_unsigned (wa (bv_unsigned sp + i)) = (bv_unsigned sp + i)%Z) by (apply wa_unsigned; lia).
    rewrite init_at_block by (rewrite EA; lia). rewrite EA.
    destruct (nth_error ent (Z.to_nat (bv_unsigned sp + i - bv_unsigned sp))) eqn:E; [discriminate|].
    apply nth_error_None in E. lia.
  Qed.
End Init.


Lemma init_mem_inv' : forall inp mbase ph entry sp draw L,
  (L <= bv_unsigned sp)%Z -> (L <= stack_window_lo (in_kernel inp) mbase draw)%Z ->
  (bv_unsigned sp + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw)) <= UTOP)%Z ->
  (segs_top segs <= L)%Z ->
  mem_inv segs (wrap_mem inp mbase ph entry sp draw).
Proof.
  intros inp mbase ph entry sp draw L H1 H2 H3 H4. apply (init_mem_inv inp mbase ph entry sp draw L); try assumption.
  intros a Ha. apply find_segment_high; lia.
Qed.

Fixpoint str_ptrs (base : Z) (strs : list (list byte)) : list Z :=
  match strs with
  | [] => []
  | s :: rest => base :: str_ptrs (base + Z.of_nat (length s) + 1)%Z rest
  end.

Lemma str_ptrs_length : forall strs base, length (str_ptrs base strs) = length strs.
Proof. induction strs; intros; cbn; [reflexivity|]. now rewrite IHstrs. Qed.

Lemma total_arg_bytes_cons : forall s0 strs, total_arg_bytes (s0 :: strs) = (Z.of_nat (length s0) + 1 + total_arg_bytes strs)%Z.
Proof. reflexivity. Qed.
Lemma total_arg_bytes_nil : total_arg_bytes [] = 0%Z.
Proof. reflexivity. Qed.

Lemma total_arg_bytes_nonneg : forall strs, (0 <= total_arg_bytes strs)%Z.
Proof. induction strs; [rewrite total_arg_bytes_nil | rewrite total_arg_bytes_cons]; lia. Qed.

Lemma flatten_strings_length : forall strs, Z.of_nat (length (flatten_strings strs)) = total_arg_bytes strs.
Proof.
  induction strs as [|s0 strs IH]; [reflexivity|]. rewrite total_arg_bytes_cons. unfold flatten_strings in *. cbn [flat_map].
  rewrite app_length, app_length. cbn [length]. lia.
Qed.

Lemma string_addrs_eq : forall strs base,
  string_addrs (Z_to_bv 64 base) strs = (map (Z_to_bv 64) (str_ptrs base strs), Z_to_bv 64 (base + total_arg_bytes strs)%Z).
Proof.
  induction strs as [|s0 strs IH]; intros base; cbn [string_addrs str_ptrs map].
  - rewrite total_arg_bytes_nil, Z.add_0_r. reflexivity.
  - unfold len_word. rewrite !lit_add_lit.
    change (Z_to_bv 64 (base + Z.of_nat (length s0))) with (wa (base + Z.of_nat (length s0))). rewrite wa_succ. unfold wa.
    rewrite IH. cbn [fst snd]. f_equal. f_equal. rewrite total_arg_bytes_cons. lia.
Qed.

Lemma str_ptrs_nth : forall strs base i s, nth_error strs i = Some s ->
  exists off, nth_error (str_ptrs base strs) i = Some (base + off)%Z /\
    (0 <= off)%Z /\ (off + Z.of_nat (length s) + 1 <= total_arg_bytes strs)%Z /\
    firstn (length s + 1) (skipn (Z.to_nat off) (flatten_strings strs)) = s ++ [Z_to_bv 8 0].
Proof.
  induction strs as [|s0 strs IH]; intros base [|i] s Hn; cbn in Hn; try discriminate.
  - injection Hn as ->. exists 0%Z. cbn [str_ptrs nth_error]. rewrite Z.add_0_r. split; [reflexivity|].
    split; [lia|]. split. { rewrite total_arg_bytes_cons. pose proof (total_arg_bytes_nonneg strs). lia. }
    unfold flatten_strings. change (Z.to_nat 0) with 0%nat. rewrite skipn_O. cbn [flat_map].
    rewrite firstn_app. rewrite (@firstn_all2 _ (length s + 1) (s ++ [Z_to_bv 8 0])) by (rewrite app_length; cbn; lia).
    rewrite app_length. cbn [length]. replace (length s + 1 - (length s + 1))%nat with 0%nat by lia. cbn [firstn]. apply app_nil_r.
  - destruct (IH (base + Z.of_nat (length s0) + 1)%Z i s Hn) as (off & Hp & Ho & Ht & Hf).
    exists (Z.of_nat (length s0) + 1 + off)%Z. cbn [str_ptrs nth_error].
    split. { rewrite Hp. f_equal. lia. } split; [lia|]. split. { rewrite total_arg_bytes_cons. lia. }
    unfold flatten_strings. cbn [flat_map]. rewrite skipn_app, app_length. cbn [length].
    replace (Z.to_nat (Z.of_nat (length s0) + 1 + off) - (length s0 + 1))%nat with (Z.to_nat off) by lia.
    rewrite skipn_all2 by (rewrite app_length; cbn; lia). cbn [app]. exact Hf.
Qed.

Lemma str_ptrs_bounds : forall strs base i p, nth_error (str_ptrs base strs) i = Some p ->
  (base <= p /\ p < base + total_arg_bytes strs)%Z.
Proof.
  induction strs as [|s0 strs IH]; intros base [|i] p Hn; cbn in Hn; try discriminate.
  - injection Hn as <-. rewrite total_arg_bytes_cons. pose proof (total_arg_bytes_nonneg strs). lia.
  - apply IH in Hn. rewrite total_arg_bytes_cons. lia.
Qed.









Definition argc (argv : list (list byte)) : Z := Z.of_nat (length argv).
Definition envc (envp : list (list byte)) : Z := Z.of_nat (length envp).

Definition lsb (argv envp : list (list byte)) (execfn : list byte) : Z :=
  Z.of_nat (launch_string_bytes argv envp execfn).

Definition str_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (bv_unsigned top - 8 - lsb argv envp execfn)%Z.
Definition env_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (str_base top argv envp execfn + total_arg_bytes argv)%Z.
Definition xfn_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (env_base top argv envp execfn + total_arg_bytes envp)%Z.

Definition argv_ptrs (top : word) (argv envp : list (list byte)) (execfn : list byte) : list word :=
  map (Z_to_bv 64) (str_ptrs (str_base top argv envp execfn) argv).
Definition envp_ptrs (top : word) (argv envp : list (list byte)) (execfn : list byte) : list word :=
  map (Z_to_bv 64) (str_ptrs (env_base top argv envp execfn) envp).

Definition head_len (rseq : bool) (argv envp : list (list byte)) : Z :=
  Z.of_nat (block_head_size rseq argv envp).
Definition rnd_addr (rseq : bool) (sp : word) (argv envp : list (list byte)) : Z :=
  (bv_unsigned sp + head_len rseq argv envp - 16)%Z.
Definition envp_addr (sp : word) (argv : list (list byte)) : Z := (bv_unsigned sp + 8 * (argc argv + 2))%Z.
Definition auxv_addr (sp : word) (argv envp : list (list byte)) : Z := (bv_unsigned sp + 8 * (argc argv + envc envp + 3))%Z.
Definition gap_len (argv envp : list (list byte)) : nat := (8 * (block_items argv envp mod 2))%nat.

Definition auxv_words (la : LaunchAuxv) (ph : PhdrInfo) (entry sp top : word) (argv envp : list (list byte))
    (execfn : list byte) (uid gid hw : word) : list word :=
  flat_map (fun e : word * word => [fst e; snd e])
    (auxv_entries la ph entry uid gid hw (Z_to_bv 64 (rnd_addr (la_rseq la) sp argv envp))
                  (Z_to_bv 64 (xfn_base top argv envp execfn))).


Definition geom_ok (rseq : bool) (sp top : word) (argv envp : list (list byte)) (execfn : list byte) : Prop :=
  (bv_unsigned sp + head_len rseq argv envp + lsb argv envp execfn + 8 <= bv_unsigned top)%Z.


Definition launch_ok (la : LaunchAuxv) (sp top : word) (argv envp : list (list byte)) (execfn : list byte) : Prop :=
  geom_ok (la_rseq la) sp top argv envp execfn /\ (bv_unsigned top <= sp_window_hi)%Z.

Lemma lsb_eq : forall argv envp execfn,
  lsb argv envp execfn = (total_arg_bytes argv + total_arg_bytes envp + Z.of_nat (length execfn) + 1)%Z.
Proof.
  intros argv envp execfn. pose proof (flatten_strings_length argv). pose proof (flatten_strings_length envp).
  unfold lsb, launch_string_bytes. lia.
Qed.

Lemma xfn_base_eq : forall top argv envp execfn,
  xfn_base top argv envp execfn = (bv_unsigned top - 9 - Z.of_nat (length execfn))%Z.
Proof. intros. unfold xfn_base, env_base, str_base. rewrite lsb_eq. lia. Qed.

Lemma lit_sub_wrap : forall (a : word) (k : Z), a - Z_to_bv 64 k = Z_to_bv 64 (bv_unsigned a - k).
Proof.
  intros a k. apply bv_eq. rewrite bv_sub_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zminus_mod_idemp_r.
Qed.

Lemma string_base_addr_eq : forall top argv envp execfn,
  string_base_addr top argv envp execfn = Z_to_bv 64 (str_base top argv envp execfn).
Proof.
  intros. unfold string_base_addr, nat_to_word. rewrite lit_sub_wrap. f_equal. unfold str_base, lsb. lia.
Qed.

Lemma at_execfn_ptr_eq : forall top argv envp execfn,
  at_execfn_ptr top execfn = Z_to_bv 64 (xfn_base top argv envp execfn).
Proof.
  intros. unfold at_execfn_ptr, nat_to_word. rewrite lit_sub_wrap, xfn_base_eq. f_equal. lia.
Qed.

Lemma at_random_ptr_eq : forall (sp : word) rseq argv envp,
  at_random_ptr sp rseq argv envp = Z_to_bv 64 (rnd_addr rseq sp argv envp).
Proof.
  intros. unfold at_random_ptr, rnd_addr, head_len, nat_to_word.
  assert (H16 : (16 <= block_head_size rseq argv envp)%nat) by (unfold block_head_size; cbv zeta; lia).
  rewrite <- (Z_to_bv_bv_unsigned sp) at 1. rewrite lit_add_lit. f_equal. lia.
Qed.

Lemma u64s_flat_pairs : forall es : list (word * word),
  u64s (flat_map (fun e : word * word => [fst e; snd e]) es)
  = flat_map (fun e : word * word => word_le8 (fst e) ++ word_le8 (snd e)) es.
Proof.
  induction es as [|e es IH]; [reflexivity|]. cbn [flat_map].
  rewrite u64s_app, IH. cbn [u64s]. rewrite ?app_nil_r.
  rewrite ?(word_le8_le8 (fst e)), ?(word_le8_le8 (snd e)).
  rewrite <- ?app_assoc. reflexivity.
Qed.

Lemma build_stack_bytes_eq : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw =
  le8 (Z_to_bv 64 (argc argv)) ++ u64s (argv_ptrs top argv envp execfn) ++ le8 (Z_to_bv 64 0)
  ++ u64s (envp_ptrs top argv envp execfn) ++ le8 (Z_to_bv 64 0)
  ++ u64s (auxv_words la ph entry sp top argv envp execfn uid gid hw)
  ++ repeat (Z_to_bv 8 0) (gap_len argv envp) ++ at_random_bytes (ed_random draw)
  ++ repeat (Z_to_bv 8 0) (block_pad_len (la_rseq la) sp top argv envp execfn)
  ++ flatten_strings argv ++ flatten_strings envp ++ execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8.
Proof.
  intros. unfold build_stack_bytes. cbv zeta.
  rewrite string_base_addr_eq, string_addrs_eq. cbv beta iota.
  rewrite string_addrs_eq. cbv beta iota.
  rewrite (at_random_ptr_eq sp (la_rseq la) argv envp), (at_execfn_ptr_eq top argv envp execfn).
  unfold auxv_bytes, build_auxv, auxv_words. rewrite <- u64s_flat_pairs.
  rewrite !word_le8_le8, !flat_map_word_le8.
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma length_bsb : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  Z.of_nat (length (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw))
  = (head_len (la_rseq la) argv envp + Z.of_nat (block_pad_len (la_rseq la) sp top argv envp execfn)
     + lsb argv envp execfn + 8)%Z.
Proof. intros. rewrite length_build_stack_bytes. unfold head_len, lsb. lia. Qed.

Lemma pad_len_eq : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  Z.of_nat (block_pad_len rseq sp top argv envp execfn)
  = (bv_unsigned top - 8 - lsb argv envp execfn - bv_unsigned sp - head_len rseq argv envp)%Z.
Proof.
  intros rseq sp top argv envp execfn G. unfold geom_ok in G. unfold block_pad_len. unfold lsb, head_len in *.
  rewrite Z2Nat.id by lia. lia.
Qed.

Lemma head_len_eq : forall rseq argv envp,
  head_len rseq argv envp
  = (8 * (argc argv + envc envp + 3) + 16 * Z.of_nat (auxv_count rseq) + Z.of_nat (gap_len argv envp) + 16)%Z.
Proof.
  intros. unfold head_len, block_head_size, gap_len, block_items, auxv_size, argc, envc. cbv zeta.
  remember ((length argv + length envp + 3) mod 2)%nat as q. lia.
Qed.

Lemma head_len_ge : forall rseq argv envp,
  (8 * (argc argv + envc envp + 3) + Z.of_nat (auxv_size rseq) + 16 <= head_len rseq argv envp)%Z.
Proof.
  intros. rewrite head_len_eq. unfold gap_len, auxv_size.
  pose proof (Nat.mod_upper_bound (block_items argv envp) 2 ltac:(lia)). lia.
Qed.

Lemma auxv_words_length : forall la ph entry sp top argv envp execfn uid gid hw,
  length (auxv_words la ph entry sp top argv envp execfn uid gid hw) = (2 * auxv_count (la_rseq la))%nat.
Proof. intros. unfold auxv_words, auxv_entries. destruct (la_rseq la); reflexivity. Qed.

Lemma argv_ptrs_length : forall top argv envp execfn, length (argv_ptrs top argv envp execfn) = length argv.
Proof. intros. unfold argv_ptrs. rewrite map_length. apply str_ptrs_length. Qed.
Lemma envp_ptrs_length : forall top argv envp execfn, length (envp_ptrs top argv envp execfn) = length envp.
Proof. intros. unfold envp_ptrs. rewrite map_length. apply str_ptrs_length. Qed.

Lemma img_length : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  geom_ok (la_rseq la) sp top argv envp execfn ->
  Z.of_nat (length (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw))
  = (bv_unsigned top - bv_unsigned sp)%Z.
Proof. intros la ph entry sp top argv envp execfn uid gid hw draw G. rewrite length_bsb, (pad_len_eq _ _ _ _ _ _ G). lia. Qed.

Lemma str_base_ge : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  (bv_unsigned sp + head_len rseq argv envp <= str_base top argv envp execfn)%Z.
Proof. intros rseq sp top argv envp execfn G. unfold geom_ok in G. unfold str_base. lia. Qed.

Lemma envp_ptrs_nz : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  Forall (fun w : word => bv_unsigned w <> 0%Z) (envp_ptrs top argv envp execfn).
Proof.
  intros rseq sp top argv envp execfn G.
  apply Forall_forall. intros w Hw. apply In_nth_error in Hw. destruct Hw as [i Hi].
  unfold envp_ptrs in Hi. rewrite nth_error_map in Hi.
  destruct (nth_error (str_ptrs (env_base top argv envp execfn) envp) i) as [q|] eqn:E; [|discriminate].
  cbn in Hi. injection Hi as <-.
  apply str_ptrs_bounds in E.
  pose proof (str_base_ge _ _ _ _ _ _ G) as SB. pose proof (head_len_ge rseq argv envp) as HG.
  pose proof (lsb_eq argv envp execfn) as LE. pose proof (total_arg_bytes_nonneg argv) as TA.
  pose proof (bv_unsigned_in_range 64 top) as RT. unfold bv_modulus in RT. cbn in RT.
  pose proof (bv_unsigned_in_range 64 sp) as RS. unfold bv_modulus in RS. cbn in RS.
  unfold env_base, str_base, argc, envc in *.
  rewrite unsigned_lit by lia. lia.
Qed.


Section Pieces.
  Variables (la : LaunchAuxv) (ph : PhdrInfo) (entry sp top : word) (argv envp : list (list byte))
            (execfn : list byte) (uid gid hw : word) (draw : EntryDraw) (m : word -> option byte).
  Notation img := (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw).
  Notation usp := (bv_unsigned sp).
  Notation AP := (argv_ptrs top argv envp execfn).
  Notation EP := (envp_ptrs top argv envp execfn).
  Notation AW := (auxv_words la ph entry sp top argv envp execfn uid gid hw).
  Hypothesis IMG : bytes_at segs m usp img.
  Hypothesis GEOM : geom_ok (la_rseq la) sp top argv envp execfn.

  Lemma img_pieces :
    bytes_at segs m usp (le8 (Z_to_bv 64 (argc argv))) /\
    bytes_at segs m (usp + 8) (u64s (AP ++ [Z_to_bv 64 0])) /\
    bytes_at segs m (envp_addr sp argv) (u64s EP ++ le8 (Z_to_bv 64 0) ++ u64s AW) /\
    bytes_at segs m (auxv_addr sp argv envp) (u64s AW) /\
    bytes_at segs m (rnd_addr (la_rseq la) sp argv envp) (at_random_bytes (ed_random draw)) /\
    bytes_at segs m (str_base top argv envp execfn) (flatten_strings argv) /\
    bytes_at segs m (env_base top argv envp execfn) (flatten_strings envp) /\
    bytes_at segs m (xfn_base top argv envp execfn) (execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8).
  Proof.
    pose proof IMG as B. rewrite build_stack_bytes_eq in B.
    pose proof (flatten_strings_length argv) as L1. pose proof (flatten_strings_length envp) as L2.
    pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL.
    pose proof (head_len_eq (la_rseq la) argv envp) as HL.
    pose proof (auxv_words_length la ph entry sp top argv envp execfn uid gid hw) as AL.
    apply bytes_at_app in B. destruct B as [B0 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B1 B]. rewrite u64s_length, argv_ptrs_length in B.
    apply bytes_at_app in B. destruct B as [B2 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B3 B]. rewrite u64s_length, envp_ptrs_length in B.
    apply bytes_at_app in B. destruct B as [B4 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B5 B]. rewrite u64s_length, AL in B.
    apply bytes_at_app in B. destruct B as [B6 B]. rewrite repeat_length in B.
    apply bytes_at_app in B. destruct B as [B7 B]. rewrite length_at_random_bytes in B.
    apply bytes_at_app in B. destruct B as [B8 B]. rewrite repeat_length in B.
    apply bytes_at_app in B. destruct B as [B9 B].
    apply bytes_at_app in B. destruct B as [B10 B].
    unfold envp_addr, auxv_addr, rnd_addr, xfn_base, env_base, str_base, argc, envc in *.
    repeat match goal with |- _ /\ _ => split end.
    - exact B0.
    - rewrite u64s_app. cbn [u64s]. rewrite app_nil_r. apply (proj2 (bytes_at_app segs m _ _ _)). split; [exact B1|].
      rewrite u64s_length, argv_ptrs_length. apply (bytes_at_eqa _ _ _ _ B2). lia.
    - apply (proj2 (bytes_at_app segs m _ _ _)). split; [apply (bytes_at_eqa _ _ _ _ B3); lia|].
      rewrite u64s_length, envp_ptrs_length. apply (proj2 (bytes_at_app segs m _ _ _)).
      split; [apply (bytes_at_eqa _ _ _ _ B4); lia|].
      rewrite length_le8. apply (bytes_at_eqa _ _ _ _ B5). lia.
    - apply (bytes_at_eqa _ _ _ _ B5). lia.
    - apply (bytes_at_eqa _ _ _ _ B7). lia.
    - apply (bytes_at_eqa _ _ _ _ B9). lia.
    - apply (bytes_at_eqa _ _ _ _ B10). lia.
    - apply (bytes_at_eqa _ _ _ _ B). lia.
  Qed.

  Lemma img_argv_string : forall i s, nth_error argv i = Some s ->
    exists p, nth_error AP i = Some (Z_to_bv 64 p) /\ (str_base top argv envp execfn <= p)%Z /\
      (p + Z.of_nat (length s) + 1 <= env_base top argv envp execfn)%Z /\ bytes_at segs m p (s ++ [Z_to_bv 8 0]).
  Proof.
    intros i s Hn. destruct (str_ptrs_nth argv (str_base top argv envp execfn) i s Hn) as (off & Hp & Ho & Ht & Hf).
    exists (str_base top argv envp execfn + off)%Z. split. { unfold argv_ptrs. rewrite nth_error_map, Hp. reflexivity. }
    split; [lia|]. split. { unfold env_base. lia. }
    destruct img_pieces as (_ & _ & _ & _ & _ & B6 & _).
    pose proof (flatten_strings_length argv).
    pose proof (bytes_at_slice m (str_base top argv envp execfn) (flatten_strings argv) (Z.to_nat off) (length s + 1) B6 ltac:(lia)) as B.
    rewrite Hf in B. replace (str_base top argv envp execfn + Z.of_nat (Z.to_nat off))%Z with (str_base top argv envp execfn + off)%Z in B by lia.
    exact B.
  Qed.

  
  Lemma img_argv_cstring : forall i s, nth_error argv i = Some s ->
    exists p slack, nth_error AP i = Some (Z_to_bv 64 p) /\ (str_base top argv envp execfn <= p)%Z /\
      (p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= usp + Z.of_nat (length img))%Z /\
      bytes_at segs m p (s ++ Z_to_bv 8 0 :: slack) /\
      ((- (p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack))%Z.
  Proof.
    intros i s Hn. destruct (str_ptrs_nth argv (str_base top argv envp execfn) i s Hn) as (off & Hp & Ho & Ht & Hf).
    pose proof (img_length la ph entry sp top argv envp execfn uid gid hw draw GEOM) as BL. pose proof (flatten_strings_length argv) as L1.
    pose proof (lsb_eq argv envp execfn) as LE.
    pose proof (str_base_ge _ _ _ _ _ _ GEOM) as SB. pose proof (head_len_ge (la_rseq la) argv envp) as HG.
    pose proof (total_arg_bytes_nonneg envp) as TE.
    unfold argc, envc in HG.
    set (p := (str_base top argv envp execfn + off)%Z).
    set (e := (p + Z.of_nat (length s) + 1)%Z).
    set (k := ((- e) mod 8)%Z).
    assert (HK : (0 <= k < 8)%Z) by (subst k; apply Z.mod_pos_bound; lia).
    assert (OFF : (usp <= p /\ e + k <= usp + Z.of_nat (length img))%Z).
    { subst p e k. unfold str_base in *. split; lia. }
    exists p, (firstn (Z.to_nat k) (skipn (Z.to_nat (e - usp)) img)).
    split; [unfold argv_ptrs; rewrite nth_error_map, Hp; reflexivity|]. split; [subst p; lia|].
    assert (LS : length (firstn (Z.to_nat k) (skipn (Z.to_nat (e - usp)) img)) = Z.to_nat k).
    { rewrite length_firstn, length_skipn. lia. }
    rewrite LS. split; [lia|]. split; [| lia].
    destruct img_pieces as (_ & _ & _ & _ & _ & B6 & _).
    pose proof (bytes_at_slice m (str_base top argv envp execfn) (flatten_strings argv) (Z.to_nat off) (length s + 1) B6 ltac:(lia)) as BS.
    rewrite Hf in BS. replace (str_base top argv envp execfn + Z.of_nat (Z.to_nat off))%Z with p in BS by (subst p; lia).
    pose proof (bytes_at_slice m usp img (Z.to_nat (e - usp)) (Z.to_nat k) IMG ltac:(lia)) as BK.
    replace (usp + Z.of_nat (Z.to_nat (e - usp)))%Z with (p + Z.of_nat (length (s ++ [Z_to_bv 8 0])))%Z in BK
      by (rewrite length_app; cbn [length]; subst e; lia).
    pose proof (proj2 (bytes_at_app segs m p _ _) (conj BS BK)) as BB. rewrite <- app_assoc in BB. cbn [app] in BB. exact BB.
  Qed.

End Pieces.
End WithSegs.


Lemma testbit_bv_wrap : forall n z i, (0 <= i)%Z ->
  Z.testbit (bv_wrap n z) i = if (i <? Z.of_N n)%Z then Z.testbit z i else false.
Proof.
  intros n z i Hi. unfold bv_wrap, bv_modulus.
  destruct (Z.ltb_spec i (Z.of_N n)).
  - apply Z.mod_pow2_bits_low. lia.
  - apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma extract8_via64 : forall (r : bv 128) (h k : N), (k + 8 <= 64)%N ->
  bv_extract (h + k) 8 r = Z_to_bv 8 (Z.shiftr (bv_unsigned (Z_to_bv 64 (bv_unsigned (bv_extract h 64 r)))) (Z.of_N k)).
Proof.
  intros r h k Hk. apply bv_eq. rewrite Z_to_bv_bv_unsigned. rewrite !bv_extract_unsigned, Z_to_bv_unsigned.
  apply Z.bits_inj'. intros i Hi.
  rewrite !testbit_bv_wrap, !Z.shiftr_spec, testbit_bv_wrap, Z.shiftr_spec by lia.
  change (Z.of_N 8) with 8%Z. destruct (Z.ltb_spec i 8); [|reflexivity].
  replace (i + Z.of_N k <? Z.of_N 64)%Z with true by (symmetry; apply Z.ltb_lt; lia). f_equal. lia.
Qed.

Definition draw_canary (d : EntryDraw) : Z := bv_unsigned (bv_extract 0 64 (ed_random d)).
Definition draw_secret (d : EntryDraw) : Z := bv_unsigned (bv_extract 64 64 (ed_random d)).

Lemma draw_canary_range : forall d, (0 <= draw_canary d < 2^64)%Z.
Proof. intros d. unfold draw_canary. pose proof (bv_unsigned_in_range 64 (bv_extract 0 64 (ed_random d))) as H. unfold bv_modulus in H. cbn in H. lia. Qed.
Lemma draw_secret_range : forall d, (0 <= draw_secret d < 2^64)%Z.
Proof. intros d. unfold draw_secret. pose proof (bv_unsigned_in_range 64 (bv_extract 64 64 (ed_random d))) as H. unfold bv_modulus in H. cbn in H. lia. Qed.

Lemma at_random_bytes_split : forall r : bv 128,
  at_random_bytes r = le8 (Z_to_bv 64 (bv_unsigned (bv_extract 0 64 r))) ++ le8 (Z_to_bv 64 (bv_unsigned (bv_extract 64 64 r))).
Proof.
  ltac2:(KReplay.run1 (kr_t_Str_memset ()) [] "p%1p%2p%3p%4p'2g000NS10g0011S11g001OS12Q12Q12Q12Q12Q12Q12g0024S13O1O1S14O1S15O1S16O1S17O1S18O1O1S19O1g00;<S1:g0000S1;g03W^S1<g003nS1=Q11Q18O1S1>g00=6S1?Q1>Q1=Q1>g027BS1@Q19g027kS1AQ1>f0O4O2O2S1BO2S1Cg007hS1Dg009bS1EQ15O1S1FQ1FO2S1GO2S1HQ1;g00@\S1Ig010KS1JQ10Q11Q15O1S1KO1S1LO1S1Mg00k7S1NQ1LQ1@Q19Q1AQ1Kf1O4Q1NQ1LQ1@Q19Q1KQ1Kf1O4Q1NQ1LQ1@Q19Q11Q16O1S1OQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12g00>aS1PQ13O1O1S1QO1O1S1RO1S1SQ1Kf1O4Q1NQ1LQ1@Q19Q11Q17O1S1TQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ12Q13O1O1S1UO1O1O1S1VO1S1WQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q1RO1S1XO1S1YQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ1PQ13O1O1S1ZO1O1O1S1[O1S1\Q1Kf1O4Q1NQ1LQ1@Q19Q1>Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ14O1O1O1O1O1S1]Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q1VO1O1S1^Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ1UO1O1O1O1O1S1_Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q1XO1O1S1`Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ1QO1O1O1O1O1S1aQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q1[O1O1S1bQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ1ZO1O1O1O1O1S1cQ1Kf1O4g00okS1dQ1LO1S1eO3S1fO3S1gO3S1hO3S1iO3S1jO3S1kO3S1lO3S1mO3S1nO3S1oO3S1pO3S1qO3S1rO3S1sO3S1tO3S1uQ1NQ1LQ1?Q1KQ1=Q1>Q1?Q1>Q1=Q1>Q1@Q19Q1AQ1>f1O4O2O2O2S1vO2S1wQ1NQ1LQ1?Q1KQ1<Q1vQ1FO2O2S1xQ1NQ1LQ1?Q1Kf0O2S1yQ1NQ1LQ1?Q1KQ1<f0Q1FO2S1zO2S1{Q1NQ1LQ1?Q1KQ1<Q1zQ1FO2S1|O2S1}Q1NQ1LQ1?Q1KQ1<Q1|Q1FO2S1~O2S20Q1NQ1LQ1?Q1KQ1<Q1~Q1FO2S21O2S22Q1NQ1LQ1?Q1KQ1<Q21Q1FO2O2S23Q1NQ1LQ1?Q1KQ1=Q1>Q1?Q1>Q1=Q1>Q1@Q19Q1>Q1>f1O4O2O2O2S24O2S25Q1NQ1LQ1?Q1KQ1<Q24Q1FO2S26O2S27Q1NQ1LQ1?Q1KQ1<Q26Q1FO2S28O2Q1NQ1LQ1?Q1KQ1<Q28Q1FO2S29O2Q1NQ1LQ1?Q1KQ1<Q29Q1FO2S2:O2Q1NQ1LQ1?Q1KQ1<Q2:Q1FO2S2;O2Q1NQ1LQ1?Q1KQ1<Q2;Q1FO2S2<O2Q1NQ1LQ1?Q1KQ1<Q2<Q1FO2O2Q1eO3O3O3O3O3O3O3O3S2=O3O3O3O3O3O3O3O3O3i201zpB0120Q1:Q1;Q1<Q1CQ1DQ1GQ1FO2S2>O2S2?Q1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ1?Q1KQ1<Q1vQ1GO2O2S2@Q1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q1NQ1LQ22Q2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1CQ1DQ2>Q1FO2S2AO2S2BQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ1?Q1KQ1<Q1vQ2>O2O2S2CQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1CQ1DQ2AQ1FO2S2DO2S2EQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ1?Q1KQ1<Q1vQ2AO2O2S2FQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1CQ1DQ2DQ1FO2S2GO2S2HQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ1?Q1KQ1<Q1vQ2DO2O2S2IQ1NQ1LQ1yQ1NQ1LQ1{Q2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1CQ1DQ2GQ1FO2S2JO2S2KQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ1?Q1KQ1<Q1vQ2GO2O2S2LQ1NQ1LQ1yQ2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1=Q1>Q1?Q1>Q1=Q1>Q1@Q19Q1>Q1>f0O4O2O2S2MO2S2NQ1GO2S2OQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ1?Q1KQ1<Q1vQ2JO2O2S2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q1NQ1LQ22Q1NQ1LQ23Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2>O2S2QQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ1?Q1KQ1<Q24Q1GO2O2S2RQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q1NQ1LQ22Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2AO2S2SQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ1?Q1KQ1<Q24Q2>O2O2S2TQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2DO2S2UQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ2TQ1NQ1LQ1?Q1KQ1<Q24Q2AO2O2S2VQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2GO2S2WQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ2TQ1NQ1LQ2VQ1NQ1LQ1?Q1KQ1<Q24Q2DO2O2S2XQ1NQ1LQ1yQ1NQ1LQ1{Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2JO2S2YQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ2TQ1NQ1LQ2VQ1NQ1LQ2XQ1NQ1LQ1?Q1KQ1<Q24Q2GO2O2S2ZQ1NQ1LQ1yQ1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1LQ1?Q1KQ1<Q1Cg03X>S2[Q1AO1O2O2S2\Q1LQ1IQ1MQ1NQ1Lf0Q1tO3Q1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ2TQ1NQ1LQ2VQ1NQ1LQ2XQ1NQ1LQ2ZQ1NQ1LQ1?Q1KQ1<Q24Q2JO2O2Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S2]O3i211bpB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1KO1S2^O2O2S2_Q1LQ1IQ1MQ1NQ1LQ1?Q1KQ1<Q1vQ2[Q1AO1O2O2S2`Q1NQ1Lf0Q1sO3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1OO1S2aO2O2S2bQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ1?Q1KQ1<Q1vQ2^O2O2S2cQ1NQ1Lf0Q1rO3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1SO1S2dO2O2S2eQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ1?Q1KQ1<Q1vQ2aO2O2S2fQ1NQ1Lf0Q1qO3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1TO1S2gO2O2S2hQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ1?Q1KQ1<Q1vQ2dO2O2S2iQ1NQ1Lf0Q1pO3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1WO1S2jO2O2S2kQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ1?Q1KQ1<Q1vQ2gO2O2S2lQ1NQ1Lf0Q1oO3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1YO1S2mO2O2S2nQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ1?Q1KQ1<Q1vQ2jO2O2S2oQ1NQ1Lf0Q1nO3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1\O1S2pO2O2S2qQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ1?Q1KQ1<Q1vQ2mO2O2S2rQ1NQ1Lf0Q1mO3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2[Q1AO1O2O2S2sQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ1?Q1KQ1<Q1vQ2pO2O2S2tQ1NQ1Lf0Q1lO3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2^O2O2S2uQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ1?Q1KQ1<Q24Q2[Q1AO1O2O2S2vQ1NQ1Lf0Q1kO3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2aO2O2S2wQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ1?Q1KQ1<Q24Q2^O2O2S2xQ1NQ1Lf0Q1jO3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2dO2O2S2yQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ1?Q1KQ1<Q24Q2aO2O2S2zQ1NQ1Lf0Q1iO3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2gO2O2S2{Q1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ2zQ1NQ1LQ1?Q1KQ1<Q24Q2dO2O2S2|Q1NQ1Lf0Q1hO3O3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2jO2O2S2}Q1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ2zQ1NQ1LQ2|Q1NQ1LQ1?Q1KQ1<Q24Q2gO2O2S2~Q1NQ1Lf0Q1gO3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2mO2O2S30Q1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ2zQ1NQ1LQ2|Q1NQ1LQ2~Q1NQ1LQ1?Q1KQ1<Q24Q2jO2O2S31Q1NQ1Lf0Q1fO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2pO2O2S32Q1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ2zQ1NQ1LQ2|Q1NQ1LQ2~Q1NQ1LQ31Q1NQ1LQ1?Q1KQ1<Q24Q2mO2O2Q1NQ1Lf0Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1;Q1CQ1;Q1IQ1MQ1NQ1LQ1yQ1NQ1LQ1xQ1NQ1LQ1?Q1KQ1<Q1vQ1EQ16O1S33O2O2S34Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ1RO1S35O2O2S36Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ17O1S37O2O2S38Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ1VO1S39O2O2S3:Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ1XO1S3;O2O2S3<Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ1[O1S3=O2O2S3>Q1NQ1LQ1?Q1KQ1<Q24g003PS3?O2O2Q1NQ1LQ27Q1NQ1LQ1?Q1KQ1<Q24Q33O2O2Q1NQ1LQ1?Q1KQ1<Q24Q35O2O2Q1NQ1LQ1?Q1KQ1<Q24Q37O2O2Q1NQ1LQ1?Q1KQ1<Q24Q39O2O2Q1NQ1LQ1?Q1KQ1<Q24Q3;O2O2Q1NQ1LQ1?Q1KQ1<Q24Q3=O2O2Q1eO3O3O3O3O3O3O3S3@O3O3O3O3O3O3O3O3O3Q2]O3pB0120Q1:Q1;Q2NQ1;Q1IQ1MQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ34Q1NQ1LQ36Q1NQ1LQ38Q1NQ1LQ3:Q1NQ1LQ3<Q1NQ1LQ3>Q1NQ1LQ1yQ3@O3O3O3O3O3O3O3O3O3Q2]O3pB0120g00A6S3AQ1MQ1NQ1LQ1?Q1KQ1CO2Q1NQ1LQ1?Q1KQ1<Q1CQ1FO2S3BO2Q1NQ1LQ1?Q1KQ1HO2Q1NQ1LQ1?Q1KQ2?O2Q1NQ1LQ1?Q1KQ2BO2Q1NQ1LQ1?Q1KQ2EO2Q1NQ1LQ1?Q1KQ2HO2Q1NQ1LQ1?Q1KQ2KO2Q1NQ1LQ1?Q1KQ2NO2Q1NQ1LQ1?Q1KQ1<Q2NQ1FO2S3CO2Q1NQ1LQ1?Q1KQ2OO2Q1NQ1LQ1?Q1KQ2QO2Q1NQ1LQ1?Q1KQ2SO2Q1NQ1LQ1?Q1KQ2UO2Q1NQ1LQ1?Q1KQ2WO2Q1NQ1LQ1?Q1KQ2YO2Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S3DO2Q1<Q2NQ3?O2g03X\S3EQ2NO1O6Q1<Q1CQ3?O2Q3EQ1CO1O6Q1IQ1MQ1NQ1LQ2\Q1NQ1LQ2_Q1NQ1LQ2bQ1NQ1LQ2eQ1NQ1LQ2hQ1NQ1LQ2kQ1NQ1LQ2nQ1NQ1LQ2qQ1NQ1LQ2sQ1NQ1LQ2uQ1NQ1LQ2wQ1NQ1LQ2yQ1NQ1LQ2{Q1NQ1LQ2}Q1NQ1LQ30Q1NQ1LQ32Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q3DO3eQ1@Q19g03Y@S3FQ1>Q1\O2Q1Kf0O4g03Y]S3Gf0Q1>Q1\g01a<S3Hg02FeS3IQ3FQ1\Q1KO2S3JQ1>O2g0034S3KQ1DQ3=Q1FO2S3LQ1EQ18O1S3MO2S3Ng01bcS3Og03[FS3PQ1;Q3IQ2[Q3Kg03[dS3QQ3JQ3Lg02W6S3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1Dg03\DS3SQ1\Q3=Q3AQ1;Q3=O2Q1KQ1FQ3AQ1;Q1FO2S3TOBQ1>Q3MQ3AQ1;Q3MO2S3UO<Q1dg00kWS3VO1Q1JQ3VO1g011gS3WQ1;O1g012ES3XQ1;O1g016YS3Yg013GS3ZQ1;O1g0142S3[g014QS3\Q3\g0151S3]g017=S3^Q1;g02XcS3_Q1;g019US3`Q1;Q3=O2Q3`Q1;Q1FO2S3aO3g01:XS3bQ3`Q1;Q3MO2S3cO4g01:8S3dO7g01;bQ3ZQ1;O1Q3]O2S3eg01<Df0f2Q3Ag00T<S3fg00cdS3gO2Q1IQ3fg01=6f0f2O2Q3gO3dg01=bQ1;Q3?f1O3O4S3hi224__ffpB2122i238__varmappB2123i245__witpB2124Q3Nf0i257__arithpB2125O4S3iO4O6Q1@Q19Q3FQ1>Q1YO2Q1Kf0O4Q3Gf0Q1>Q1YQ3HQ3IQ3FQ1YQ1KO2S3jQ1>O2Q3KQ1DQ3;Q1FO2S3kQ3MO2S3lQ3OQ3PQ1;Q3IQ2[Q3KQ3QQ3jQ3kQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1YQ3;Q3AQ1;Q3;O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q3;O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3lf0pB2125O4S3mO4O6Q1@Q19Q3FQ1>Q1WO2Q1Kf0O4Q3Gf0Q1>Q1WQ3HQ3IQ3FQ1WQ1KO2S3nQ1>O2Q3KQ1DQ39Q1FO2S3oQ3MO2S3pQ3OQ3PQ1;Q3IQ2[Q3KQ3QQ3nQ3oQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1WQ39Q3AQ1;Q39O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q39O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3pf0pB2125O4S3qO4O6Q1@Q19Q3FQ1>Q1TO2Q1Kf0O4Q3Gf0Q1>Q1TQ3HQ3IQ3FQ1TQ1KO2S3rQ1>O2Q3KQ1DQ37Q1FO2S3sQ3MO2S3tQ3OQ3PQ1;Q3IQ2[Q3KQ3QQ3rQ3sQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1TQ37Q3AQ1;Q37O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q37O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3tf0pB2125O4S3uO4O6Q1@Q19Q3FQ1>Q1SO2Q1Kf0O4Q3Gf0Q1>Q1SQ3HQ3IQ3FQ1SQ1KO2S3vQ1>O2Q3KQ1DQ35Q1FO2S3wQ3MO2S3xQ3OQ3PQ1;Q3IQ2[Q3KQ3QQ3vQ3wQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1SQ35Q3AQ1;Q35O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q35O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3xf0pB2125O4S3yO4O6Q1@Q19Q3FQ1>Q1OO2Q1Kf0O4Q3Gf0Q1>Q1OQ3HQ3IQ3FQ1OQ1KO2S3zQ1>O2Q3KQ1DQ33Q1FO2S3{Q3MO2S3|Q3OQ3PQ1;Q3IQ2[Q3KQ3QQ3zQ3{Q3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1OQ33Q3AQ1;Q33O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q33O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3|f0pB2125O4S3}O4O6Q1@Q19Q3FQ1>Q1KO2Q1Kf0O4Q3Gf0Q1>Q1KQ3HQ3IQ3FQ1KQ1KO2S3~Q1>O2Q3KQ1GQ3MO2S40Q3OQ3PQ1;Q3IQ2[Q3KQ3QQ3~Q1GQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1KQ1FQ3TQ1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3aQ3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q40f0pB2125O4S41O4O6Q1@Q19Q3FQ1>Q1AO2Q1Kf0O4Q3Gf0Q1>Q1AQ3HQ3IQ3FQ1AQ1KO2S42Q1>O2Q3KQ1DQ3?Q1FO2S43Q3MO2S44Q3OQ3PQ1;Q3IQ2[Q3KQ3QQ42Q43Q3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1AQ3?Q3AQ1;Q3?O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q3?O2S45Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q44f0pB2125O4S46O4O6Q1@Q19Q3FQ1AQ1\O2Q1Kf0O4Q3Gf0Q1AQ1\Q3iO4O6Q1@Q19Q3FQ1AQ1YO2Q1Kf0O4Q3Gf0Q1AQ1YQ3mO4O6Q1@Q19Q3FQ1AQ1WO2Q1Kf0O4Q3Gf0Q1AQ1WQ3qO4O6Q1@Q19Q3FQ1AQ1TO2Q1Kf0O4Q3Gf0Q1AQ1TQ3uO4O6Q1@Q19Q3FQ1AQ1SO2Q1Kf0O4Q3Gf0Q1AQ1SQ3yO4O6Q1@Q19Q3FQ1AQ1OO2Q1Kf0O4Q3Gf0Q1AQ1OQ3}O4O6Q1@Q19Q42Q1Kf0O4Q3Gf0Q1AQ1KQ41O4O6Q1@Q19Q3FQ1AQ1AO2Q1Kf0O4Q3Gf0Q1AQ1AQ46O4O6Q1IQ1MQ1NQ1LQ1@Q19Q1AQ1Kf0O4Q1NQ1LQ1@Q19Q1KQ1Kf0O4Q1NQ1LQ1@Q19Q1OQ1Kf0O4Q1NQ1LQ1@Q19Q1SQ1Kf0O4Q1NQ1LQ1@Q19Q1TQ1Kf0O4Q1NQ1LQ1@Q19Q1WQ1Kf0O4Q1NQ1LQ1@Q19Q1YQ1Kf0O4Q1NQ1LQ1@Q19Q1\Q1Kf0O4Q1NQ1LQ1@Q19Q1>Q1Kf0O4Q1NQ1LQ1@Q19Q1]Q1Kf0O4Q1NQ1LQ1@Q19Q1^Q1Kf0O4Q1NQ1LQ1@Q19Q1_Q1Kf0O4Q1NQ1LQ1@Q19Q1`Q1Kf0O4Q1NQ1LQ1@Q19Q1aQ1Kf0O4Q1NQ1LQ1@Q19Q1bQ1Kf0O4Q1NQ1LQ1@Q19Q1cQ1Kf0O4Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S47Q3DO3eQ1<Q2WQ1FO2g03\eS48Q2NQ2GQ1FQ1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q45Q3bQ3aO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3KQ3?Q1FO2f0pB2125S49O4O6Q1<Q2UQ1FO2Q48Q2NQ2DQ1FQ49O4O6Q1<Q2SQ1FO2Q48Q2NQ2AQ1FQ49O4O6Q1<Q2QQ1FO2Q48Q2NQ2>Q1FQ49O4O6Q1<Q2OQ1FO2Q48Q2NQ1GQ1FQ49O4O6Q1<Q3CQ1FO2Q48Q2NQ1FQ1FQ49O4O6Q1<Q2HQ1FO2Q48Q1CQ2GQ1FQ49O4O6Q1<Q2EQ1FO2Q48Q1CQ2DQ1FQ49O4O6Q1<Q2BQ1FO2Q48Q1CQ2AQ1FQ49O4O6Q1<Q2?Q1FO2Q48Q1CQ2>Q1FQ49O4O6Q1<Q1HQ1FO2Q48Q1CQ1GQ1FQ49O4O6Q1<Q3BQ1FO2Q48Q1CQ1FQ1FQ49O4O6Q1IQ1MQ47g03]LS4:Q1Lg03]iS4;g00nAS4<Q4<Q4<Q4<Q4<Q4<Q4<Q4<g00n`O1O1O1O1O1O1O1O1S4=Q1CO2Q4;Q4=Q2NO2O3O3eQ1IQ1Mg03^ff0O1Q4:Q1Lg03_jS4>Q1BO1Q4>Q2MO1O3O3ei261rpB0126o").
Qed.

Definition rnd_bytes (d : EntryDraw) : list byte := at_random_bytes (ed_random d).
Lemma rnd_bytes_length : forall d, length (rnd_bytes d) = 16%nat.
Proof. reflexivity. Qed.

Lemma rnd_bytes_split : forall d,
  rnd_bytes d = le8 (Z_to_bv 64 (draw_canary d)) ++ le8 (Z_to_bv 64 (draw_secret d)).
Proof. intros d. apply at_random_bytes_split. Qed.

Definition entry_atop (en : ExecEntry) : Z := (bv_unsigned (en_sp en) - stack_max_size)%Z.
Definition entry_secret (en : ExecEntry) : Z := draw_secret (en_draw en).
Definition entry_canary (en : ExecEntry) : Z := draw_canary (en_draw en).










Lemma geom_of_launch : forall v inp (sp brk mbase : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  geom_ok (kb_rseq (in_kernel inp)) sp (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp).
Proof.
  intros v inp sp brk mbase draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as (_ & (_ & _ & Hhi) & _).
  unfold launch_sp_hi, align_down16 in Hhi. unfold geom_ok, head_len, lsb.
  pose proof (Z.mod_pos_bound
    (bv_unsigned (ed_top draw) - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp) (in_execfn inp)))
    16 ltac:(lia)) as Hm.
  lia.
Qed.

Lemma top_of_launch : forall inp (sp brk mbase : word) draw,
  entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp ->
  (bv_unsigned (ed_top draw) <= sp_window_hi)%Z.
Proof.
  intros inp sp brk mbase draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as ((_ & Htop & _) & _ & _). exact Htop.
Qed.

Lemma block_head_size_le : forall rseq argv envp,
  (Z.of_nat (block_head_size rseq argv envp)
   <= 8 * Z.of_nat (length argv) + 8 * Z.of_nat (length envp) + 512)%Z.
Proof.
  intros rseq argv envp.
  unfold block_head_size, block_items, auxv_size, auxv_count.
  pose proof (Nat.mod_upper_bound
                (length argv + length envp + 3) 2 ltac:(lia)).
  destruct rseq; lia.
Qed.

Lemma launch_sp_le_top : forall inp (top sp : word),
  valid_launch_sp top inp sp ->
  (bv_unsigned sp <= bv_unsigned top)%Z.
Proof.
  intros inp top sp [_ [_ Hhi]].
  unfold launch_sp_hi, align_down16 in Hhi.
  pose proof (Nat2Z.is_nonneg
    (launch_string_bytes (in_argv inp) (in_envp inp) (in_execfn inp))).
  pose proof (Nat2Z.is_nonneg
    (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp))).
  pose proof (Z.mod_pos_bound
    (bv_unsigned top - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp))) 16 ltac:(lia)).
  lia.
Qed.

Lemma launch_top_minus_sp : forall inp (top sp : word),
  valid_launch inp ->
  valid_launch_sp top inp sp ->
  (bv_unsigned top - bv_unsigned sp <= 2101782)%Z.
Proof.
  intros inp top sp [_ Hb] [_ [Hlo _]].
  unfold launch_bytes, e2big_limit in Hb.
  unfold launch_sp_lo, align_down16 in Hlo.
  pose proof (block_head_size_le (kb_rseq (in_kernel inp))
                (in_argv inp) (in_envp inp)).
  pose proof (Z.mod_pos_bound
    (bv_unsigned top - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp))
     - 4095) 16 ltac:(lia)).
  lia.
Qed.

Lemma page_round_up_Z_fixed : forall n,
  (n mod page_size = 0)%Z -> page_round_up_Z n = n.
Proof.
  intros n Hn. unfold page_round_up_Z, page_size in *.
  apply Z.mod_divide in Hn; [|lia]. destruct Hn as [k Hk]. subst n.
  replace (k * 4096 + 4096 - 1)%Z with (k * 4096 + 4095)%Z by lia.
  rewrite Z.div_add_l by lia.
  replace (4095 / 4096)%Z with 0%Z by reflexivity. lia.
Qed.

Lemma mmap_gap_sv48 : forall kb,
  mmap_gap Sv48 kb
  = (let g := (stack_max_size + (stack_guard_gap_bytes kb
                 + if kb_aslr kb then stack_rnd_max else 0))%Z in
     if (g <? mmap_min_gap)%Z then mmap_min_gap else g).
Proof.
  intros kb. pose proof (stack_guard_gap_bytes_bounds kb) as Hgg.
  unfold mmap_gap. cbv zeta.
  rewrite Z.mod_small
    by (unfold two_pow_64, stack_max_size, stack_rnd_max;
        destruct (kb_aslr kb); lia).
  assert (Hmax : mmap_max_gap Sv48 = 117281240296105%Z)
    by (vm_compute; reflexivity).
  rewrite !Hmax.
  unfold mmap_min_gap in *. rewrite !Z.gtb_ltb.
  destruct (kb_aslr kb); cbv beta iota delta [andb];
  [ destruct (stack_max_size
              <? stack_max_size + (stack_guard_gap_bytes kb + stack_rnd_max))%Z
      eqn:Ein
  | destruct (stack_max_size
              <? stack_max_size + (stack_guard_gap_bytes kb + 0))%Z
      eqn:Ein ];
  try apply Z.ltb_lt in Ein; try apply Z.ltb_ge in Ein;
  cbv beta iota delta [andb];
  repeat (match goal with
          | |- context [(?x <? ?y)%Z] =>
              let E := fresh "E" in destruct (x <? y)%Z eqn:E;
              [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
          end;
          cbv beta iota delta [andb]);
  unfold stack_max_size, stack_rnd_max in *; lia.
Qed.

Lemma mmap_gap_sv48_mod : forall kb,
  (mmap_gap Sv48 kb mod page_size = 0)%Z.
Proof.
  intros kb.
  assert (H4096 : forall x : Z, ((4096 * x) mod 4096 = 0)%Z)
    by (intro x; rewrite Z.mul_comm; apply Z_mod_mult).
  rewrite mmap_gap_sv48. cbv zeta.
  unfold stack_guard_gap_bytes, mmap_min_gap, stack_max_size,
    stack_rnd_max, page_size.
  destruct (_ <? _)%Z;
    [ replace (128 * 1024 * 1024)%Z with (4096 * 32768)%Z by reflexivity;
      apply H4096 |].
  destruct (kb_aslr kb);
    [ replace (8 * 1024 * 1024
               + (4096 * stack_guard_gap_pages kb + 1073737728))%Z
        with (4096 * (264191 + stack_guard_gap_pages kb))%Z by lia
    | replace (8 * 1024 * 1024 + (4096 * stack_guard_gap_pages kb + 0))%Z
        with (4096 * (2048 + stack_guard_gap_pages kb))%Z by lia ];
    apply H4096.
Qed.

Lemma stack_window_lo_ge_sp : forall inp (sp brk0 mbase : word) draw,
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp ->
  (bv_unsigned sp - stack_max_size
   <= stack_window_lo (in_kernel inp) mbase draw)%Z.
Proof.
  intros inp sp brk0 mbase draw (_ & Hsp & _).
  pose proof (launch_sp_le_top inp (ed_top draw) sp Hsp).
  unfold stack_window_lo.
  apply Z.le_trans with (bv_unsigned (ed_top draw) - stack_max_size)%Z;
    [lia | apply Z.le_max_l].
Qed.

Lemma launch_base_gap_le : forall kb mbase,
  valid_launch_base Sv48 kb mbase ->
  (bv_unsigned mbase + stack_guard_gap_bytes kb
   <= va_stack_top Sv48
      - (if kb_aslr kb then 0x407ff000 else 8 * 1024 * 1024))%Z.
Proof.
  intros kb mbase (r & Hr & _ & _ & Heq).
  pose proof (stack_guard_gap_bytes_bounds kb) as Hgg.
  rewrite Heq. unfold mmap_base_of.
  assert (Hdiv : (page_size
                  | va_stack_top Sv48 - mmap_gap Sv48 kb - page_size * r)%Z).
  { apply Z.divide_sub_r; [apply Z.divide_sub_r|].
    - exists 34359738368%Z. vm_compute. reflexivity.
    - apply Z.mod_divide; [unfold page_size; lia|]. apply mmap_gap_sv48_mod.
    - exists r. unfold page_size. lia. }
  rewrite page_round_up_Z_fixed
    by (apply Z.mod_divide; [unfold page_size; lia | exact Hdiv]).
  rewrite mmap_gap_sv48. cbv zeta.
  unfold mmap_min_gap, va_stack_top, sp_window_hi, stack_max_size,
    stack_rnd_max, page_size in *.
  destruct (kb_aslr kb); cbv beta iota;
  repeat (match goal with
          | |- context [(?x <? ?y)%Z] =>
              let E := fresh "E" in destruct (x <? y)%Z eqn:E;
              [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
          end;
          cbv beta iota);
  lia.
Qed.


Lemma stack_window_lo_valid : forall inp (sp brk0 mbase : word) draw,
  valid_launch inp ->
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp ->
  (stack_window_lo (in_kernel inp) mbase draw
   <= bv_unsigned sp + 2244095 - stack_max_size)%Z.
Proof.
  intros inp sp brk0 mbase draw Hlaunch (Htop & Hsp & Hbase).
  pose proof (launch_top_minus_sp inp (ed_top draw) sp Hlaunch Hsp) as Hd.
  pose proof (launch_base_gap_le (in_kernel inp) mbase Hbase) as Hg.
  destruct Htop as (_ & Hhi & Hlo).
  unfold stack_window_lo, stack_max_size,
    va_stack_top, sp_window_hi, stack_rnd_max, page_size in *.
  destruct (kb_aslr (in_kernel inp)); cbv beta iota in Hg, Hlo;
    apply Z.max_lub; lia.
Qed.
End InitMem.

Module Str_cpy.



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import StrFun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma wr_at_app : forall segs m a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
  wr_at segs m a (n1 + n2) <-> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
  intros segs m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i)%Z with (a + (n1 + i))%Z by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i)%Z with (a + n1 + (i - n1))%Z by lia. apply HB. lia.
Qed.

Lemma rw_cells_app : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.


Lemma rw_cells_CB_split_at : forall segs m A n bs k, (k <= n)%nat ->
  rw_cells segs m A [CB n bs] ->
  rw_cells segs m A [CB k (firstn k bs)] /\ rw_cells segs m (A + Z.of_nat k) [CB (n - k)%nat (skipn k bs)].
Proof.
  intros segs m A n bs k Hk H.
  pose proof (rw_cells_CB_length segs m A n bs H) as L.
  pose proof (rw_cells_split_CB segs m A [] n bs [] [k; (n - k)%nat] H ltac:(cbn; lia)) as H2.
  cbn [mk_CB_cells app] in H2.
  apply (proj1 (rw_cells_app segs m A [_] _)) in H2. destruct H2 as [Ha Hb].
  cbn [cells_size csize Nat.add] in Hb. rewrite Nat.add_0_r in Hb.
  split; [exact Ha|].
  replace (skipn k bs) with (firstn (n - k) (skipn k bs)); [exact Hb|].
  apply firstn_all2. rewrite skipn_length. lia.
Qed.

Lemma rw_cells_CB_join : forall segs m A k1 bs1 k2 bs2,
  rw_cells segs m A [CB k1 bs1] -> rw_cells segs m (A + Z.of_nat k1) [CB k2 bs2] ->
  rw_cells segs m A [CB (k1 + k2)%nat (bs1 ++ bs2)].
Proof.
  intros segs m A k1 bs1 k2 bs2 H1 H2.
  pose proof (rw_cells_CB_length segs m A k1 bs1 H1) as L1.
  pose proof (rw_cells_CB_length segs m _ k2 bs2 H2) as L2.
  assert (H : rw_cells segs m A ([CB k1 bs1] ++ [CB k2 bs2])).
  { apply (proj2 (rw_cells_app segs m A [_] [_])). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  pose proof (rw_cells_merge segs m A [] ([CB k1 bs1] ++ [CB k2 bs2]) []) as M.
  rewrite app_nil_r in M. cbn [app cells_size cells_bytes csize cbytes] in M.
  rewrite app_nil_r, Nat.add_0_r in M. apply M. exact H.
Qed.


Lemma le8_ld : forall w : list byte, length w = 8%nat -> le8 (bv_extract 0 64 (le_bytes_to_word w)) = w.
Proof.
  intros w Hl. unfold le8, word_to_le_bytes.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  unfold le_bytes_to_word. rewrite Z_to_bv_unsigned.
  pose proof (le_val_range (map bv_unsigned w) (bytes_ok_map w)) as Hr. rewrite length_map, Hl in Hr.
  rewrite bytes_le_to_Z_le_val in *.
  change (256 ^ Z.of_nat 8) with (bv_modulus 64) in Hr.
  rewrite !(bv_wrap_small 64 (le_val _)) by lia.
  rewrite <- bytes_le_to_Z_le_val, <- Hl. apply Z_to_le_bytes_to_Z.
Qed.

Lemma firstn_add_split : forall {X} (l : list X) p k, firstn (p + k) l = firstn p l ++ firstn k (skipn p l).
Proof.
  intros X l p k. revert l. induction p as [|p IH]; intros [|x l]; cbn; try reflexivity.
  - now destruct k.
  - rewrite IH. reflexivity.
Qed.

Lemma upd_bytes_prefix : forall (bs buf xs : list byte) (p : nat),
  firstn p bs = firstn p buf -> firstn (length xs) (skipn p buf) = xs -> (p + length xs <= length bs)%nat ->
  (p + length xs <= length buf)%nat ->
  firstn (p + length xs) (upd_bytes bs p xs) = firstn (p + length xs) buf.
Proof.
  intros bs buf xs p Hp Hx Hl Hlb. unfold upd_bytes.
  assert (Lp : length (firstn p bs) = p) by (rewrite firstn_length; lia).
  rewrite firstn_app, Lp, firstn_all2 by lia. replace (p + length xs - p)%nat with (length xs) by lia.
  rewrite firstn_app_exact.
  rewrite firstn_add_split, Hp, Hx. reflexivity.
Qed.
End Str_cpy.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Definition ms_facts (A n i : Z) (k : nat) : Prop :=
  (0 <= i /\ i + Z.of_nat k <= n /\ 0 <= A /\ A + n <= 2^64)%Z.

Lemma ms_store_ok : forall segs m A n bs i k a,
  u8arr segs m A bs -> length bs = Z.to_nat n -> ms_facts A n i k -> a = wa (A + i) ->
  store_ok segs m a k = true.
Proof.
  intros segs m A n bs i k a ARR LEN (Hi & Hk & _) Ha.
  eapply (u8arr_store_ok_n segs m A bs i k a ARR); [lia | rewrite LEN; lia | exact Ha].
Qed.

Lemma ms_store : forall segs m0 m A n bs cb (Q : Z -> Prop) i k a,
  u8arr segs m A bs -> filled cb bs Q -> length bs = Z.to_nat n ->
  mem_inv segs m -> munch [(A, A + n)]%Z m0 m -> wmono segs m0 m ->
  ms_facts A n i k -> a = wa (A + i) ->
  u8arr segs (write_to_mem m a (repeat cb k)) A (upd_bytes bs (Z.to_nat i) (repeat cb k)) /\
  filled cb (upd_bytes bs (Z.to_nat i) (repeat cb k)) (fun j => Q j \/ (i <= j < i + Z.of_nat k)%Z) /\
  length (upd_bytes bs (Z.to_nat i) (repeat cb k)) = Z.to_nat n /\
  mem_inv segs (write_to_mem m a (repeat cb k)) /\ munch [(A, A + n)]%Z m0 (write_to_mem m a (repeat cb k)) /\
  wmono segs m0 (write_to_mem m a (repeat cb k)).
Proof.
  intros segs m0 m A n bs cb Q i k a ARR FIL LEN MI MU WM MF Ha.
  assert (SOK : store_ok segs m a (length (repeat cb k)) = true).
  { rewrite repeat_length. eapply ms_store_ok; eauto. }
  destruct MF as (Hi & Hk & A0 & An). subst a.
  split; [|split; [|split; [|split; [|split]]]].
  - apply (u8arr_write_bytes segs m A bs i _ ARR); [lia|]. rewrite repeat_length, LEN. lia.
  - apply filled_updZ; [exact FIL | lia | rewrite LEN; lia].
  - rewrite upd_bytes_length; [exact LEN|]. rewrite repeat_length, LEN. lia.
  - apply mem_inv_store; assumption.
  - apply munch_write; [exact MU | lia | rewrite repeat_length; lia |]. cbn [inside]. left. rewrite repeat_length. lia.
  - apply wmono_write. exact WM.
Qed.


Ltac ms_arr_store MF bytes_tac :=
  lazymatch goal with
  | ARR : u8arr ?segs ?m ?A ?bs, FIL : filled ?cb ?bs ?Q, LEN : length ?bs = Z.to_nat ?n,
    MI : mem_inv ?segs ?m, MU : munch _ ?m0 ?m, WM : wmono ?segs ?m0 ?m
    |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m ?a ?bs0) _) =>
    lazymatch type of MF with ms_facts _ _ ?i ?k =>
     let xs := eval cbv beta iota delta [repeat] in (repeat cb k) in
     let kz := eval vm_compute in (Z.of_nat k) in
     replace (write_to_mem m a bs0) with (write_to_mem m (wa (A + i)%Z) xs)
       by (apply (f_equal2 (write_to_mem m)); [ unfold wa; first [ reflexivity | f_equal; lia | rewrite ?Z.add_0_r; apply Z_to_bv_bv_unsigned ] | bytes_tac ]);
     let ARR' := fresh "ARR" in let FIL' := fresh "FIL" in let LEN' := fresh "LEN" in
     let MI' := fresh "MI" in let MU' := fresh "MU" in let WM' := fresh "WM" in
     destruct (ms_store segs m0 m A n bs cb Q i k _ ARR FIL LEN MI MU WM MF eq_refl)
       as (ARR' & FIL' & LEN' & MI' & MU' & WM');
     change (repeat cb k) with xs in ARR', FIL', LEN', MI', MU', WM';
     change (repeat cb k) with xs;
     cbv beta in FIL'; change (Z.of_nat k) with kz in FIL';
     clear ARR FIL LEN MI MU WM MF;
     repeat match goal with
     | H : store_ok segs m _ _ = true |- _ => clear H
     | H : ov_read_bytes segs m _ _ = Some _ |- _ => clear H
     end;
     let m' := fresh "m" in remember (write_to_mem m (wa (A + i)%Z) xs) as m' eqn:Heqm; clear Heqm; try clear m;
     let bs' := fresh "bs" in remember (upd_bytes bs (Z.to_nat i) xs) as bs' eqn:Heqbs; clear Heqbs; try clear bs;
     rename ARR' into ARR; rename FIL' into FIL; rename LEN' into LEN;
     rename MI' into MI; rename MU' into MU; rename WM' into WM
    end
  end.

Ltac mst i k bytes_tac :=
  lazymatch goal with
  | ARR : u8arr ?segs ?m ?A ?bs, LEN : length ?bs = Z.to_nat ?n |- _ =>
    let MF := fresh "MF" in let SOK := fresh "SOK" in
    assert (MF : ms_facts A n i k) by (unfold ms_facts; lia);
    pose proof (ms_store_ok segs m A n bs i k (wa (A + i)) ARR LEN MF eq_refl) as SOK; unfold wa in SOK;
    zstep; [ ms_arr_store MF bytes_tac | .. ]
  end.

