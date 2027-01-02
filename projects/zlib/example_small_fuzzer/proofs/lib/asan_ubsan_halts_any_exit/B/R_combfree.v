                                                  

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_small R_m2s R_cache_defs R_classid.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_combfree () := "C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega5Psatz07K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06I47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z:div_uniqueC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z9mod_smallC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z9land_onesC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums1Z03C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions8bv_swrapC56Stdlib6ZArith6BinInt1Z7mod_addC56Stdlib6ZArith6BinInt1Z8add_commC56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs=swrap32_smallC35stdpp7tactics<f_equal_helpC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs<wrap32_smallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_divuwK47Corelib4Init9Datatypes4bool02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree7size_e2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass9ClassSizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass4allbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B9R_classid8brute_eqI47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs5SB_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree8gbb_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass?ClassSize_rangeC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega5Tauto8GFormula01C56Stdlib6ZArith6BinInt1Z7comparec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree6zal_exI47Corelib4Init5Logic2ex00K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSI47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC45stdpp9bitvector;definitions6bv_addK4ELinuxProcessSemantics5Riscv3Sem4core01K47Corelib4Init9Datatypes4prod01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_slliC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_subC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_subK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge9zr_shiftrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiK4ELinuxProcessSemantics5Riscv5Instr5instr08C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem7mul_divC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_divuwK4ELinuxProcessSemantics5Riscv5Instr5instr0CC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:zb_shl_shrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateAunsigned_lit_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:zr_mod_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5m_mulK4ELinuxProcessSemantics5Riscv5Instr5instr0BC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_sltuC56Stdlib6ZArith6BinInt1Z3b2zK46Stdlib9micromega=RingMicromega5Psatz01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:v_sltu_b2zC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_sltuC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_andC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_andC56Stdlib6ZArith6BinInt1Z9land_commC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_donec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree>v_divuw_regionC56Stdlib6ZArith6BinInt1Z;le_gt_casesC47Corelib4Init9Datatypes4negbK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z6leb_leC46Stdlib4Bool4Bool=negb_true_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_sllC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_sllC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_sraiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_sraic99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree:size_e2_okc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree<land31_smallc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree<shr32_regionC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz03K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr5aluop0:C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs:i_spacebegC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s>kHighShadowEndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs4INSTc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree7gbb_pc0I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1N01I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06K4ELinuxProcessSemantics5Riscv5Instr5aluop02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K4ELinuxProcessSemantics5Riscv5Instr5mulop06I47Corelib4Init9Datatypes3nat00K4ELinuxProcessSemantics5Riscv5Instr5mulop01K4ELinuxProcessSemantics5Riscv5Instr5aluop05c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree7gbb_pc1K4ELinuxProcessSemantics5Riscv5Instr5aluop08c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree:rtail_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState:interp_effC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;lift_resultK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState8step_genC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState=Z_to_bv_plus0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_addr_varC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad2C47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfreeCclass_of_addr_shiftC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlC46Stdlib9micromega8ZifyInst7Inj_Z_Zc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:R_combfree>drdealloc_post".
From Ltac2 Require Ltac2.
Module KRX.
Import Ltac2.Ltac2.
Ltac2 rec kr_pos_int (c : constr) : int option :=
  if Constr.equal c 'xH then Some 1 else
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f a =>
    if Constr.equal f 'xO then (match kr_pos_int (Array.get a 0) with Some n => if Int.lt n 1099511627776 then Some (Int.mul 2 n) else None | None => None end)
    else if Constr.equal f 'xI then (match kr_pos_int (Array.get a 0) with Some n => if Int.lt n 1099511627776 then Some (Int.add 1 (Int.mul 2 n)) else None | None => None end)
    else None
  | _ => None
  end.
Ltac2 rec kr_pos_mk (n : int) : constr :=
  if Int.le n 1 then 'xH else
  let r := kr_pos_mk (Int.asr n 1) in
  if Int.equal (Int.land n 1) 0 then constr:(xO $r) else constr:(xI $r).
Ltac2 rec kr_fixz (kr_seen : int list ref) (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f a =>
    if Bool.and (Int.equal (Array.length a) 1) (Constr.equal f 'Z.pos) then
      (match kr_pos_int (Array.get a 0) with
       | Some n => (if Bool.and (Int.ge n 100000) (Int.lt n 900000) then kr_seen.(contents) := n :: kr_seen.(contents) else ()); if Bool.and (Int.ge n 802136) (Int.lt n 802440) then (let r := kr_pos_mk (Int.sub n 1664) in constr:(Z.pos $r)) else c
       | None => c end)
    else Constr.Unsafe.map (kr_fixz kr_seen) c
  | _ => Constr.Unsafe.map (kr_fixz kr_seen) c
  end.
Ltac2 kr_run1 (tab : string) (secs : string list) (s : string) : unit :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  let kr_seen := { contents := [] } in
  let c := kr_fixz kr_seen c in
  Std.exact_no_check c;
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (kr_fixz kr_seen b))) (ph.(contents)).
End KRX.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_combfree ()) [] "h04__x1h11rh21Hh32Hkh47__arithh54__ffh66__sat0h78__varmaph85__with91kh:1qh;1xp;2p;3p;1p;4p;6p;8p;7g0000j28Tg000Lj22Tg000lj30Tg001Fj23Tg001cj27Tg002@j25Tg002]j2CTg003Nj21Tg003jj1=Tg004Jj1<Tg004jj2;Tg005Hj1:Tg005fj19Tg006Qj2LTg0074j2KTg007Wj44Tg008Bj1JTg008dj6ITg009Hj8BTg009lj2@Tg00:Nj2ATg00:hj2?Tg00;Tj3>Tg00<3j4DTg00<ej3ETg00=Fj6FTg00=bj4GTg00><j7HTf1R0g00>`R1g00??R2P2g00?_R3f0R4g00@?FHp=6g00@_R5g00A=R6f2R7'8f3R8,27=050P5f4R9f5R:/34/78505X:51589P51289159:,3:/749059X151C891168116:f6R;,2:,16[[g00A[R:#=%<:1;50%:5%95R:P1P2P2P3P51L56R<g00BGg00Bn,K5R=C4,6:%J2P:P1P2P2P3P5P=g00CSP<C4,6:EIGB1@:3P4P7g00D:R:g00DZR3'A1?47=0:3dA>560CDb5b7b8X051864A0506g00E:[[^05P4P;P8O2b4b69E89P7P4EFCGW2W3X15X;5W9o"). Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call bsegs m mm MU WM end end.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Lemma class_of_addr_shift : forall c off, (0 <= c < 32)%Z -> (0 <= off < 2^32)%Z ->
  Z.shiftr (Z.shiftl (c * 2^32 + off) 27 mod 18446744073709551616) 59 = c.
Proof.
ltac2:(KReplay.run1 (kr_t_R_combfree ()) [] "h02Hah14__x1h27__arithh34__ffh46__sat0h56__sat1h68__varmaph75__with84__x2h96__sat2h:6__sat3h;6__sat4h<6__sat5h=1zh>4__p1h?1Hh@2HchA4HoffhB6__sat6hC6__sat7hD1chE3offp;1p;2p;3p;4p;6p;7p;8g00EWj10Tg00F<j15Tg0000j23Tg00FZj2:Tg00G5j2ITg00GRj1=Tg001Fj26Tg000Lj2ETg00H7j2TTg002@j2DTg00HWj2LTg00I?j3JTg003jj1qTg004Jj1oTg004jj2WTg00Icj1cTg00JAj4bTg005Hj1aTg005fj1^Tg0074j2VTg006Qj2?Tg00J_j1HTg00K=j3GTg00K`j3MTg007Wj4FTg009lj2]Tg00:Nj2\Tg00:hj2[Tg000lj3UTg00;Tj3ZTg00<3j4YTg00LCj2STg00Llj1ATg00MKj2BTg00N4j3RTg00N]j2CTg00OIj2QTg00P5j3KTg008Bj1tTg00PUj6sTg00Q9j7rTg00Q]j2pTg003Nj2XTg00R7j6nTg00R[j4gTg00S7j3fTg00SZj6NTg00=Fj6eTg00T8j3dTg00Taj2hTg00UAj3iTg001cj2jTg00Ujj3kTg00><j7lTg00VMj3mTg00W6j7`Tg009Hj8_Tg00A=R0f0R1'Xp=1%01#0#0#0p=Of2R2f1R3'6/j1p=4%01#0#0#0#0#0#0#0p=8g00@_R4?U31p=7Ak431p=9P3g00>`R5g00??R6P6g00?_R7P1g00@?Flp=2Am431p=<P4P3g00WZP1CFp=;P4P3g00BGP1CFp=>P2P5P6P6P7P3P1F`p=@f3R8P5P6P6P7P2P3P1G_p=P%13R9g00BnR:#0R;#OR<#5R=,33':R>%5;R?/I=R@,33,:9R9P4A48@2RA%=:RB#0#=#=RC#5RD,I?RE'6RF%0<RG#0#O#8#8RH#8#8#8#8RI#0#O#5RJ,E1%=B#0#=#=RB#5RK'Tf4RL'7X=4P41EFJRJ1I?KRM'D171LX=41L?KRN130?RO%1KRP130M[[RQ%1?RRg00XARSAJ?K3UW0RT%1M\S^0RRU1L?=RV%1=130@[\ORWAJ?=3VSX0RRX%1@\S^0RRY1L?DRZ%1DR[130E[\OR\AJ?D3VSX0RR]%1E\S^0RR^g00A[R_#qR`%o_RaP41W42P3%c4RbCbRc%a4Rd%^4ReP41V4:R:1?4?Rf%HB5G4RB'91V4;R;%HC9G4fRC'9Rg5M4Rhg00CSRi%H<9G4fR<,9:=M4;/9CCF'21]e7RjP1P2g00D:Rkg00DZRl'\1[12=UkldAZ403CYRlb3b6b7X14X84163ERk941MRmA41@3/6E'7^14^84P1f9f:RnO2b2b4b5b9b:b;b<162E948M/7FP4168ERF94LMRo%5GRp,I?Rq,E1/DMf5Rr'7X=4P4Po1D1M/7rX=4P4PL1DoMPoPMPLPFPNPQPTPUPVPWPXPYPZP\P]P^p-0Rr%5H,S4RHg00X]Rs#ARt,B4Ru5R41B4sRs'<g00Y<Rv'C%At#ARt,B4Rw,<s/Cv,Qs=K_`5K_Pa1W43PdPe1?40Rx/;:,2eRy1>:<,2e5@e%t6RzPeP5P6P6P719:CRC,;x,2e1>CB,2e5@ePeP5P6P6P7P8EsFrCPPjPlb3b6b7X14W>%11131@':%1k13kM':/p2[^14^>rP116nERr,3M1Xr0':Pnf8O3b2b4b5b9b:b;b<PNPQPTPUPVPWPXPYPZP\P]P^P`PaPcPdP4PhPi19B:=M4gCF,2ePjPlb3b6b7X14X84A4M1k,7m^14^84P1Pnf;RmO2b2b4b5b9b:b;b<EnCg1EoqPNPQPTPUPVPWPXPY1L?p%1p130q[\OAJ?p3VSX0R%1q\S^0RPZP\P]P^%AtRt#A,B4,<s1B4t,<s/Cv'Q,QsAR4Hw%5I,S4=R4u/<s'</Cv=K_`5K_PaPcPdPe1;x;,2e1>;<,2e5@ePzPe1?4=,>:,2e9@eyPz1;xh,2e%HG9G4f,>h,2e5@eCPCPPjPlb3b6b7X14X84A42MFRF#113Fq':\>\9^14^84P1f<f=PnPmO4b2b4b5b9b:b;b<bBbC9foqENA4L@8/6EP1Eeb?1TJKPVPWPXPYP`PaPbPd1?4K,;x,2ePjPlb3b6b7PPP1b2b4b59dJKEN1hADPVPWPXPYP`PaPbPd1?4D,;x,2ePjPlb3b6b7P[P1b2b4b59iADENWAW@XE4XD4o"). Qed.

Lemma shr32_region : forall c off, (0 <= c)%Z -> (0 <= off < 2^32)%Z -> Z.shiftr (c * 2^32 + off) 32 = c.
Proof.
ltac2:(KReplay.run1 (kr_t_R_combfree ()) [] "h04__x1h17__arithh24__ffh36__sat0h46__sat1h58__varmaph65__with72Hah84__p1h94__x2h:2Hch;4Hoffh<1ch=3offh>1zp;2p;1p;3p;4p;7p;6p;8g003Nj20Tg00EWj11Tg00F<j1;Tg00G5j2BTg0000j22Tg00FZj25Tg001Fj26Tg001cj28Tg002@j2DTg000lj39Tg00HWj2ATg00I?j3@Tg003jj1?Tg004Jj1[Tg004jj2>Tg005Hj1VTg005fj1UTg006Qj27Tg0074j2=Tg007Wj44Tg00J_j1RTg00K=j3JTg00W6j7ITg008Bj1HTg00PUj6ETg00Q9j7FTg009Hj8GTg009lj2CTg00:Nj2KTg00:hj2LTg00;Tj3MTg00<3j4NTg00Q]j2OTg00Icj1PTg00JAj4QTg00Ujj3<Tg00K`j3:Tg00R7j6STg00R[j4TTg00H7j2ZTg00T8j3YTg00SZj6XTg00><j7WTf1R0g00>`R1g00??R2P2g00?_R3f0R4g00@?FWp=3g00@_R5g00A=R6/00R7g00BnR8#1R9#;R:%19#1#1#1R;#;R<'BR=,20,57R7P5f3R>/6=f2R?'8R@/D=RAf49954X>5P5P>PAP@P=P>P?1A:<RA126:106<RB126=[[RC106:RDg00XAREA@:<0UW7RF106=\E^7DRDp-0REg00A[RG#?RH%[GRG1>50%V5RI%U5RJP1P2P2P3PJP1P2P2P3P51756RKg00WZRL1=58R8C4,3JP5P8g00BG175:%R;5J5R;C4,3JFIR:%H2PJP1P2P2P3P:PJP1P2P2P3P>EEFFGG1CJ3R3P4P?g00D:R2g00DZR1'K1L4?=921dAM560CNR1b2b5b6X05W81064124='51O7?[^05^8EP4f5RE,2=10E6'5PEP>O3b1b3b4PAPCPFPDPHPGP51>5?P0%P5R?CQPIP5A<58;1=59R95:5g00CSA<5;8=:59C4,3JP3P1b2b5b6X05X95164=/8016=4/80595^05^95P4PEf6O2b1b3b4ESCT1Z@<PAPCPFPDPHPGP?PIP5PKPL175<C4,3JP3P1b2b5b6PBP4b1b3b49Y@<EXW;W:X=5W<o"). Qed.

Lemma land31_small : forall c, (0 <= c < 32)%Z -> Z.land c 31 = c.
Proof.
ltac2:(KReplay.run1 (kr_t_R_combfree ()) [] "h02Hah17__arithh24__ffh38__varmaph45__with54__x1h62Hch76__sat0h86__sat1h91ch:1zp;2p;1p;3p;4p;8p;6p;7g003Nj21Tg00EWj10Tg00F<j16Tg0000j25Tg00FZj29Tg00GRj1LTg00G5j2CTg000Lj2ATg000lj38Tg00HWj2>Tg00I?j3=Tg003jj1;Tg004Jj1:Tg004jj2UTg005Hj1TTg005fj1STg006Qj24Tg0074j2KTg007Wj43Tg008Bj1BTg00J_j1@Tg00K=j3DTg009Hj8ETg009lj2?Tg00:Nj2FTg00:hj2GTg00;Tj3HTg00<3j4ITg00S7j3JTg00Yhj1<Tg00ZFj2MTg00Icj1NTg00Zdj3OTg00SZj6PTg00><j7QTg00W6j7RTf1R0g00>`R1g00??R2P2g00?_R3f0R4g00@?FQp=2f2R5P1P2P2P3P0P4FRp=7g00@_R6g00A=R7/14g00BnR8#0R9#0#0#0#0#6R:,54'9R;P6%69R<%L9R9#6R='CR>,A0A8645X:61><=157<117=R?157>[[117<R@g00XARAA=<=0UW0117>\A^0@g00A[R@#;RA%:@R@1U60%T6RB%S6RCP1P2P2P3P61467R1g00WZRD1K68R8C3,2CREP6P8g00BGRF146:C3,2C57C%B2P6P8PF146<%@95D6C3,2C97CEGE1?C3R3P4P5g00D:REg00DZR9'F1G45=8E9dAH670CIR9b2b3b4X561170150>'9\;^56P4f4f3O2b1b7b89J0>%<=,M0PAP@%N6PBP6P1PD146=C3,2CP3P9b2b3b4P?P4b19O0=EPW6W9o"). Qed.

Lemma v_divuw_region : forall c off y, (0 <= c < 32)%Z -> (0 <= off < 2^32)%Z -> (2 <= y < 2^31)%Z ->
  v_divuw (Z_to_bv 64 (c * 2^32 + off)) (Z_to_bv 64 y) = Z_to_bv 64 (off / y).
Proof.
ltac2:(KReplay.run1 (kr_t_R_combfree ()) [] "h04__x1h17__arithh24__ffh36__sat0h46__sat1h56__sat2h66__sat3h78__varmaph85__with94__p1h:2Hah;1zh<4__x2h=4__p2h>6__sat4h?6__sat5h@1HhA2HchB4HoffhC2HyhD1bhE1chF3offhG1yp&0p;1p;2p;3p;4p;5p;8p;6p;7p100[Gp4p7210g00SZR0p4p710p8g00EWj18Tg00F<j1ATg00G5j2ETg003Nj2GTg00GRj1ITg00J_j1WTg00\3j1gTg00\Vj2<Tg00]<j2CTg00]Yj1dTg00^7j22j1wTg001Fj2MTg001cj2LTg00^]j2VTg002@j26Tg00_Gj2@Tg000lj30Tg000Lj2HTg00:Nj2STg00HWj2UTg0000j23Tg00I?j3NTg003jj1kTg004Jj1iTg004jj2aTg005Hj1fTg005fj1eTg006Qj2PTg0074j2XTg00K=j3OTg008Bj1cTg009lj2bTg00:hk205Tg00;Tk304Tg00<3k403Tg00FZj2>Tg00S7k302Tg00Icj1~Tg007Wj4KTg00_nj4zTg00`Oj2yTg00a1j1xTg00aOj4uTg00LCj2[Tg00Llj1FTg00MKj2DTg00N4j3ZTg00N]j2TTg00P5j3RTg00JAj4sTg00Ujj3YTg00b0j5rTg00b\j4qTg00c7j2pTg00d_j8oTg00=Fj6nTg00e<j1\Tg00eUj2mTg00f6j4tTP0j6]Tg00fQj2lTg00OIj2vTg00K`j3jTg00h8j2`Tg00i[j2{Tg00><j7^Tg00W6j7|Tg009Hj8}Tg008dj6hTg00PUk600Tg00VMk301Tg00A=R0f0R1'Gp=1%81#8#8#8p=;f2R2f1R3/31'>p=9g00@_R4P3g00WZP1CKp=BP3g00>`R5g00??R6P6g00?_R7P1g00@?R8F^p=:P2P5P6P6P7P4P3g00BGP1CKP8F^p=7P2P5P6P6P7P3P1F|p=4f3R8P5P6P6P7P2P3P1G}p=5P4f4R9P8P2P3P1E]p=?P3P5P6P6P7P1Ehp=_A0410p=JP3P5P6P6P7P1J00p=QB01431p==%12R5g00BnR:#8R;#;R<#AR=792%A;R>/E=R?99521G>2%I:#I#I#IR5#AR@,E>RA792P8%8<RB#WRC#gRDg00D:REPD%W<R</<1RF/C0%d:,2CRGf6RH/M?f5RI'LRJ,2C,VC,<</6F,@<,2Cn010000002000016I9RK,2CRL30X;41MI?RM/L9RNPEPD1<<9RO/C0PG16FO,@<,2Cn0100000020000=0DLX;4P8PEPD1C10PG1<<JRJ/61,@<,2Cn0100000020000=0DLX;4PEg00k>ROPEPDP1PG16J9,@<,2Cn0100000020000=0DLXDE1L9MRL1H1?904IX;41H9?RGA04I1X;4RFP9PF1S49PG1U>=RG130>RF%1=130?[[RP%1>RQg00XARRAN>=3UW:RS%1?\R^:QRT1U>@RU%1@130A[\FRVAN>@3VRX:QR@%1A\R^:QRWg00A[RX#kRY%iXRZ1a43R[%f4R\%e4R]1P40R^1X4:R:'B,:]R_1P4>R`=O4<Ra97]:Rb54]Rc%c6R6PcC51b]7R7P1P2g00DZRd,SE20512=0EddB04403H03Rdb2b7b8X04%11Re?91?%13Rf133?Rg'>Rh[^04P1f9RiPHO2b1b3b4b5b6:029?D?1HL?P9PIP?PGPPPSPTPUPVP@PWPYPZ%~4RLP\P4Pag00CSRjP^CK,:],_]P7Pdb2b7b8%J?g00E:Rk[P1b1b3b4b5b6CzD?PN1yM9D?%x<,E>,HN9049e1<<N9049RMePMP4PI161I,@<,2C16HI,2C50DX;4P4PD%wCRMPM1@<KPKPD\4/SM%1K13KAPIP9PGPPPSPTPUPVP@PWp-0RMPYPZP[P\P]1Q]8Rl94]_P6P_C5P7Pdb2b7b8X04W91>e3Pf[^04^9MP1f:Re/3?Pef7RmO3b1b3b4b5b6PGPPPSPTPUPVP@PWPYPZP[P\P]1B`:,:]Rn=4]lRlP6A7]^:C5P7Pdb2b7b8X04X9M1G>1Ro/>3Rp1303[^04^9MP113iARqPiPHO3b1b3b4b5b6RrCuPIP9PAPrPGPPPSPTPUPVP@PW%8B#;#;#;#;#;#;Rr#A,[4g00X]Rs#FRt#FRu,D45Z41D4tRt1D4sRs'='=g00Y<Rv'T=RXYPZP41a42P3PLCsRLP\P]1X4;R;,B`,:]1Q]954]P6P]1Q]I=4]bP6%W59O4`R59Y4;97]:C5C5P7Pdb2b7b8X04X<4X9MX=M1G>3/>21>9g1M8A,32[[^04^<4^9M^=MP1%1ePqPiPePHPmO6b1b3b4b5b6DrCq,pKGoPJP1Enb@1C80RJA0EJO%J9#\[%J8#\1C90=0EO[1m80PGPPPSPTPUPVP@PWPYPZP[P\P]PlP6P4P:PjP^CK,:],_]C5P7Pdb2b7b8X04X9M%J3Pk[\p^04^9MP1f8RM/3APMPIO3b1b3b4b5b6CtE]1<<8PGPPPSPTPUPVP@PWPYPZP[P\P]A7]:594]nRnP6PcC5P7Pdb2b7b8X04A9o1ARoPh[^04P1PMPIO2b1b3b4b5b6,l8D?12CNRI,VCPGPPPSPT%ABRB,U>RA%1B1E>BRc,30[\FRFAN>B3VRX:QRB%1c\R^:QRQPUPVP@PW%FuRu#F,D4/=s1D4uRu,=s/Tv'v%8r#A,[4=Z4t/=s,=u/Tv=RXY5RXPZPLP\P]1B^;,:]A7];a54]P6P]1P4=97]:94]_P6AY4:a=j4;R;,B^,:]AO4`CR`97];54]C5C5P7Pdb2b7b8X04X<4A9f3=1M2?/L8R?#1?9?c[\h^04^<4P1f;f<PMPiO4b1b3b4b5b6b>b?,`ND?12C8RN,VCPGPPPSPTPAPFPBPQPUPVP@PWPYPZP[P\P]PnP6A7]:`94]_C5P7Pdb2b7b8X04A9f3c\o^04P1PePmO2b1b3b4b5b6b>b?,`8D?1{IN1698,2C50DeWCWBWAXG4XF4XE4o"). Qed.

Definition size_e2 (c : Z) : Z :=
  (Z.land (Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl c 63))) 63 mod 18446744073709551616)
         (Z.shiftr (Z.shiftl 512 (Z.shiftr (c + -16) 1 mod 64) mod 18446744073709551616) 1)
   + Z.shiftl 512 (Z.shiftr (c + -16) 1 mod 64))%Z.
Lemma size_e2_ok : forall c, (17 <= c <= 30)%Z -> size_e2 c = ClassSize c.
Proof.
ltac2:(KReplay.run1 (kr_t_R_combfree ()) [] "h02Hch11ch21xp;1p;2p;3p;7g00EWj10Tg00GRj11Tg00F<j12Tg003Nj23Tg00FZj2;Tg00:Nj2:Tg00k^R0j19Tg00m>R1j15Tg00]<j26Tg00naj37Tg000lj34Tg010?j78Tg00@_R2g00BnR3#0#0#0#1#2R4f0R5'3%13#1#1#0#2R3,35';P0P1P4P3g00D:R1g00DZR0':%95%55'6X22?743=410df1P5F8W0W1o"). Qed.

Local Lemma sz_expr : forall c, (17 <= c <= 30)%Z ->
  (Z.land (bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl c 63))) 63)))
     (bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl 512 (bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (c + -16))) 1)) mod 64))) ) 1)))
   + Z.shiftl 512 (bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (c + -16))) 1)) mod 64))%Z = ClassSize c.
Proof.
  intros c H.
  assert (K1 : bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (c + -16))) 1)) = Z.shiftr (c + -16) 1).
  { rewrite (unsigned_lit (c + -16)) by lia. apply unsigned_lit. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.pow_1_r. lia. }
  rewrite K1.
  assert (B1 : bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl 512 (Z.shiftr (c + -16) 1 mod 64)))) 1)) = Z.shiftr (Z.shiftl 512 (Z.shiftr (c + -16) 1 mod 64) mod 18446744073709551616) 1).
  { set (Y := Z.shiftl 512 (Z.shiftr (c + -16) 1 mod 64)). rewrite (unsigned_lit_wrap Y).
    apply unsigned_lit. pose proof (Z.mod_pos_bound Y (2^64) ltac:(lia)).
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.pow_1_r. change 18446744073709551616%Z with (2^64)%Z. lia. }
  rewrite B1.
  rewrite (unsigned_lit_wrap (Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl c 63))) 63)).
  pose proof (size_e2_ok c H) as S. unfold size_e2 in S. rewrite <- S. reflexivity.
Qed.

Definition gbb_pc0 : Z := 0x37cf8.
Definition gbb_pc1 : Z := 0x37dc0.

Definition gbb_post (ra sp gp tp t0 t1 t2 s0 s1 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (SB blk : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (a2' a3' a4' a5' a6' a7' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 SB) (Z_to_bv 64 (SB + 2^37)) a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 blk) s3 (Z_to_bv 64 (2^37)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 gbb_pc1) fc None m (seg_rom bsegs).

Lemma gbb_frag_spec : forall ra sp gp tp t0 t1 t2 s0 a0 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (ACEIL SB c idx d mu : Z),
  (1 <= c <= 30)%Z -> (0 <= idx)%Z -> (0 <= d < ClassSize c)%Z -> ((idx + 1) * ClassSize c <= mu <= 0xE0000000)%Z ->
  rw_cells bsegs m i_spacebeg [C8 (Z_to_bv 64 SB); C8 (Z_to_bv 64 0xffffffff); C8 (Z_to_bv 64 (SB + 2^37))] ->
  rw_cells bsegs m (SB + 2^37 + 128 * c + 48) [C8 (Z_to_bv 64 mu)] ->
  SB_ok ACEIL SB ->
  mem_inv bsegs m ->
  let blk := (SB + c * 2^32 + idx * ClassSize c)%Z in
  evt bsegs (gbb_post ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (blk + d)) (Z_to_bv 64 INST) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc SB blk m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (blk + d)) a0 (Z_to_bv 64 (blk + d)) a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 INST) s4
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 gbb_pc0) fc None m (seg_rom bsegs)).
Proof.
intros ra sp gp tp t0 t1 t2 s0 a0 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ACEIL SB c idx d mu Hc Hidx Hd Hmu SBC MC SBO MI blk.
pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
unfold gbb_pc0. unfold i_spacebeg in SBC. unfold INST.
destruct SBO as (SB1 & SB2 & SB3 & SB4). unfold kHighShadowEnd in SB1.
assert (EB : bv_unsigned (Z_to_bv 64 (blk + d)%Z) = (blk + d)%Z) by (apply unsigned_lit; subst blk; nia).
assert (ES : bv_unsigned (Z_to_bv 64 SB) = SB) by (apply unsigned_lit; lia).
assert (Eblk : blk = (SB + c * 2^32 + idx * ClassSize c)%Z) by reflexivity.
assert (Esh : Z.shiftl c 7 = (128 * c)%Z) by (rewrite Z.shiftl_mul_pow2 by lia; lia). rewrite <- Esh in MC.
assert (P0 : (0 <= idx * ClassSize c)%Z) by nia.
assert (P1 : (idx * ClassSize c + ClassSize c <= mu)%Z) by nia.
assert (ES2 : bv_unsigned (Z_to_bv 64 (SB + 137438953472)%Z) = (SB + 137438953472)%Z) by (apply unsigned_lit; lia).
step.
assert (E1 : bv_unsigned (Z_to_bv 64 (blk + d - SB)%Z) = (c * 2^32 + (idx * ClassSize c + d))%Z).
{ rewrite unsigned_lit by (subst blk; nia). subst blk. lia. }
assert (SH : Z.shiftr (c * 2^32 + (idx * ClassSize c + d)) 32 = c) by (apply shr32_region; subst blk; nia).
assert (L31 : Z.land c 31 = c) by (apply land31_small; lia).
assert (E3 : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
repeat first [step | if_false | if_true | progress rewrite ?EB, ?ES, ?ES2, ?E1, ?SH, ?E3, ?L31 ].
assert (CSr : 32 <= ClassSize c <= 65536) by (pose proof (ClassSize_range c ltac:(lia)); lia).
assert (Esh32 : Z.shiftl c 32 = (c * 2^32)%Z) by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
assert (Eoff : (blk + d - SB)%Z = (c * 2^32 + (idx * ClassSize c + d))%Z) by (subst blk; lia).
assert (Eidx : idx < 2^27) by nia.
assert (RQ0 : v_divuw (Z_to_bv 64 (c * 2^32 + (idx * ClassSize c + d))%Z) (Z_to_bv 64 (ClassSize c)) = Z_to_bv 64 ((idx * ClassSize c + d) / ClassSize c)) by (apply v_divuw_region; lia).
assert (Ediv : ((idx * ClassSize c + d) / ClassSize c = idx)%Z) by (symmetry; apply Z.div_unique_pos with (r := d); nia).
rewrite Ediv in RQ0.
assert (RI : bv_unsigned (Z_to_bv 64 idx) = idx) by (apply unsigned_lit; lia).
assert (Eidx32 : Z.shiftl idx 32 = (idx * 2^32)%Z) by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
assert (Rb : bv_unsigned (Z_to_bv 64 (Z.shiftl idx 32)) = Z.shiftl idx 32) by (apply unsigned_lit; rewrite Eidx32; nia).
assert (Rc : Z.shiftr (Z.shiftl idx 32) 32 = idx) by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; apply Z.div_mul; lia).
assert (RY : bv_unsigned (Z_to_bv 64 (ClassSize c)) = ClassSize c) by (apply unsigned_lit; lia).
assert (RMu : bv_unsigned (Z_to_bv 64 mu) = mu) by (apply unsigned_lit; lia).
assert (REnd : bv_unsigned (Z_to_bv 64 (ClassSize c * idx + ClassSize c)%Z) = (ClassSize c * idx + ClassSize c)%Z) by (apply unsigned_lit; nia).
assert (Rlt : (mu <? ClassSize c * idx + ClassSize c)%Z = false) by (apply Z.ltb_ge; nia).
assert (Rb2 : Z.b2z false = 0%Z) by reflexivity.
assert (R0 : bv_unsigned (Z_to_bv 64 0) = 0%Z) by (apply unsigned_lit; lia).
assert (RM1 : bv_unsigned (Z_to_bv 64 (0 + -1)) = 18446744073709551615%Z) by (rewrite unsigned_lit_wrap; reflexivity).
assert (RX : bv_unsigned (Z_to_bv 64 (c * 2 ^ 32 + SB + ClassSize c * idx)%Z) = (c * 2 ^ 32 + SB + ClassSize c * idx)%Z) by (apply unsigned_lit; nia).
assert (RL : Z.land 18446744073709551615 (c * 2 ^ 32 + SB + ClassSize c * idx)%Z = (c * 2 ^ 32 + SB + ClassSize c * idx)%Z) by (rewrite Z.land_comm; change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; nia).
destruct (Z.lt_ge_cases c 17) as [Hlt|Hge].
1:{
assert (CS16 : ClassSize c = (32 * c)%Z) by (unfold ClassSize; replace (c =? 31) with false by (symmetry; apply Z.eqb_neq; lia); replace (c <=? 16) with true by (symmetry; apply Z.leb_le; lia); reflexivity).
assert (Esh5 : Z.shiftl c 5 = ClassSize c) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 228800) _ _ _ _) => fail | _ => idtac end; first [step | if_false | if_true | progress rewrite ?EB, ?ES, ?ES2, ?E1, ?SH, ?E3, ?L31, ?Esh5, ?Esh32, ?Eoff, ?RQ0, ?RI, ?Rb, ?Rc, ?RY, ?RMu, ?REnd, ?v_sltu_b2z, ?Rlt, ?Rb2, ?R0, ?RM1, ?RX, ?RL ]).
assert (Eb2 : (c * 2 ^ 32 + SB + ClassSize c * idx)%Z = blk) by (subst blk; lia).
destruct (Z.eq_dec d 0) as [Hd0|Hd0].
1:{ repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 228800) _ _ _ _) => fail | _ => idtac end; first [step | if_false | if_true | progress rewrite ?EB, ?ES, ?ES2, ?E1, ?SH, ?E3, ?L31, ?Esh5, ?Esh32, ?Eoff, ?RQ0, ?RI, ?Rb, ?Rc, ?RY, ?RMu, ?REnd, ?v_sltu_b2z, ?Rlt, ?Rb2, ?R0, ?RM1, ?RX, ?RL ]).
apply evt_done. unfold gbb_post, gbb_pc1. do 6 eexists. rewrite ?Eb2. reflexivity. }
{ repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 228800) _ _ _ _) => fail | _ => idtac end; first [step | if_false | if_true | progress rewrite ?EB, ?ES, ?ES2, ?E1, ?SH, ?E3, ?L31, ?Esh5, ?Esh32, ?Eoff, ?RQ0, ?RI, ?Rb, ?Rc, ?RY, ?RMu, ?REnd, ?v_sltu_b2z, ?Rlt, ?Rb2, ?R0, ?RM1, ?RX, ?RL ]).
apply evt_done. unfold gbb_post, gbb_pc1. do 6 eexists. rewrite ?Eb2. reflexivity. }
 }
{ assert (SZ : (Z.land (bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl c 63))) 63))) (bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl 512 (bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (c + -16))) 1)) mod 64))) ) 1))) + Z.shiftl 512 (bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (c + -16))) 1)) mod 64))%Z = ClassSize c) by (apply sz_expr; lia).
assert (Eb2 : (c * 2 ^ 32 + SB + ClassSize c * idx)%Z = blk) by (subst blk; lia).
repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 228800) _ _ _ _) => fail | _ => idtac end; first [step | if_false | if_true | progress rewrite ?EB, ?ES, ?ES2, ?E1, ?SH, ?E3, ?L31, ?Esh5, ?Esh32, ?Eoff, ?RQ0, ?RI, ?Rb, ?Rc, ?RY, ?RMu, ?REnd, ?v_sltu_b2z, ?Rlt, ?Rb2, ?R0, ?RM1, ?RX, ?RL, ?SZ ]).
apply evt_done. unfold gbb_post, gbb_pc1. do 6 eexists. rewrite ?Eb2. reflexivity. }
Qed.

Definition rtail_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (cache c p lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 cache) (Z_to_bv 64 INST) (Z_to_bv 64 c) (Z_to_bv 64 p)
                  a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 0x380d0) fc None m' (seg_rom bsegs)
    /\ munch [] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp).

Lemma rtail_frag_spec : forall ra0 sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (cb : word) (s0o s1o s2o s3o s4o rao : word) (ACEIL SB cache c off lo : Z),
  (1 <= c <= 31)%Z -> (0 <= off < 2^32)%Z -> (0 <= cache < 2^64)%Z ->
  rw_cells bsegs m i_spacebeg [C8 (Z_to_bv 64 SB)] ->
  rw_cells bsegs m (bv_unsigned cb) [C8 (Z_to_bv 64 cache)] ->
  SB_ok ACEIL SB ->
  rw_cells bsegs m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  stk bsegs m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z -> (bv_unsigned sp <= 2^47)%Z ->
  mem_inv bsegs m ->
  evt bsegs (rtail_post rao sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc cache c (SB + c * 2^32 + off) lo m)
    (MS (mkR ra0 (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 cb s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (SB + c * 2^32 + off)) (Z_to_bv 64 INST) (Z_to_bv 64 (2^37)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x37e68) fc None m (seg_rom bsegs)).
Proof.
intros ra0 sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m cb s0o s1o s2o s3o s4o rao ACEIL SB cache c off lo Hc Hoff Hcache SBC CBC SBO SPC STK Hlo Hsp MI.
pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
unfold i_spacebeg in SBC. unfold INST.
destruct SBO as (SB1 & SB2 & SB3 & SB4). unfold kHighShadowEnd in SB1.
assert (EB : bv_unsigned (Z_to_bv 64 (SB + c * 2^32 + off)%Z) = (SB + c * 2^32 + off)%Z) by (apply unsigned_lit; lia).
assert (ES : bv_unsigned (Z_to_bv 64 SB) = SB) by (apply unsigned_lit; lia).
assert (ES2 : bv_unsigned (Z_to_bv 64 (SB + 137438953472)%Z) = (SB + 137438953472)%Z) by (apply unsigned_lit; lia).
assert (E1 : bv_unsigned (Z_to_bv 64 (SB + c * 2^32 + off - SB)%Z) = (c * 2^32 + off)%Z) by (rewrite unsigned_lit by lia; lia).
assert (SH : Z.shiftr (c * 2^32 + off) 32 = c) by (apply shr32_region; lia).
assert (L31 : Z.land c 31 = c) by (apply land31_small; lia).
assert (E3 : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
assert (ES3 : bv_unsigned (Z_to_bv 64 (SB + 2^37)%Z) = (SB + 2^37)%Z) by (apply unsigned_lit; lia).
repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 229584) _ _ _ _) => fail | _ => idtac end; first [step | if_false | if_true | progress rewrite ?EB, ?ES, ?ES2, ?E1, ?SH, ?E3, ?L31 ]).
assert (CLS : Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl (c * 2^32 + off) 27))) 59) = Z_to_bv 64 c) by (rewrite unsigned_lit_wrap; f_equal; exact (class_of_addr_shift c off ltac:(lia) ltac:(lia))).
assert (Esp : Z_to_bv 64 (bv_unsigned sp - 48 + 48)%Z = sp) by (replace (bv_unsigned sp - 48 + 48)%Z with (bv_unsigned sp) by lia; apply Z_to_bv_bv_unsigned).
release_frame SPC STK (bv_unsigned sp).
apply evt_done. unfold rtail_post. do 11 eexists. exists m. refine (conj _ (conj MU (conj WM (conj MI _)))); [ | exact STK ]. rewrite ?EB, ?ES, ?E1, ?CLS, ?Esp. reflexivity.
Qed.

Definition drdealloc_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (cache c b : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    ms' = MS (mkR (Z_to_bv 64 0x37c90) sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 cache) (Z_to_bv 64 INST) (Z_to_bv 64 c) (Z_to_bv 64 b)
                  a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 0x380d0) fc None m (seg_rom bsegs).

Lemma drdealloc_frag_spec : forall ra sp gp tp t0 t1 t2 s0 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (ACEIL SB cache c off : Z),
  (1 <= c <= 31)%Z -> (0 <= off < 2^32)%Z -> (0 <= cache < 2^64)%Z ->
  rw_cells bsegs m i_spacebeg [C8 (Z_to_bv 64 SB)] ->
  rw_cells bsegs m (bv_unsigned sp + 8) [C8 (Z_to_bv 64 cache)] ->
  SB_ok ACEIL SB -> (bv_unsigned sp + 16 <= 2^47)%Z ->
  mem_inv bsegs m ->
  evt bsegs (drdealloc_post ra sp gp tp s0 (Z_to_bv 64 INST) s2 s3 (Z_to_bv 64 (SB + c * 2^32 + off)) (Z_to_bv 64 (2^37))
               s6 s7 s8 s9 s10 s11 F fc cache c (SB + c * 2^32 + off) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 INST) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (SB + c * 2^32 + off))
             (Z_to_bv 64 (2^37)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x37c64) fc None m (seg_rom bsegs)).
Proof.
intros ra sp gp tp t0 t1 t2 s0 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ACEIL SB cache c off Hc Hoff Hcache SBC CBC SBO Hsp MI.
pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
unfold i_spacebeg in SBC. unfold INST.
destruct SBO as (SB1 & SB2 & SB3 & SB4). unfold kHighShadowEnd in SB1.
assert (EB : bv_unsigned (Z_to_bv 64 (SB + c * 2^32 + off)%Z) = (SB + c * 2^32 + off)%Z) by (apply unsigned_lit; lia).
assert (ES : bv_unsigned (Z_to_bv 64 SB) = SB) by (apply unsigned_lit; lia).
assert (ES2 : bv_unsigned (Z_to_bv 64 (SB + 137438953472)%Z) = (SB + 137438953472)%Z) by (apply unsigned_lit; lia).
assert (ES3 : bv_unsigned (Z_to_bv 64 (SB + 2^37)%Z) = (SB + 2^37)%Z) by (apply unsigned_lit; lia).
assert (E1 : bv_unsigned (Z_to_bv 64 (SB + c * 2^32 + off - SB)%Z) = (c * 2^32 + off)%Z) by (rewrite unsigned_lit by lia; lia).
assert (SH : Z.shiftr (c * 2^32 + off) 32 = c) by (apply shr32_region; lia).
assert (L31 : Z.land c 31 = c) by (apply land31_small; lia).
assert (E3 : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 229584) _ _ _ _) => fail | _ => idtac end; first [step | if_false | if_true | progress rewrite ?EB, ?ES, ?ES2, ?E1, ?SH, ?E3, ?L31 ]).
assert (CLS : Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl (c * 2^32 + off) 27))) 59) = Z_to_bv 64 c) by (rewrite unsigned_lit_wrap; f_equal; exact (class_of_addr_shift c off ltac:(lia) ltac:(lia))).
apply evt_done. unfold drdealloc_post. do 11 eexists. rewrite ?EB, ?ES, ?E1, ?CLS. reflexivity.
Qed.
