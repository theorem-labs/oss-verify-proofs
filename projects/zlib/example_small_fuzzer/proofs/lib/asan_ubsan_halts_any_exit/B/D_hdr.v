                                                  


(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_D_hdr () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs<stderr_cellsC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC45stdpp9bitvector;definitions;bv_unsignedI47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC47Corelib4Init9Datatypes4negbC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3ltbC46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z6ltb_geK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula03C47Corelib4Init5Logic5proj2C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@ro_cells_read_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K47Corelib4Init9Datatypes4prod01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC4ELinuxProcessSemantics5Riscv3Sem5alu64C47Corelib4Init5Logic8eq_transK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8entry_stK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8e_fwriteI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv3Sem2w0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:GOT_STDERRI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:STDERR_VARC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;STDERR_FILEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs4TP_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs7S_SHORTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlI47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K47Corelib7Numbers7BinNums1N01I47Corelib4Init9Datatypes3nat00K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState=Z_to_bv_plus0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6e_freeC56Stdlib6ZArith6BinInt1Z6moduloK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdI47Corelib4Init5Logic2ex00C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04C45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_iface6e_exitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs7MAIN_RAC4ELinuxProcessSemantics5Riscv3Sem2w1C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01I47Corelib4Init5Logic5False00C45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr;byte_range'C56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z9mod_smallC46Stdlib6ZArith4Zdiv?Z_mod_plus_fullC56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitions8bv_swrapc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr3sx8C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z8land_0_lC46Stdlib6ZArith4Zdiv:Z_mod_multC56Stdlib6ZArith6BinInt1Z:land_assocC56Stdlib6ZArith6BinInt1Z9land_commC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith6BinInt1Z4lxorc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdrBland_shiftl_small'C56Stdlib6ZArith6BinInt1Z@add_nocarry_lxorC56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z8lxor_lorc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr?lor_shiftl_add'c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr;signed_byteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateAunsigned_lit_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3sxbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3zxbC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z7div_mulC56Stdlib6ZArith6BinInt1Z8mul_commC56Stdlib6ZArith6BinInt1Z9mul_assocC56Stdlib6ZArith6BinInt1ZAmul_lt_mono_pos_rC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega=RingMicromega5Psatz07C56Stdlib6ZArith6BinInt1Z7mod_addc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr;land15_mod'C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr<lor_mul_add'C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr9u8ro_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAsext_extract_byteC4ELinuxProcessSemantics5Riscv7Prelude4zextC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAzext_extract_byteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_slliC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec4v_orC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6alu_orK4ELinuxProcessSemantics5Riscv5Instr5instr0:K47Corelib4Init5Logic2ex01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr9cfg_innerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs6S_OVERK4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr5aluop09K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C47Corelib4Init3Nat3addC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Peano2le00C46Stdlib5Lists4List<length_skipnC47Corelib5Lists7ListDef5skipnC47Corelib4Init3Nat3subC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z3maxK46Stdlib9micromega5Tauto8GFormula06C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr7skipn4'C47Corelib5Lists7ListDef6firstnC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List<firstn_skipnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem<bytes_at_appC47Corelib4Init3Nat3minC46Stdlib5Lists4List=length_firstnC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_subC56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_slliwC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_slliwK4ELinuxProcessSemantics5Riscv5Instr5instr0<C45stdpp9bitvector;definitions5bv_eqC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic7f_equalK46Stdlib9micromega7EnvRing5PExpr06C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z7inj_minI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00K4ELinuxProcessSemantics5Riscv5Instr5aluop02I47Corelib7Numbers7BinNums1N00C56Stdlib6ZArith4Znat3N2Z7inj_iffC46Stdlib9micromega;ZifyClasses9not_morphC45stdpp9bitvector;definitionsBbv_signed_in_rangeC45stdpp9bitvector;definitions?bv_half_modulusC45stdpp9bitvector;definitions>bv_swrap_smallC45stdpp9bitvector;definitions>Z_to_bv_signedc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_hdr:sxb_signedC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsK4ELinuxProcessSemantics5Riscv5Instr;branch_cond03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Lemma hdr_short_walk : forall (usp len : Z) (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 s1 p1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  0 <= len <= 5 -> stderr_cells m -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a38) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
                          (Z_to_bv 64 S_SHORT) (Z_to_bv 64 31) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE) a4 a5 a6 a7 p1 (Z_to_bv 64 len)
                          s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m))
    (MS (mkR (Z_to_bv 64 0x84940) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1 v
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x84940) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hl [SC1 SC2] MI. unfold GOT_STDERR, STDERR_VAR in SC1, SC2.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EL : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  step. step. if_true.
  do 9 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma diag_free_walk : forall (usp : Z) (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 s0 s1 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a40) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1
                          s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m))
    (MS (mkR (Z_to_bv 64 0x84a38) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x84a38) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 2 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma main_ret_walk : forall (usp : Z) (gp s0 s1 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : word -> option byte) (lo : Z)
    (c0 c1 c2 c3 c4 c5 c6 c7 : word) junk,
  stk bsegs m lo (usp - 80) -> SEGTOP_A <= lo -> lo + 0x100000 <= usp -> usp mod 16 = 0 -> usp <= 2^47 ->
  rw_cells bsegs m (usp - 80) [CB 8 junk; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1; C8 c0; C8 (Z_to_bv 64 MAIN_RA)] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = entry_st (Z_to_bv 64 0xacf0c) (Z_to_bv 64 usp) gp (Z_to_bv 64 TP_A) t0 t1 t2
                                    c0 c1 s0 a1 a2 a3 a4 a5 a6 a7
                                    c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_exit m
       /\ stk bsegs m lo usp)
    (MS (mkR (Z_to_bv 64 0x84a40) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7
             p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x84a40) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST SL LO U16 UT FR MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; lia).
  do 12 step.
  rewrite (ret_pc_even MAIN_RA) by (unfold MAIN_RA; lia).
  unfold MAIN_RA. step.
  release_frame FR ST usp.
  apply evt_done. split; [| exact ST].
  unfold entry_st. replace (usp - 80 + 80) with usp by lia. reflexivity.
Qed.

Lemma byte_range' : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. Qed.

Definition sx8 (c : Z) : Z := if c <? 128 then c else c - 256.
Lemma signed_byte : forall b : byte, bv_signed b = sx8 (bv_unsigned b).
Proof.
  intros b. pose proof (byte_range' b) as R. unfold bv_signed, sx8. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn -[bv_unsigned Z.modulo Z.add Z.sub Z.ltb Z.mul]. change (2 ^ 8 / 2) with 128. change (2 ^ 8) with 256.
  destruct (Z.ltb_spec (bv_unsigned b) 128).
  - rewrite Z.mod_small; lia.
  - replace (bv_unsigned b + 128) with ((bv_unsigned b - 128) + 1 * 256) by lia. rewrite Z_mod_plus_full. rewrite Z.mod_small; lia.
Qed.

Lemma land15_mod' : forall x, Z.land x 32767 = x mod 32768.
Proof. intros. change 32767 with (Z.ones 15). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_shiftl_small' : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.land (Z.shiftl b k) a = 0.
Proof.
  intros a b k Hk Ha. rewrite Z.shiftl_mul_pow2 by lia.
  replace a with (Z.land a (Z.ones k)) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite (Z.land_comm a), Z.land_assoc, Z.land_ones by lia. rewrite Z_mod_mult. apply Z.land_0_l.
Qed.
Lemma lor_shiftl_add' : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (Z.shiftl b k) a = a + b * 2^k.
Proof.
  intros a b k Hk Ha. rewrite <- Z.lxor_lor by (apply land_shiftl_small'; lia).
  rewrite <- Z.add_nocarry_lxor by (apply land_shiftl_small'; lia). rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.
Lemma lor_mul_add' : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (b * 2^k) a = a + b * 2^k.
Proof. intros a b k Hk Ha. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite lor_shiftl_add' by lia. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

Lemma cfg_inner : forall d0 d1 : byte,
  Z.lor (bv_unsigned (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned (sxb d1) ≪ 57)) ≫ 49))) (bv_unsigned (zxb d0))
  = Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767.
Proof.
  intros d0 d1. pose proof (byte_range' d0) as R0. pose proof (byte_range' d1) as R1.
  set (u0 := bv_unsigned d0) in *. set (u1 := bv_unsigned d1) in *.
  assert (E1 : bv_unsigned (sxb d1) = sx8 u1 mod 2^64) by (unfold sxb; rewrite unsigned_lit_wrap, signed_byte; reflexivity).
  assert (E0 : bv_unsigned (zxb d0) = u0) by (unfold zxb; rewrite unsigned_lit by lia; reflexivity).
  rewrite E0, E1. rewrite !unsigned_lit_wrap. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  assert (E : (sx8 u1 mod 2 ^ 64 * 2 ^ 57) mod 2 ^ 64 / 2 ^ 49 = (u1 mod 128) * 2^8).
  { unfold sx8. destruct (Z.ltb_spec u1 128).
    - rewrite (Z.mod_small u1 (2^64)) by lia. rewrite (Z.mod_small u1 128) by lia.
      rewrite Z.mod_small by (split; [lia|]; change (2^64) with (2^7 * 2^57); apply Z.mul_lt_mono_pos_r; lia).
      change (2^57) with (2^49 * 2^8). rewrite Z.mul_assoc, (Z.mul_comm u1), <- Z.mul_assoc. rewrite Z.mul_comm.
      rewrite Z.div_mul by lia. lia.
    - replace ((u1 - 256) mod 2^64) with (2^64 - 256 + u1) by (Z.div_mod_to_equations; nia).
      replace ((2 ^ 64 - 256 + u1) * 2 ^ 57) with ((u1 - 128) * 2^57 + (2^57 - 1) * 2^64) by lia.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
      replace (u1 mod 128) with (u1 - 128) by (Z.div_mod_to_equations; lia).
      change (2^57) with (2^8 * 2^49). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. reflexivity. }
  rewrite E. rewrite (Z.mod_small (u1 mod 128 * 2^8)) by (pose proof (Z.mod_pos_bound u1 128); nia).
  rewrite lor_mul_add' by lia. rewrite land15_mod'. Z.div_mod_to_equations. lia.
Qed.

Lemma hdr_over_walk : forall (usp buf len : Z) (d0 d1 : byte) (rest : list byte)
    (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 p1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  6 <= len < 2^40 -> 0 < buf -> buf + len < 2^64 -> bytes_at bsegs m buf (d0 :: d1 :: rest) ->
  len < 6 + Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767 ->
  stderr_cells m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (b0 b1 : word),
                 ms = entry_st (Z_to_bv 64 0x84a38) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                          (Z_to_bv 64 S_OVER) (Z_to_bv 64 31) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE) a4 a5 a6 a7 b0 (Z_to_bv 64 len)
                          s4 b1 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m)
    (MS (mkR (Z_to_bv 64 0x84940) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf) v
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x84940) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hl Hb Hbl BD Hover [SC1 SC2] MI. unfold GOT_STDERR, STDERR_VAR in SC1, SC2.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EL : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  assert (EB : bv_unsigned (Z_to_bv 64 buf) = buf) by (apply unsigned_lit; lia).
  step. step. if_false.
  pose proof (u8ro_read bsegs m _ _ 1 d1 (wa (buf + 1)) BD eq_refl ltac:(lia) eq_refl) as R1.
  step. clear R1.
  pose proof (u8ro_read bsegs m _ _ 0 d0 (wa (buf + 0)) BD eq_refl ltac:(lia) eq_refl) as R0.
  step. clear R0.
  step. step. step.
  rewrite cfg_inner.
  assert (LR : 0 <= Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767 < 32768).
  { pose proof (byte_range' d0). pose proof (byte_range' d1). rewrite land15_mod'. apply Z.mod_pos_bound. lia. }
  set (L := Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767) in *.
  step.
  assert (E6 : bv_unsigned (Z_to_bv 64 (L + 6)) = L + 6) by (apply unsigned_lit; lia).
  step. if_true.
  do 8 step.
  apply evt_done. do 2 eexists. unfold entry_st. reflexivity.
Qed.

Lemma skipn4' : forall (l : list byte) n, (n + 4 <= length l)%nat -> exists q0 q1 q2 q3 r, skipn n l = q0 :: q1 :: q2 :: q3 :: r.
Proof.
  intros l n H. pose proof (length_skipn n l) as L.
  destruct (skipn n l) as [|q0 [|q1 [|q2 [|q3 r]]]]; cbn in L; try lia. do 5 eexists. reflexivity.
Qed.

Lemma hdr_good_walk : forall (usp buf len : Z) (d0 d1 : byte) (rest : list byte)
    (gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 p1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  6 <= len < 2^40 -> 0 < buf -> buf + len < 2^64 -> bytes_at bsegs m buf (d0 :: d1 :: rest) ->
  Z.of_nat (length (d0 :: d1 :: rest)) = len ->
  6 + Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767 <= len ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (b0 : word),
                 ms = entry_st (Z_to_bv 64 0x849b8) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 (buf + 2))
                          (Z_to_bv 64 buf) (Z_to_bv 64 (buf + 2)) (Z_to_bv 64 (Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767))
                          (Z_to_bv 64 (buf + 6 + Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767))
                          (Z_to_bv 64 (len - 6 - Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767)) b0 a5 a6 a7
                          (Z_to_bv 64 (Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767))
                          (Z_to_bv 64 (buf + 6 + Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767))
                          (Z_to_bv 64 (len - 6 - Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767)) (sxb d1) s6 s7
                          s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x84b14 m)
    (MS (mkR (Z_to_bv 64 0x84940) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf) v
             a1 a2 a3 a4 a5 a6 a7 p1 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x84940) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hl Hb Hbl BD HLEN Hgood MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EL : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  assert (EB : bv_unsigned (Z_to_bv 64 buf) = buf) by (apply unsigned_lit; lia).
  step. step. if_false.
  pose proof (u8ro_read bsegs m _ _ 1 d1 (wa (buf + 1)) BD eq_refl ltac:(lia) eq_refl) as R1.
  step. clear R1.
  pose proof (u8ro_read bsegs m _ _ 0 d0 (wa (buf + 0)) BD eq_refl ltac:(lia) eq_refl) as R0.
  step. clear R0.
  step. step. step.
  rewrite cfg_inner.
  assert (LR : 0 <= Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767 < 32768).
  { pose proof (byte_range' d0). pose proof (byte_range' d1). rewrite land15_mod'. apply Z.mod_pos_bound. lia. }
  set (L := Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767) in *.
  step.
  assert (E6 : bv_unsigned (Z_to_bv 64 (L + 6)) = L + 6) by (apply unsigned_lit; lia).
  step. if_false.
  step. step.

  destruct (skipn4' (d0 :: d1 :: rest) (Z.to_nat (2 + L)) ltac:(lia)) as (q0 & q1 & q2 & q3 & rest' & EQ4).
  assert (QB : bytes_at bsegs m (buf + 2 + L) (q0 :: q1 :: q2 :: q3 :: rest')).
  { rewrite <- EQ4. pose proof BD as BD'. rewrite <- (firstn_skipn (Z.to_nat (2 + L)) (d0 :: d1 :: rest)) in BD'.
    apply bytes_at_app in BD'. destruct BD' as [_ X]. rewrite length_firstn in X.
    replace (buf + Z.of_nat (Nat.min (Z.to_nat (2 + L)) (length (d0 :: d1 :: rest)))) with (buf + 2 + L) in X by lia. exact X. }
  pose proof (u8ro_read bsegs m _ _ 1 q1 (wa (buf + 2 + L + 1)) QB eq_refl ltac:(lia) eq_refl) as R1.
  step. clear R1.
  pose proof (u8ro_read bsegs m _ _ 0 q0 (wa (buf + 2 + L)) QB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as R0.
  step. clear R0.
  pose proof (u8ro_read bsegs m _ _ 2 q2 (wa (buf + 2 + L + 2)) QB eq_refl ltac:(lia) eq_refl) as R2.
  step. clear R2.
  pose proof (u8ro_read bsegs m _ _ 3 q3 (wa (buf + 2 + L + 3)) QB eq_refl ltac:(lia) eq_refl) as R3.
  step. clear R3.
  do 9 step.
  step. step.
  do 5 step.
  apply evt_done. eexists. unfold entry_st.
  replace (buf + 2 + L + 4) with (buf + 6 + L) by lia.
  rewrite (unsigned_lit L) by lia. replace (len + - L + -6) with (len - 6 - L) by lia.
  reflexivity.
Qed.

Lemma sxb_signed : forall b : byte, bv_signed (sxb b) = bv_signed b.
Proof.
  intros b. unfold sxb. rewrite Z_to_bv_signed. apply bv_swrap_small.
  pose proof (bv_signed_in_range 8 b ltac:(lia)) as R. change (bv_half_modulus 8) with 128 in R.
  change (bv_half_modulus 64) with (2^63). lia.
Qed.

Lemma tr_ret_walk : forall (usp : Z) (d1 : byte) (gp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  bv_unsigned d1 < 128 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a40) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 v s1
                          s1 a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 (sxb d1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m))
    (MS (mkR (Z_to_bv 64 0x849b8) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 (sxb d1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x849b8) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hd MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (ES : bv_signed (sxb d1) = bv_unsigned d1) by (rewrite sxb_signed, signed_byte; unfold sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia).
  pose proof (byte_range' d1) as R1.
  step. if_false.
  do 4 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma tr_ret_walk_count : forall (usp : Z) (d1 : byte) (gp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  128 <= bv_unsigned d1 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 0x84a40) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 0) s1
                          s1 (Z_to_bv 64 251) a2 a3 a4 a5 a6 a7 p1 s3 s4 (sxb d1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m))
    (MS (mkR (Z_to_bv 64 0x849b8) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 p1 s3 s4 (sxb d1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x849b8) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hd MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (byte_range' d1) as R1.
  assert (ES : bv_signed (sxb d1) = bv_unsigned d1 - 256) by (rewrite sxb_signed, signed_byte; unfold sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia).
  step. if_true.
  do 6 step. if_true.
  do 2 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.
