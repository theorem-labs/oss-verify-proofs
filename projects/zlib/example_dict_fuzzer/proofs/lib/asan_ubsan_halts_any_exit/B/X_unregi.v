(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_small F_memset X_atexit X_xdefs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_X_unregi () := "C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z9land_onesC47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells?skipn_app_exactC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waK47Corelib4Init9Datatypes3nat02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells<cells_wf_appC47Corelib4Init9Datatypes6lengthC47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells?cells_bytes_appC47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le8C46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@bytes_at_ov_readC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5CellsBcells_bytes_lengthC47Corelib4Init5Logic6eq_indK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00I47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK47Corelib4Init9Datatypes3nat01C45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z7compareK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8X_unregi6land_7C45stdpp9bitvector;definitions@Z_to_bv_unsignedK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_splitC56Stdlib6ZArith6BinInt1Z6to_natI47Corelib4Init5Logic2ex00C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3maxC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_carveK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame?stk_of_rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_mergeK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC45stdpp9bitvector;definitions9bv_signedC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7R_small9leaf_postC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romK4ELinuxProcessSemantics5Riscv5Instr5instr02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3sxbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAsext_extract_byteC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@ro_cells_read_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K47Corelib4Init9Datatypes4prod01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr0>C4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState:interp_effC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;lift_resultC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState8step_genC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_sltuC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3b2zC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:v_sltu_b2zC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_sltuK4ELinuxProcessSemantics5Riscv5Instr5instr0:C45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfC56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoK45stdpp9bitvector;definitions2bv01K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlK47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize01I4ELinuxProcessSemantics5Riscv3Sem4core00C4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init5Logic4True00K4ELinuxProcessSemantics5Riscv5Instr5aluop05C4ELinuxProcessSemantics5Riscv3Sem2w1K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7R_small@asan_inited_specC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac6ibs_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>call_ctx_introC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac8call_ctxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zdisC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacDrw_cells_transport_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_transC45stdpp9bitvector;definitions5bv_eqK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4sx32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@sext_extract_le4C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8load_u64C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateAunsigned_lit_wrapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_andC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z6ltb_geC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiC46Stdlib4Bool4Bool>negb_false_iffc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8X_unregi=C8_first_byteC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3zxbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAzext_extract_byteC47Corelib4Init5Logic9False_indC56Stdlib6NArith6BinNat1N2leC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge5zr_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8X_unregi?can_poison_specC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_subC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8X_unregi:stk_windowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8F_memset<memset_postZC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8F_memset<memset_callZC47Corelib5Lists7ListDef6repeatC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd01K46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneC56Stdlib6ZArith4Znat5Z2Nat2idC56Stdlib5Arith8PeanoNat3Nat7add_0_rc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8X_unregi<stk_unwindowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec7evt_cutC56Stdlib6ZArith6BinInt1Z9mod_smallc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8X_unregi:byte_land7C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacDro_cells_transport_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameFstk_transport_disjointK4ELinuxProcessSemantics5Riscv5Instr5msize04K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd00I47Corelib7Numbers7BinNums1N00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond03K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03K4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr5aluop02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z7eqb_neqC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_1'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4ztgtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_ub_of_boundC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@ro_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast=munch_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_evt_memC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zsep_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7X_xdefs8ODR_NONE".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Ltac fold_closed_regs :=
  repeat match goal with
  | |- context [Z_to_bv 64 ?z] => lazymatch z with Z0 => fail | Zpos _ => fail | Zneg _ => fail | _ => idtac end;
       let v := eval vm_compute in z in is_Zlit v; change (Z_to_bv 64 z) with (Z_to_bv 64 v)
  end.
Lemma land_7 : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof.
ltac2:(KReplay.run1 (kr_t_X_unregi ()) [] "h02Hxh17__arithh24__ffh38__varmaph45__with51xh61zp;2p;1p;3p;4p;7p;6g0000j26Tg000Lj12Tg0011j11Tg001Oj17Tg0024j2GTg002Qj20Tg0031j33Tg003Kj24Tg003ej1<Tg004Cj2;Tg004aj18Tg005Aj19Tg005aj1:Tg006?j1FTg006]j1ETg007Hj25Tg007kj4DTg008Vj7CTg009:j2BTg009\j2?Tg00:Hj3@Tg00:gj4ATg00;Yj3>Tg00<<j6=Tg00<ZR0g00=8R1f0R2'6P0f1R3g00=VR4#2R5#1%74#1R4'G'0f2R6%25#2#1R5'09302X601035,40%<4,;3g00>;R5#8%95%:0%F0%E0R5g00>gg00?FR7P7g00?fR7P01501g00@F1504CDg00@mFC1B57P2P6g00AMR7g00AmR5'41?26=375dA@013CAb2b3b41614P2b19>34E=W0W5o"). Qed.

Lemma C8_first_byte : forall (m : mem) A v pre post, ro_cells bsegs m A (pre ++ C8 v :: post) ->
  ov_read_bytes bsegs m (wa (A + Z.of_nat (cells_size pre))) 1 = Some [Z_to_bv 8 (bv_unsigned v)].
Proof.
ltac2:(KReplay.run1 (kr_t_X_unregi ()) [] "h01nh11lh21Hh33Hwfh44__x1h54__x2h61ah71bh81Ah92Hbh:3Hw1h;2_Hh<7__arithh=4__ffh>8__varmaph?5__with@4cstrhA5cstr0hB1mhC1ohD4posthE3prehF1vp;1p;4p;2p;3p;6p;8p;Bp;<p;7g00BMR0p4p710g00<<R1p4p710R2p8p100D1p4p7210P2p8g000Lj1=Tg00D]j1XTg00E;j1QTg00E^j1PTg005Aj1GTg00F@j4^Tg00G\j10Tg00I9j13Tg00JYj4OTg00L4j1LTg00MSR2j17Tg00N3R3j21Tg00NPj1ETg00Oej16Tg00PDj4BTg00QIj2DTg00R3j2CTg004aj1RTg00RYj3@Tg00S9j28Tg0031j3:Tg00S[R4j2ATg00T6j2]Tg00UWj22Tg00V7j3KTg00VUj3JTg00W4j3HTg003Kj2>TP0j3\TP1j69Tg00WQj2[Tg00Y5j24Tg00YLR1j2<Tg00Yfj1ZTg0011j1NTg0000R0j2?Tg00[<j1WTg00[aj2rTg005aj1qTg00\?j4pTg006?j1oTg006]j1nTg007Hj2ITg00\]j2UTg007kj4VTg00]@j1iTg00]bj3MTg00^Ej8hTg009:j2gTg009\j2fTg00:Hj3cTg00:gj4dTg00^ij4eTg00_Tj1bTg00a1j3STg00aPj8aTg00c3j2`Tg00dZj6jTg00e6j1kTg00fQlB_Tg00g7l<lTg008Vj7mTg00g\R5f1R6#kf0R73@p=5AH567p=;g00i7R8P8P8g00<ZR9P9P9g00iVP2P2P2P3g00j6f5R3f4R:f3R;f2R<P6P7MB_p=FP8P9P1P2P0g00jYP3P:P;P<P6P7M<lp=YP6g00>gR0g00?FR2P2g00?fR1P7g00@mFmp=Tg00=VR=#=R>#=#=R?#=#=#=#XR@#QRA%X?RB#QRC#P[%G5R5g00k;RDP:P;15<7,;6C^P415;6,;<RE#0PDP3P:%3ECO%GCRE#PRFPDf6RG%L;#7,13#Eg00lV#6RHCB1D@:,CB%RCRI5@C,8E3:P7153;,;:#0PDf8RJf7RK15G:,;3#3COP41;67#0%0<R3%06R:'A[RL%07,A:1;<6#0R:[%0;/A3\:1]67P6n2001000000120000000X75X65PL^75^65P7PK15JGRLP<O3%0K%0L'AP4%0Jf9RJ/5K#0PDf<RKf;R4%LJ#7'1#EPHCBf:RJ,D@,CB=@CI,8E5:FP7%0J15KJ#0P8%3KRJ,2CRLPDf@f?R:%77'1#EPHCBf>R3,D@,CB=@CI,8ER;5:FX08PFf=RM/54RN,;K#3RO9KCL9JCH,8EA:F7;XCFPE%3NRP9HCJRQ%3M,2CRR=KC79JCH,8E=:F;X1EPEPPAJCH7,8E=:F;X1E1D@M,CB=@CI,8E,>FAKCLQA\CJPE9PO1[KNRNE9PDP:%7LRF,13#EPHCBPDP:P3POPLPHPGPEPQ14RHRG12C7'<X1EP812CP,4LRE1<G7X08P8%ZMRD,2CRI%34R4,2CRB'414R7,<GX08P8%6H#6#6#6#6#6#6R@147L,4R,<GX0814LHR814@BRG,4LR;'<%N=RS,1FRT%N?R?%7BRU'1RV,1FRW'?P8PTPLPF1>9FRTPHPS1>9SEFP;PWPLPFPTPGPVP@P?1>9?PBPU1>9UEFEFEY%WBg00=8RB/?U%WR%7R,?Bg00>;RR#R%GRP91r9<P6%q9Cp%o9%n9RRP0P2P2P1P91I9Bg00@FR01U9>R>CV,TR%i2P91U9=R=1I9S5M9P01I9?=M9>9M9=CV,TRGh1gR1P7P<g00AMRRg00AmR1'>1f7<=:R1dAc9B6Cdb=b>b?X49X591?B6116S11?<,16'?[^49^59P7%33,2C#7%3:,2C#7P<O3b<bAb@CePI%bME9AHCD4,2CASCD4E91<8Ee12CQASCJPE9POPNE9GaE9%LK1`K6EjW;W:P6P7O2n2001000000121000000b3b2W9W3P6P7O2n2001000000121000000W2XD5WEXFAX89WBo"). Qed.

Lemma byte_land7 : forall z, z mod 8 = 0 -> Z.land (bv_unsigned (Z_to_bv 8 z)) 7 = 0.
Proof.
ltac2:(KReplay.run1 (kr_t_X_unregi ()) [] "h01zh11Hh22H0h33H10h42H5h57__arithh64__ffh78__varmaph85__with94__x1h:4__x2h;4__x3h<4__x4h=4__x5h>4__x6h?4__x7h@1ahA1bhB2H1hC3H11hD3H12hE3H13hF2H2hG2H3hH2H4hI2H6hJ2H7hK2H8hL2H9hM2HzhN6__sat0hO1qhP2q0hQ2q1hR1rhS2r0hT2r1p;1p;2p;3p;4p;7p;6p;8g000Lj18Tg0011j1QTg002Qj20Tg00D]j1tTg00m5j2rTg001Oj1MTg004Cj2OTg00m[j2GTg00n<j1UTg00nUj27Tg00o2j2@Tg00N3j2=Tg00oOj2Hj3iTg0106j21Tg00S[R0j24Tg010Rj2JTg0000j2CTg0119j2KTg011_j2LTg012Ej2VTg003Kj2ITg012fj1aTg013Dj2`Tg00Oej1;Tg013ej3FTg014Nj2TTg0157j2_Tg015cj2STg004aj1^Tg00RYj3]Tg005Aj1\Tg00[aj2ATg00\?j4DTg006?j1[Tg006]j1ZTg007Hj2RTg00]@j1sTg016Oj3PTg00]bj3ETg00\]j2XTg007kj4BTg0172j7qTg009:j2pTg009\j2oTg0031j3NTg00:Hj3lTg00:gj4kTg017Vj2gTg005aj1fTg018Gj2hTg00<<j6WTg00R3j2eTg00QIj2jTg019cj2dTg01:Rj3mTg008Vj7nTg01;;j6cTg00^Ej8bTg00<ZR1f0R2g00=8R33Np=5f1R4=N12p=91C32p=21T12p=?Am142p=6P1P4g01;_P2CBp=<P4g00>gR5g00?FR6P6g00?fR7P2g00@mFnp=3P4P5P6P6P7P2Ecp=Y1X12p=>f3R8P5P6P6P7f2R9P4P2Gbp=:g00=VR:#8R;#8R<#8R=#QR>,02#5P1%t=R?/r4R@%M:RA#MRB#QRC,O2#5X01P1%8=#8#8#8#8#QR=,04RD/0>%52X011GD>%5>RE#URF109=RG17G>,@>10G>'='9[1HG>113>RG108=RH/0>RI#211I>'4[1JH>11>3RHf4RI/0=RJ/0>RK,1>1CK3'4[1KJ>f5RJ/0=RK/7>#5\E1LK>f6RK/0=RL/0>/9L\E17L>P1f7RL/0=/0>P1f8RM/G=%5=RN#Uf9RO17O=,@=10O='='9[1HO=113=ROf:RP/0=RQ#211Q='4[1JP=11=3f;RQ/0=RR,1=1CR3'4[1KQ=f<RR/7=#5\N1LR=f=RS/0=/9S\N17S=P1f>/0=P1f?/G>f@RT17T>,@>10T>'='9\F1HT>fARF/0>RU#211U>'4\G1JF>fBRU/0>RV,1>1CV3'4\H1KU>fCRH/7>#5\E1LH>fDRV/0>/9V\E17V>P1fERV/0>P1PJg01<FRW1V3>'IPGeRGO1%22112>'4PS1V3=,IWPOeO1%2M11M='4PVPGO1%2T11T>'4g00>;RT%a:,`1RGg00lVRV#;RM#;RW#;RS#;#;RX#;RY#?5F1RZ%?X%?SRS%?WRW%?MRM9F1G'6'6'6'6%;Y#?AF1GS16WM'6,6Z'61T1V,6Mg01<l'_'S'S%^TRM3]%\TRTP1P11A1IP91A1KCDP4P11A1JP81A1LCDCD%[1RV%Z1RZPZ1R1>RW1R13RS'<,3Z,YZRG%s6RY%M;#>RX%>B9P1W%>;R;5E1'<,3ZC:PYPZPZ1R1=RB/<S,3Z,YZPY%8A#>9P1B%>ARA5E1,<X,3ZC:PYPZPZP5P6P6P7P1PSg00@F1X1:R:CB,3ZP1P:g01=XR6PWCB,3ZFqPYPZPZPGPY%><9P1W=E1:,<A,3ZC:PYPZ1<;S,3ZPY1<:S,3ZC:C:C:C:C:1pZ7R7P2P9g00AMR:g00AmRY'I1o29=N:YdAl134CkRYb6b7b8X91X:1X;1X<1X=1X>1X?1g01>?R:\ERE1@>LR;/=9,9J[P:\N1@=L/=I,9K[%29RL119>'41=;I,9K\E%5JREPE[[[[[^91^:1^;1^<1^=1^>1^?1P2PJPRfJPHPQPIPUPPPFP4fHfIO<b5b2b4b3bTbQbEbDbCb3bLbSbPbKbJbIb4bHbRbObGbFbBb2b11ODC1132R3P01094R0#2RF11041089#2Ai942P4n2001000000120000000UXA1X@1PF\3^A1^@1P2P9P=1g9>%2>10I>#2[\LPMPT%f1PVP1PSP6PBCB,3ZP7PYb6b7b8POP2b5bNO3b1,hDEW1O@C#5e1e?4,j?1d?4EWWMX01o"). Qed.

Lemma stk_window : forall (m : mem) lo hi a n, stk bsegs m lo hi -> lo <= a -> a + n <= hi -> 0 <= n ->
  stk bsegs m lo a /\ (exists junk, rw_cells bsegs m a [CB (Z.to_nat n) junk]) /\ stk bsegs m (a + n) hi.
Proof.
ltac2:(KReplay.run1 (kr_t_X_unregi ()) [] "p'0h04junkh14__x1h24__x2h34__x3h41xi001xh57__arithh64__ffh74__p1h88__varmaph95__with:2a0h;2FRh<1Hh=2H4h>4__p2h?4__x4h@1mhA1nhB1yhC2z4hD2H1hE2H2hF2H3hG2S1hH2S2hI3S23hJ2S3hK2SThL2_HhM1ahN2hihO2lohP1zp&0p;1p;2p;3p;4p;7p;<p;6p;8p;Bg000Lj1>Tg00D]j1bTg00E;j1TTg00E^j1hTg0000R0j21Tg00N3j22Tg00Oej1LTg014Nj2DTg0157j2BTg004aj1PTg00RYj3<Tg005Aj1dTg00[aj2MTg005ak100Tg00\?j4JTg006?j1~Tg006]j1}Tg007Hj2{Tg00\]j2ETg00]@j1qTg00]bj3WTg001Oj1mTg009:j2jTg003Kj2QTg009\j2iTg0031j3Ij1xTg00:Hj3gTg00:gj4fTg00S[R1j23Tg01>\j7OTg01@:R2j15Tg01@ZR3j2:Tg00MSR4j17Tg01A4R5j24Tg01AQj2ATg01Anj1cTg01BLk401Tg00g7l<^Tg01Boj2]Tg0106j2FTg01CQj2CTg01Ckj3zTg00^ij4RTg01DNj7yTg012fj1wTg013Dj2tTg013ej3sTg00<<j6rTg01Elj4pTg01FFj4UTg01Faj4oTg01:Rj3nTg007kj4XTg008Vj7VTg0172j7uTg00^Ej8vTg01H9j2YTg01ITj4STg01K0l<ZTg00fQlBlTg01KUj6kTg01L9j7|Tg00k;R6f2R7f1R8f0R9Cop=0g00<ZR:?n89p=?P7g00>gR;g00?FR<P<g00?fR=P:P8g00@FP9CXg00@mR>FVp=8P7P;P<P<P=P8P9Fup=@f3R?P;P<P<P=P7P8P9Gvp=9P6f4R@P?g00g\RA1Y78;<9CSp=61Y78=<A9p=eP6P7P8P9CSp=N1Q:9p=;P:g00i7RBP:P:P2P@P4P?g01L]P7P8P9M<Zp=aPBP:P:P:P4P4f5R4P@P?P7P8P9M<Zp=`P:P:P:P:P:P:P5P9P8P7P5P?P@P4f6R5f7R2f8RCf9RDMBlp=_AI:89p==g00=8RE9I:9p=KP8P;P<P<P=P9Ekp=\P:P8g01;_P9CXp=GP8P;P<P<P=P9P>FVp=HP7P;P<P<P=P8P9F|p=[g00=VR;#>R>#>RF#>RG#>#>#>#b#T%bG#TRG#h[A0@?711@712?7/1@11E?RHP6PCP2P4P5P?g00>;RIg00lVRJ#LRK#LRL#L,D:RM1D:LRL1D:JRJ'?'?g01<lRN'B%PIRO3<%dIRPP:P:1M:@P7&00:CJP81M:?RQCJ%~:RR%}:RS1{:ERT1E:FRF58S%q<R<PS1E:>R>=W:F%m;,E:RF58SP<PS1E:;RU=8S>RVP<A8S>F9@SVC9C9C91jS=R=P9P7g00AMRVg00AmRW'Q1i97=IVWdAg:E8CfRWb6b8b9X1:X2:X3:X?:127@/1?117?11?@11@4'3[[\H^1:^2:^3:^?:P9P4P2P5PCP8P7P?O7b5FOA0C24A0C45'3P1A0DC5A0D52f:RH?0D2%dGRGf;RVPC%52P9%PARAD6X0G':1225=0HC'3'3P9A0VHCf<RC?0DHP6f=RXPH12HDRDPVP9POPPP:1M:7P8PQCJRQPRPSA8ST>RYP<PSAW:U>RZ=8SFR[P<A8SUZ=@S[C9C9P=PWb6b8b9X1:X2:X3:11E81287/1?127?R[,1711[@'3[[^1:^2:^3:P9PCPHPVP5P2O5b5FOA0XHDA0XDV'3P1f>RD12VHRH70VA0DHCf?RH?0DCf@R2PX%5CP9PAD6X0G,:G12CV=0HX'3'3P912XC902XfARC12DX;0HfBRV?0CHfCR\%5HR]?e9AR^7N2X0G,:GR_12HDR`=0V2Ra'3P5P_PaP6PVPHP`%5DR6P8%76Ra,4`R_,1H1AEDRb,4`Rc,1HP:P:P0P9X4:RdP01189#cXB:X4:PHPH%;HP_PcPdPdPdP:P:g01MJ1489H01#;X@:XA:RcP`P`%;`PaPbPdPd%79#;X4BRBP6PbPd1AE9X4:R6PDPD%;DDaE`M:_M<^1]ED1FED1=bD'311DE%Kb'3'C1AEHP:p-0Rb1D:K/?J,?L/BNRK=<IOPPPQPRPS1\S41GF>,HS5@SR41\S51GFT,HSR55@S5[SP<PSPYP<Az:ZFRZ98SUC9C9P=PWb6b8b9X1:X2:X3:X7bW>1=78,3?RF%K7RD,3@'C11E7Ra14[@R[,17[[^1:^2:^3:^7b^>bP911CE1FECP8PCPVP7PXO7b5bCb=CRFyA0VH_122H%7]'4R]=N\^X0G,:G'3P1A0\2]fDR]12C2%52R2#7'4P2P9PAD6X0G,:GfER2PV%5CR1P9PAD6X0G,:GP912VC%71'4902VfGRV12]\%5\R\#7'4P\P9PAD6X0G,:GP3PGfHR3122]%5]R]#7'4P]P9PAD6X0GfIR]fFR\%52P9PAD6X0G,:GP9fJR212V\%5\R1#7'4P1P9PAD6PGfLR1P]%53RCP9PAD6X0GP8123VR^%5VRH#7R_'4RX,=3R@1AEVR`,4^R0,=3P:P:%x:RePdPe1=89#cXB:X4:P3P3%;3PXP0PdPdPdPcP^P^%;^P_P`PdPdPBPHP`PdP6PVPV%;VDaE`M:_M<^1]EV1FEV1=`V'311VE%K`'3'C1AE3P:%w;,t:=s:L/?JRJ,?M/BN1BJN=<IO5<I9<IKPPPQPRPSA8S>T=@S59[S4P<PSPYP<1GUZ,HSC9C9P=PWb6b8b9X1:X2:X3:X7b118E/3D,CF1=7[\a[^1:^2:^3:^7bP91FE2P8P2fKP7P\O6b5bCb=CRP@P:12]3%7C'4fMP9%5]P?PAD6XP:P8P]P9ErP1P]PCP7PAD6P9b;b<CpW;X0GP8P9O2n2001000000121100000W<WLP8P9O2n2001000000121000000b:P9CUCUWJWHP8P9O2n2001000000121000000b:WIWGP8P9O2n2001000000121000000b:WFWEWDWKXA:XM:XN:XO:W@o"). Qed.

Lemma stk_unwindow : forall (m : mem) lo hi a n cs, stk bsegs m lo a -> rw_cells bsegs m a cs -> Z.of_nat (cells_size cs) = n ->
  stk bsegs m (a + n) hi -> lo <= a -> a + n <= hi -> stk bsegs m lo hi.
Proof.
ltac2:(KReplay.run1 (kr_t_X_unregi ()) [] "h04__x1h14__x2h24__x3h34__x4h42S2h57__arithh64__ffh78__varmaph85__with94__x5h:4cstrh;1Ch<2Enh=2H1h>2H2h?2S1h@2S3hA1ahB2cshC2hihD2lohE1mhF1nhG1zp;1p;4p;3p;2p;5p;6p;8p;7g000Lj15Tg00D]j1JTg00E;j1DTg00E^j1MTg005Aj1ITg01Faj46Tg01ITj4WTg00L4j18Tg00MSj17Tg0031j3:Tg00N3j21Tg0000j20Tg01Mnj5KTg00dZj6]Tg00[<j1[Tg00Oej1=Tg014Nj2<Tg01:Rj3@Tg0157j2HTg004aj1VTg00RYj3ETg00[aj2>Tg005aj1RTg00\?j4;Tg006?j1QTg006]j1PTg007Hj2OTg00\]j29Tg00]@j1NTg00]bj3ATg001Oj1BTg007kj4?Tg009:j2LTg003Kj2STg009\j2TTg00:Hj3UTg00:gj4\Tg00S[j2GTg01ORj8FTg008Vj7ZTg0172j7YTg00^Ej8XTg00<ZR0f1R1g00@Ff0R2C?p=4P1g00>gR3g00?FR4P4g00?fR5P2g00@mFZp=2f2R6P3P4P4P5P1P2FYp=Cf3R7P3P4P4P5P6P1P2GXp=3g00=VR3#5R8#5R9#5R:#5#5#5#J#D%J:#D#M[g00g\#Ig00k;R:f5R;f4R<P6C6P:f6R=P7P1CW%86#7=:07P:f8R>11;<P=C610>=f7R?/1=/0>P:f;R@P>P=P<DKP:P@P>%8=#7,1>C6P0%8?#7P:f=RAf:RB11B2C6XG0P2P>P<E]P:f<RCf9RD11D>C6P:PAPCPBP@P?P:PAPB11BDP@P2P<%8>R>#[RDg00=8R:%7>'0R>g00>;REg00lVRF#=RG#=#=RH,<01<0G1<0F5@05@0RFg01<lRG'H%VERI3E%IERJP0P01>0<P6%R0RKC;RLP11>07C;%Q0RM%P0RN1O0:1909R9'4,2NRO%N4R4PN1903RP1908RQ5A0RR%B3,90R3'4,2NRSP4PNP0P9g01;_RTPQC?,2NP414PR,2N=CNSC3C3C31LN5R5P2P6g00AMRSg00AmRR'S1T26=:SRdAU0:1C\RRb6b7b8X00X10X20X3010:7R:1116/07A:0;7117<RS,0710S;'G[[[^00^10^20^30P2%8B#7RBPAP@PCP1P<P?O7b5b:GFPDP>%=H,<0=@0F/HG=EEIPJP0PLP1P01>0;P7PKC;C;PMPNPOP4PN%B8,90R89A0Q/43,2NP4PN14PQ,2NRPP4PNP0P9PTP8C?,2NP414Q3,2N9CNPC3C3C3C3P5PRb6b7b8X00X10X20X30X90116;/071067A:0=?10<;10;='G[[[\:^00^10^20^30^90P2P@PBPAPCf>P1P<P;P?O9b5b:GFb4b4W>W=W@W<W;W?WBXF0XA0XC0XD0WEo"). Qed.

Definition can_poison_entry := 0x57e5c%Z.

Lemma can_poison_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem),
  ro_cells bsegs m 0xc7c9c [C1 (Z_to_bv 8 1)] ->
  mem_inv bsegs m ->
  evt bsegs (leaf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x57e5c) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros CI MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 5 zstep.
  finish.
Qed.

Module KD.
From Ltac2 Require Import Ltac2 Constr.
Import Constr.Unsafe.
Ltac2 rec kr_remap (c : constr) : constr :=
  if Constr.equal c '(2147467764%Z) then '(2147467760%Z)
  else if Constr.equal c '(2147469756%Z) then '(2147469752%Z)
  else if Constr.equal c '(2147548324%Z) then '(2147548664%Z)
  else if Constr.equal c '(2147551322%Z) then '(2147551658%Z)
  else if Constr.equal c '(2148234248%Z) then '(2148234584%Z)
  else if Constr.equal c '(2148234264%Z) then '(2148234600%Z)
  else Constr.Unsafe.map kr_remap c.
Ltac2 kr_run1r (tab : string) (secs : string list) (s : string) : unit :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  Std.exact_no_check (kr_remap c);
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (kr_remap b))) (ph.(contents)).
End KD.
Lemma unreg_iter_head : forall (A K beg srz : Z) (w1 w3 w4 w5 w6 w7 : word)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (sp : word) F fc (m : mem),
  ro_cells bsegs m A [C8 (Z_to_bv 64 beg); C8 w1; C8 (Z_to_bv 64 srz); C8 w3; C8 w4; C8 w5; C8 w6; C8 w7] ->
  rw_cells bsegs m 0xc9118 [C1 (Z_to_bv 8 1)] ->
  ro_cells bsegs m 0xc7c9c [C1 (Z_to_bv 8 1)] ->
  ro_cells bsegs m 0xc5c50 [C4 (Z_to_bv 64 1)] ->
  ro_cells bsegs m 0xc8438 [C8 (Z_to_bv 64 0x7fff8000)] ->
  ro_cells bsegs m 0x159fe0 [C8 (Z_to_bv 64 0xffffffffffffffff)] ->
  ro_cells bsegs m 0xc11c0 [C8 (Z_to_bv 64 0xb8870)] ->
  stk bsegs m XS1_LO XS1_HI -> stk bsegs m XS2_LO XS2_HI -> stk bsegs m XS3_LO XS3_HI ->
  ((XS1_LO <= SHB + beg / 8 /\ SHB + beg / 8 + srz / 8 <= XS1_HI)
   \/ (XS2_LO <= SHB + beg / 8 /\ SHB + beg / 8 + srz / 8 <= XS2_HI)
   \/ (XS3_LO <= SHB + beg / 8 /\ SHB + beg / 8 + srz / 8 <= XS3_HI)) ->
  0 <= beg -> beg mod 8 = 0 -> 8 <= srz -> srz mod 8 = 0 -> beg + srz <= 0x61d000 -> srz / 8 < 0x10000 ->
  0xc3c10 <= A -> A + 64 <= 0xc4d50 -> 1 <= K <= 69 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (s0' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
        ms' = MS (mkR (Z_to_bv 64 0x43e88) sp gp tp t0' t1' t2' s0' (Z_to_bv 64 0x159f68) a0' a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 2) (Z_to_bv 64 0x1b37e) (Z_to_bv 64 A) (Z_to_bv 64 (2^61)) (Z_to_bv 64 0xc5cb0)
                      (Z_to_bv 64 0xc11c0) (Z_to_bv 64 0xc5cf0) (Z_to_bv 64 0xc5c38) (Z_to_bv 64 0xc8438) (Z_to_bv 64 K)
                      t3' t4' t5' t6')
                 F (Z_to_bv 64 0x43e88) fc None m' (seg_rom bsegs)
        /\ munch [(XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
        /\ stk bsegs m' XS1_LO XS1_HI /\ stk bsegs m' XS2_LO XS2_HI /\ stk bsegs m' XS3_LO XS3_HI)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0x159f68) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 2) (Z_to_bv 64 0x1b37e) (Z_to_bv 64 A) (Z_to_bv 64 (2^61)) (Z_to_bv 64 0xc5cb0)
             (Z_to_bv 64 0xc11c0) (Z_to_bv 64 0xc5cf0) (Z_to_bv 64 0xc5c38) (Z_to_bv 64 0xc8438) (Z_to_bv 64 K)
             t3 t4 t5 t6)
        F (Z_to_bv 64 0x43ea0) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros REC AI CP RG SHC THR RMS SC1 SC2 SC3 INS B0 B8 S8 S8m BT ST8 A0 A1 HK MI.
  unfold SHB in *.
  pose proof (munch_refl [(0x7fff8000 + beg / 8, 0x7fff8000 + beg / 8 + srz / 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUb : bv_unsigned (Z_to_bv 64 beg) = beg) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 srz) = srz) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
  astep.
  call asan_inited_spec; [exact AI| exact MI|].
  xsteps_to 0x43ec4%Z.
  do 6 xstep. fold_closed_regs.
  xstep.
  lstep. rewrite (land_7 beg B0), B8. xstep.
  lazymatch goal with REC : ro_cells bsegs ?mm A (?c0 :: ?c1 :: C8 ?v :: ?post) |- _ =>
    pose proof (C8_first_byte mm A v [c0; c1] post REC) as HR end.
  cbn [cells_size csize Nat.add] in HR. change (Z.of_nat 16) with 16 in HR.
  lstep. lstep. rewrite (byte_land7 srz S8m). xstep. xstep. clear HR.
  call can_poison_spec; [exact CP| assumption|].
  xstep.
  do 12 lstep.
  assert (E1 : beg ≫ 3 = beg / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E2 : (beg + srz + -8) ≫ 3 = beg / 8 + srz / 8 - 1).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  rewrite E1, E2.
  replace (2147450880 + (beg / 8 + srz / 8 - 1) + 1) with (2147450880 + beg / 8 + srz / 8) by lia.
  assert (EUN : bv_unsigned (Z_to_bv 64 (srz / 8)) = srz / 8) by (apply unsigned_lit; Z.div_mod_to_equations; lia).
  lstep.
  rewrite (Z.mod_small (2147450880 + beg / 8 + srz / 8)) by (Z.div_mod_to_equations; lia).
  rewrite (Z.mod_small (2147450880 + beg / 8)) by (Z.div_mod_to_equations; lia).
  replace (2147450880 + beg / 8 + srz / 8 - (2147450880 + beg / 8)) with (srz / 8) by lia.
  if_true.
  lstep. lstep. lstep.
  assert (N0 : 0 <= srz / 8) by (Z.div_mod_to_equations; lia).
  assert (DB : 0 <= 2147450880 + beg / 8 /\ 2147450880 + beg / 8 + srz / 8 <= 2^64) by (Z.div_mod_to_equations; lia).
  destruct INS as [(SL0 & SH0)|[(SL0 & SH0)|(SL0 & SH0)]].
  - destruct (stk_window _ _ _ (2147450880 + beg / 8) (srz / 8) SC1 SL0 SH0 N0) as (SA & (junk & DST) & SB). clear SC1.
    call memset_callZ; [exact DST| assumption| lia| lia| lia| lia|].
    pose proof (stk_unwindow _ _ _ _ (srz / 8) _ SA POST ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; reflexivity)
                  SB SL0 SH0) as SC1.
    apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|]. split; [exact WM|]. split; [assumption|]. split; [exact SC1| split; assumption].
  - destruct (stk_window _ _ _ (2147450880 + beg / 8) (srz / 8) SC2 SL0 SH0 N0) as (SA & (junk & DST) & SB). clear SC2.
    call memset_callZ; [exact DST| assumption| lia| lia| lia| lia|].
    pose proof (stk_unwindow _ _ _ _ (srz / 8) _ SA POST ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; reflexivity)
                  SB SL0 SH0) as SC2.
    apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|]. split; [exact WM|]. split; [assumption|]. split; [assumption| split; assumption].
  - destruct (stk_window _ _ _ (2147450880 + beg / 8) (srz / 8) SC3 SL0 SH0 N0) as (SA & (junk & DST) & SB). clear SC3.
    call memset_callZ; [exact DST| assumption| lia| lia| lia| lia|].
    pose proof (stk_unwindow _ _ _ _ (srz / 8) _ SA POST ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; reflexivity)
                  SB SL0 SH0) as SC3.
    apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|]. split; [exact WM|]. split; [assumption|]. split; [assumption| split; assumption].
Qed.

Lemma unreg_iter_tail : forall (A K odr : Z) (w0 w1 w2 w3 w4 w5 w6 : word)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (sp : word) F fc (m : mem) (o1 o2 o3 : byte),
  ro_cells bsegs m A [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 (Z_to_bv 64 odr)] ->
  rw_cells bsegs m 0x5fab40 [C1 o1] -> rw_cells bsegs m 0x5fab41 [C1 o2] -> rw_cells bsegs m 0x5fab42 [C1 o3] ->
  (odr = ODR_NONE \/ odr = 0x5fab40 \/ odr = 0x5fab41 \/ odr = 0x5fab42) ->
  0xc3c10 <= A -> A + 64 <= 0xc4d50 -> 1 <= K <= 69 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (ra' s0' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (o1' o2' o3' : byte),
        ms' = MS (mkR ra' sp gp tp t0' t1' t2' s0' (Z_to_bv 64 0x159f68) a0' a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 2) (Z_to_bv 64 0x1b37e) (Z_to_bv 64 (A + 64)) (Z_to_bv 64 (2^61)) (Z_to_bv 64 0xc5cb0)
                      (Z_to_bv 64 0xc11c0) (Z_to_bv 64 0xc5cf0) (Z_to_bv 64 0xc5c38) (Z_to_bv 64 0xc8438) (Z_to_bv 64 (K - 1))
                      t3' t4' t5' t6')
                 F (Z_to_bv 64 (if K =? 1 then 0x440a4 else 0x43ea0)) fc None m' (seg_rom bsegs)
        /\ munch [(0x5fab40, 0x5fab41); (0x5fab41, 0x5fab43)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
        /\ rw_cells bsegs m' 0x5fab40 [C1 o1'] /\ rw_cells bsegs m' 0x5fab41 [C1 o2'] /\ rw_cells bsegs m' 0x5fab42 [C1 o3'])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0x159f68) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 2) (Z_to_bv 64 0x1b37e) (Z_to_bv 64 A) (Z_to_bv 64 (2^61)) (Z_to_bv 64 0xc5cb0)
             (Z_to_bv 64 0xc11c0) (Z_to_bv 64 0xc5cf0) (Z_to_bv 64 0xc5c38) (Z_to_bv 64 0xc8438) (Z_to_bv 64 K)
             t3 t4 t5 t6)
        F (Z_to_bv 64 0x43e88) fc None m (seg_rom bsegs)).
Proof.
  intros until o3. intros REC O1 O2 O3 ODR A0 A1 HK MI.
  pose proof (munch_refl [(0x5fab40, 0x5fab41); (0x5fab41, 0x5fab43)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
  assert (EUK : bv_unsigned (Z_to_bv 64 K) = K) by (apply unsigned_lit; lia).
  assert (EUK1 : K <> 1 -> bv_unsigned (Z_to_bv 64 (K + -1)) = K + -1) by (intros; apply unsigned_lit; lia).
  unfold ODR_NONE in ODR.
  destruct ODR as [ -> | [ -> | [ -> | -> ] ] ].
  -
    lstep. lstep. xstep. lstep. lstep.
    destruct (Z.eqb_spec K 1) as [EK|NK].
    + subst K. xstep.
      apply evt_done. do 18 eexists. exists o1, o2, o3. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption| split; [assumption| split; assumption]].
    + specialize (EUK1 NK). lstep. if_false.
      replace (if K =? 1 then 278692 else 278176) with 278176 by (destruct (Z.eqb_spec K 1); [contradiction| reflexivity]).
      apply evt_done. do 18 eexists. exists o1, o2, o3. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption| split; [assumption| split; assumption]].
  -
    lstep. lstep. xstep. lstep. lstep. lstep.
    destruct (Z.eqb_spec K 1) as [EK|NK].
    + subst K. xstep. xstep.
      apply evt_done. do 18 eexists. exists (Z_to_bv 8 0), o2, o3. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption| split; [assumption| split; assumption]].
    + specialize (EUK1 NK). lstep. if_true.
      replace (if K =? 1 then 278692 else 278176) with 278176 by (destruct (Z.eqb_spec K 1); [contradiction| reflexivity]).
      apply evt_done. do 18 eexists. exists (Z_to_bv 8 0), o2, o3. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption| split; [assumption| split; assumption]].
  -
    lstep. lstep. xstep. lstep. lstep. lstep.
    destruct (Z.eqb_spec K 1) as [EK|NK].
    + subst K. xstep. xstep.
      apply evt_done. do 18 eexists. exists o1, (Z_to_bv 8 0), o3. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption| split; [assumption| split; assumption]].
    + specialize (EUK1 NK). lstep. if_true.
      replace (if K =? 1 then 278692 else 278176) with 278176 by (destruct (Z.eqb_spec K 1); [contradiction| reflexivity]).
      apply evt_done. do 18 eexists. exists o1, (Z_to_bv 8 0), o3. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption| split; [assumption| split; assumption]].
  -
    lstep. lstep. xstep. lstep. lstep. lstep.
    destruct (Z.eqb_spec K 1) as [EK|NK].
    + subst K. xstep. xstep.
      apply evt_done. do 18 eexists. exists o1, o2, (Z_to_bv 8 0). split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption| split; [assumption| split; assumption]].
    + specialize (EUK1 NK). lstep. if_true.
      replace (if K =? 1 then 278692 else 278176) with 278176 by (destruct (Z.eqb_spec K 1); [contradiction| reflexivity]).
      apply evt_done. do 18 eexists. exists o1, o2, (Z_to_bv 8 0). split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption| split; [assumption| split; assumption]].
Qed.

