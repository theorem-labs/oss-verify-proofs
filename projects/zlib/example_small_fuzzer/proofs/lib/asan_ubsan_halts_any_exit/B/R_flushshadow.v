                                                  

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk SysStep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_small R_m2s R_cache_defs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_flushshadow () := "K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z7mod_mulK47Corelib4Init5Logic3and01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow4pbegK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega7EnvRing5PExpr04c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow4pendC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4lnotC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z5ldiffC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith6BinInt1Z<ldiff_ones_rC56Stdlib6ZArith6BinInt1Z:ldiff_landC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z9land_commK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z:land_assocC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow9rel_cellsC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow:pbeg_factsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow:pend_factsI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_carveI47Corelib4Init5Logic2ex00C45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cb_splitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4ztgtC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses7rew_iffC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le8K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd01C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac9store_ctxC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac=munch_write_hC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac;stk_write_hC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac6ibs_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>call_ctx_introC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac8call_ctxK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zdisC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacDrw_cells_transport_sC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC46Stdlib9micromega;ZifyClasses8or_morphC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepC47Corelib4Init5Logic5proj1C47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zsep_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad4K4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_andC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_andK4ELinuxProcessSemantics5Riscv5Instr5instr0:C46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC46Stdlib9micromega;ZifyClasses5mkrelC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState5MSsvcK47Corelib4Init5Logic2ex01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow9relA_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7SysStep9evt_ecallc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow7land_pgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waK4ELinuxProcessSemantics5Riscv3Sem4core01C47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_cb_splitC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeK4ELinuxProcessSemantics5Riscv5Instr5instr06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow<g_got_sealedc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow@g_PageSizeCachedC46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I4ELinuxProcessSemantics5Riscv3Sem4core00K47Corelib4Init5Logic4True01K4ELinuxProcessSemantics5Riscv5Instr5msize04c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadowEg_got_pagesize_cachedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s>kHighShadowEndc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow9rel_entryI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd00K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr5aluop02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow:madv_ecallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s9m2s_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s;addr_in_memC56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7R_small9leaf_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s>m2s_53700_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameFstk_transport_disjointC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_transC45stdpp9bitvector;definitions5bv_eqC35stdpp7tactics<f_equal_helpc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow:rel_A_specc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow9madv_regsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s;kHighMemEndc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B=R_flushshadow;flush_entryC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlI47Corelib7Numbers7BinNums1N00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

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
Local Ltac zidle_begin_rw sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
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
Import ListNotations.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Definition rel_entry : Z := 0x71dbc.
Definition flush_entry : Z := 0x568ec.
Definition g_got_pagesize_cached : Z := 0xbdcf0.
Definition g_got_sealed : Z := 0xbdd50.
Definition g_PageSizeCached : Z := 0x1567e0.

Definition rel_cells (m : mem) : Prop :=
  rw_cells bsegs m g_got_pagesize_cached [C8 (Z_to_bv 64 g_PageSizeCached)]
  /\ rw_cells bsegs m g_got_sealed [C8 (Z_to_bv 64 1)]
  /\ rw_cells bsegs m g_PageSizeCached [C8 (Z_to_bv 64 4096)].

Definition pbeg (SA : Z) : Z := ((SA + 4095) / 4096 * 4096)%Z.
Definition pend (SE : Z) : Z := (SE / 4096 * 4096)%Z.

Lemma pbeg_facts : forall x, (0 <= x)%Z -> (x <= pbeg x < x + 4096 /\ pbeg x mod 4096 = 0)%Z.
Proof.
  intros x Hx. unfold pbeg. pose proof (Z.div_mod (x + 4095) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (x + 4095) 4096 ltac:(lia)).
  split; [lia | apply Z.mod_mul; lia].
Qed.

Lemma pend_facts : forall x, (0 <= x)%Z -> (x - 4096 < pend x <= x /\ pend x mod 4096 = 0)%Z.
Proof.
  intros x Hx. unfold pend. pose proof (Z.div_mod x 4096 ltac:(lia)). pose proof (Z.mod_pos_bound x 4096 ltac:(lia)).
  split; [lia | apply Z.mod_mul; lia].
Qed.

Lemma land_pg : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709547520 = (x / 4096 * 4096)%Z.
Proof.
  intros x Hx. change 18446744073709547520%Z with (Z.land (Z.lnot (Z.ones 12)) (Z.ones 64)).
  rewrite Z.land_assoc, (Z.land_comm x), <- Z.land_assoc, (Z.land_ones x 64) by lia. rewrite Z.mod_small by lia.
  rewrite Z.land_comm, <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Definition madv_ecall : Z := 0x68a04.

Definition madv_regs (ra sp gp tp t0 t1 t2 s0 s1 : word) (PB PE : Z) (a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    : bvmap 5 word :=
  mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 PB) (Z_to_bv 64 (PE - PB)) (Z_to_bv 64 4) (Z_to_bv 64 4) a4 a5 a6
      (Z_to_bv 64 233) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition relA_post (K : mem -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (PB PE lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a4' a5' a6' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MSsvc (madv_regs ra sp gp tp t0' t1' t2' s0 s1 PB PE a4' a5' a6' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F
                (Z_to_bv 64 madv_ecall) (Z_to_bv 64 233) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp) /\ K m'.

Lemma rel_A_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (B E lo : Z),
  rel_cells m -> (0 <= B < 2^62)%Z -> (0 <= E < 2^62)%Z -> (pbeg B < pend E)%Z ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (kHighShadowEnd + 8 <= lo)%Z ->
  mem_inv bsegs m ->
  evt bsegs (relA_post rel_cells ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (pbeg B) (pend E) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 B) (Z_to_bv 64 E) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 rel_entry) fc None m (seg_rom bsegs)).
Proof.
intros ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m B E lo.
intros RC HB HE HPE ST HLO HLO2 MI.
unfold rel_entry.
unfold kHighShadowEnd in HLO2.
pose proof (bv_unsigned_in_range 64 sp) as SPR.
destruct RC as (R1 & R2 & R3).
unfold g_got_pagesize_cached, g_got_sealed, g_PageSizeCached in *.
unfold pbeg, pend in HPE.
assert (Hlt : bv_ltu (Z_to_bv 64 (Z.land (bv_unsigned (Z_to_bv 64 (B + 4095))) 18446744073709547520)) (Z_to_bv 64 (Z.land (bv_unsigned (Z_to_bv 64 E)) 18446744073709547520)) = true).
{ rewrite !unsigned_lit by lia. rewrite (land_pg (B+4095)) by lia. rewrite (land_pg E) by lia.
  unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_lt. lia. }
fsteps (1%nat).
pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
pose proof (wmono_refl bsegs m) as WM.
carve_frame 32%nat ST.
do 40 (try lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      first [ rewrite Hlt; cbv iota beta
            | let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota ]
  | |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) => idtac "PC" pc; step
  end).
release_frame FR ST (bv_unsigned sp).
step_ecall.
unfold relA_post, madv_regs, pbeg, pend.
rewrite (unsigned_lit (B+4095)) by lia. rewrite (unsigned_lit E) by lia.
rewrite (land_pg (B+4095)) by lia. rewrite (land_pg E) by lia.
rewrite (unsigned_lit ((B+4095)/4096*4096)) by lia. rewrite (unsigned_lit (E/4096*4096)) by lia.
do 11 eexists.
refine (conj eq_refl (conj MU (conj WM (conj MI (conj ST _))))).
exact (conj R1 (conj R2 R3)).
Qed.
Lemma flush_A_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (P SZ lo : Z),
  m2s_cells m -> rel_cells m ->
  addr_in_mem P -> addr_in_mem (P + SZ) -> (0 <= SZ)%Z ->
  (pbeg (shad P) < pend (shad (P + SZ)))%Z ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (kHighShadowEnd + 8 <= lo)%Z ->
  mem_inv bsegs m ->
  evt bsegs (relA_post (fun m' => m2s_cells m' /\ rel_cells m') ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (pbeg (shad P)) (pend (shad (P + SZ))) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 flush_entry) fc None m (seg_rom bsegs)).
Proof.
intros ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m P SZ lo.
intros MC RC PA PA2 HSZ HPE ST HLO HLO2 MI.
unfold flush_entry.
unfold kHighShadowEnd in HLO2.
pose proof (bv_unsigned_in_range 64 sp) as SPR.
destruct RC as (R1 & R2 & R3).
unfold g_got_pagesize_cached, g_got_sealed, g_PageSizeCached in *.
unfold m2s_cells in MC. destruct MC as (M1 & M2 & M3).
assert (PA3 : addr_in_mem (SZ + P)) by (rewrite Z.add_comm; exact PA2).
fsteps (1%nat).
pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
pose proof (wmono_refl bsegs m) as WM.
carve_frame 32%nat ST.
do 60 (try lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      (let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota)
  | |- evt ?segs _ (MS _ _ (Z_to_bv 64 354616) _ _ ?m _) =>
      eapply evt_cut;
      [ eapply m2s_53700_spec; [ reflexivity | first [exact PA | exact PA3] | exact (conj M1 (conj M2 M3)) | assumption ]
      | post_call segs m ]
  | |- evt _ _ (MS _ _ (Z_to_bv 64 466364) _ _ _ _) => idtac
  | |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) => idtac "PC" pc; step
  end).
lazymatch goal with |- evt ?segs _ (MS _ _ (Z_to_bv 64 466364) _ _ ?m _) =>
      replace (Z_to_bv 64 (shad (SZ + P))) with (Z_to_bv 64 (shad (P + SZ))) by (rewrite (Z.add_comm SZ P); reflexivity);
      release_frame FR ST (bv_unsigned sp);
      eapply evt_cut;
      [ eapply (rel_A_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (shad P) (shad (P + SZ)) lo);
        [ exact (conj R1 (conj R2 R3)) | (unfold shad, SHB; unfold addr_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in PA; lia) | (unfold shad, SHB; unfold addr_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in PA2; lia) | exact HPE | exact ST | lia | (unfold kHighShadowEnd; lia) | assumption ]
      | post_call segs m ];
      apply evt_done; unfold relA_post; do 11 eexists;
      refine (conj eq_refl (conj _ (conj _ (conj _ (conj _ _)))));
      [ assumption | assumption | assumption | assumption | refine (conj (conj M1 (conj M2 M3)) _); assumption ]
end.
Qed.
