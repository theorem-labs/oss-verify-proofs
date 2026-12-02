(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/R_flushshadow.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 198 of its 305 lines of code are new or changed and 65 lines of the source are left out. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk SysStep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_small R_m2s R_cache_defs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_flushshadow () := "K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z7mod_mulK47Corelib4Init5Logic3and01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow4pbegK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega7EnvRing5PExpr04c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow4pendC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4lnotC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z5ldiffC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith6BinInt1Z<ldiff_ones_rC56Stdlib6ZArith6BinInt1Z:ldiff_landC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z9land_commK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z:land_assocC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow9rel_cellsC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow:pbeg_factsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow:pend_factsI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:wmono_reflC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame9stk_carveI47Corelib4Init5Logic2ex00C45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le8C45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec9b_addsextC56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells8cb_splitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step4ztgtC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses7rew_iffC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem:length_le8K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac4ibnd01C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac9store_ctxC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac=munch_write_hC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac;stk_write_hC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac6ibs_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac>call_ctx_introC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac8call_ctxK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac4zdisC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3TacDrw_cells_transport_sC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step>rw_cells_writeC46Stdlib9micromega;ZifyClasses8or_morphC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac4zsepC47Corelib4Init5Logic5proj1C47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac:zsep_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast6sf_ad4K4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec5v_andC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7alu_andK4ELinuxProcessSemantics5Riscv5Instr5instr0:C46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7alu_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec5v_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7alu_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;stk_releaseC46Stdlib9micromega;ZifyClasses5mkrelC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState5MSsvcK47Corelib4Init5Logic2ex01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow9relA_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7SysStep9evt_ecallc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow7land_pgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waK4ELinuxProcessSemantics5Riscv3Sem4core01C47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepArw_cells_cb_splitC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;wmono_writeK4ELinuxProcessSemantics5Riscv5Instr5instr06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow<g_got_sealedc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow@g_PageSizeCachedC46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I4ELinuxProcessSemantics5Riscv3Sem4core00K47Corelib4Init5Logic4True01K4ELinuxProcessSemantics5Riscv5Instr5msize04c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadowEg_got_pagesize_cachedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s>kHighShadowEndc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow9rel_entryI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac4ibnd00K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr5aluop02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow:madv_ecallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s9m2s_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s;addr_in_memC56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7R_small9leaf_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s>m2s_53700_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5FrameFstk_transport_disjointC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame;wmono_transC45stdpp9bitvector;definitions5bv_eqC35stdpp7tactics<f_equal_helpc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow:rel_A_specc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow9madv_regsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s;kHighMemEndc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A=R_flushshadow;flush_entryC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3ivlI47Corelib7Numbers7BinNums1N00".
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
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Local Ltac closedcond :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    lazymatch c with
    | negb (bv_eqb (Z_to_bv 64 _) (Z_to_bv 64 _)) => idtac
    | bv_eqb (Z_to_bv 64 _) (Z_to_bv 64 _) => idtac
    end;
    let v := eval vm_compute in c in
    lazymatch v with true => idtac | false => idtac end;
    replace c with v; [cbv iota | symmetry; vm_compute; reflexivity]
  end.
Local Ltac maxcond :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with true; [cbv iota | symmetry;
      unfold bv_ltu; rewrite (Z_to_bv_unsigned 64 (-1)%Z); replace (bv_wrap 64 (-1)%Z) with 18446744073709551615%Z by reflexivity; rewrite unsigned_lit by lia; apply Bool.negb_true_iff; apply Z.ltb_ge; lia]
  end.
Local Ltac hicond :=
  lazymatch goal with |- evt _ _ (MS _ _ (if (bv_ltu (Z_to_bv 64 _) (Z_to_bv 64 _)) then _ else _) _ _ _ _) =>
    lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with false; [cbv iota | symmetry; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia] end
  end.
Local Ltac lowcond :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ replace c with true; [cbv iota | symmetry;
              replace (Z.land ((Z.b2z (2147450880 <? 2147450879) + -1) mod 18446744073709551616) 2147450879) with 2147450879%Z by reflexivity;
              unfold bv_ltu; rewrite !unsigned_lit by lia; apply Bool.negb_true_iff; apply Z.ltb_ge; lia]
          | replace c with false; [cbv iota | symmetry;
              replace (Z.land ((Z.b2z (2147450880 <? 2147450879) + -1) mod 18446744073709551616) 2147450879) with 2147450879%Z by reflexivity;
              unfold bv_ltu; rewrite !unsigned_lit by lia; apply Bool.negb_false_iff; apply Z.ltb_lt; lia] ]
  end.
Local Ltac walk := idtac.
Import ListNotations.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Definition rel_entry : Z := 0x71c28.
Definition flush_entry : Z := 0x56758.
Definition g_got_pagesize_cached : Z := 0xbb2d0.
Definition g_got_sealed : Z := 0xbb330.
Definition g_PageSizeCached : Z := 0x153da0.

Definition rel_cells (m : mem) : Prop :=
  rw_cells asegs m g_got_pagesize_cached [C8 (Z_to_bv 64 g_PageSizeCached)]
  /\ rw_cells asegs m g_got_sealed [C8 (Z_to_bv 64 1)]
  /\ rw_cells asegs m g_PageSizeCached [C8 (Z_to_bv 64 4096)].

Definition pbeg (SA : Z) : Z := ((SA + 4095) / 4096 * 4096)%Z.
Definition pend (SE : Z) : Z := (SE / 4096 * 4096)%Z.

Lemma pbeg_facts : forall x, (0 <= x)%Z -> (x <= pbeg x < x + 4096 /\ pbeg x mod 4096 = 0)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_flushshadow ()) [] "h07__arithh14__ffh26__sat1h38__varmaph45__with54__p1h66__sat2h74__x1h84__x2h94__x3h:1Hh;2H0h<2Hxh=6__sat0h>1xp;1p;2p;4p;6p;3p;7p;8g0000j1GTg000Uj1ITg0013j21Tg001Pj1?Tg0025j1ZTg002Uj1XTg0035j1WTg003Sj1VTg0041j1TTg004\j2CTg005?j4@Tg005jj6hTg006Nj2`Tg0070j2^Tg007Jj2]Tg0086j3=Tg008Pj3\Tg008oj4[Tg009aj3YTg00:Bj2<Tg00:_j2ATg00;<j23Tg00;\j2LTg00<Mj2JTg00=>j25Tg00=Zj3UTg00>Aj24Tg00>\j2BTg00?8j1>Tg00?Wj2:Tg00@@j1STg00@^j2QTg00A?j3RTg00Ahj3;Tg00BQj2PTg00C=j3OTg00C]j2KTg00D;j4iTg00DYj2HTg00E<j3FTg00E_j1gTg00FAj6_Tg00Fej3NTg00GHj3aTg00Gij4bTg00HDj1cTg00I^j7dTg00JBj8eTg00Jfj7fTg00KJR0f0R1'Bp=0%G1#Gp=9%?1#?p=7f1R2g00KhR3g00LGR4P4g00LgR5P1g00MGFdp=2g00MgR6?=10p=EP6P2g00NEP1C@p=DP6P2g00NlP1C@p=8f3R7P3P4P4P5f2R8P2P1Gep=6P8P3P4P4P5P2P1Ffp=M%01g00OSR9#GR:#9#9#9#9#9#IR;,12R<%?9R=#?#7#7#7#7#7#IR>g00P8R?#ZR@%X?RA%W6RB%V6RC%T6RDP3P4P4P5P61C6>REg00PdRF1C60RGC@,2DEh1`D5RHP1P8g00QKRIg00QkRJ'^1]18==IJdA\602C[RJb1b3b4%E>g00RK[P1b0RI3Y1<<>,A>13<>'19=6<118;R<1L<>%0<%0>RKf4RL/1;RM/3>#0[[117;RN/J>%0NROf5RP/1;RQ/<>#0\K[P@PAPBPC1DGE,2DPHPJb1b3b4150>P1b0b=b27U>13<>R0#0150>'41<N>R0/A>RB,B7117>,5B'413B>#E1LN>RN13Q>#0\K\ORO1JM>RQ%0Mf6RM/1;RB/<>RR#0\K[RSp-0RTg00RhRU#>#>RV#>RW#>,:6%S9,Q61:6VRV5R61:6URU5;65;6g00SGRX'P1:6WA;6VU5;6/PX=O?@5O?PAP61K68P21K67CiPCPDPD1H69R91C6;5F6RC,8G,2D%g4RAPD18GE,2DPA1H6:R:,8G,2DC6C6PAPDPDP3P4P4P5PPE_1D:E,2D5MDPAPDP6PCPF1H6=R=9N6E=F6:C@,2DPAPD18G9,2DPAAN6=ER=,89,2DAF69E,D=,2D5MDC6C6C6C6PHPJb1b3b4X76X86X96W5111;#0%0L\K[157>,4L1A>7/1L9=6<%071AP>R<,BL11L>,5<'4[[[[^76^86^96^5TP113B>RB#0PBPRPMP8P7PLPPO8b0b2b6PNPOPQPSPIb2b69a0>Cbb;b:%c2R0,B2112>,50'4130>#E'4eW<X>6o"). Qed.

Lemma pend_facts : forall x, (0 <= x)%Z -> (x - 4096 < pend x <= x /\ pend x mod 4096 = 0)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_flushshadow ()) [] "h07__arithh14__ffh26__sat1h38__varmaph45__with54__p1h66__sat2h74__x1h84__x2h94__x3h:1Hh;2H0h<2Hxh=6__sat0h>1xp;1p;2p;4p;6p;3p;7p;8g001Pj1;Tg000Uj1PTg0025j1jTg002Uj1\Tg0035j1XTg003Sj1UTg0041j1TTg004\j2ETg005?j47Tg005jj6NTg006Nj2iTg0070j2gTg007Jj2^Tg0086j3=Tg008Pj3ZTg008oj4YTg009aj3VTg00:Bj26Tg00:_j29Tg00;<j22Tg0013j2GTg00;\j3FTg00<Mj3HTg00=>j23Tg00=Zj3STg00>Aj24Tg00T3j2DTg00>\j2:Tg00?8j1?Tg00?Wj28Tg00@@j1OTg00@^j2QTg00A?j3RTg00Ahj3>Tg00BQj2KTg00C=j3MTg00C]j2LTg00D;j4hTg00E_j1fTg0000j1eTg00DYj2BTg00FAj6]Tg00Fej3JTg00E<j3[Tg00TPj3_Tg00GHj3`Tg00Gij4aTg00U3j1bTg00I^j7cTg00JBj8dTg00Jfj7WTg00KJR0f0R1':p=0%;1#;p=5f1R2g00KhR3g00LGR4P4g00LgR5P1g00MGFcp=1g00MgR6?=10p=@P6P2g00NEP1C7p=CP6P2g00NlP1C7p=Af3R7P3P4P4P5f2R8P2P1Gdp=<P8P3P4P4P5P2P1FWp=I%01g00OSR9#;R:#;#5#5#5#5#5#PR;g00P8R<#jR=%\<R>%X6R?%U6R@%T6RAP3P4P4P5P61E6;RBg00PdRC1E60RDC7,1AEN1iA5REP1P8g00QKRFg00QkRG'g1^18==FGdAZ602CYRGb1b3b4%@;g00RK[P1b0RF5V2162;,9;122;'G9=62AF8;2%0;RH127;#0[AH7;8f4RI/6;#0\HP=P>P?P@1CDB,1APEPGb1b3b4130;P1b0b=b29S8;128;R0#0130;'41D7;R0167;R?/9;RJ'31:J7'412J;#@AF7;8RJ12I;#0\HRKAHI;7RLf5RM/6;#0\HRNp-0ROg00RhRP#?RQ#?RR#?,86%O9,Q6186QRQ5R6186PRP5>65>6g00SGRS'K186RA>6QP5>6/KS=M<=5M<P>P61L68P21L67ChP@PAPA1ADB,1A%f4R@%e9,B6R>,AD,1AC<P@PAPAP3P4P4P5PME]1C>B,1A5IAP@PAP61B69R9PC1B6:R:9J6B=[6>C7,1AP@A_69BAJ6:BR:'C,1A1A:9,1A5IAC<C<C<PEPGb1b3b4X76X86X96W5%07\H137;,4I19;7/GI9=6819I;RH,301:H7'4[[[^76^86^96^5OP1f6R1/2;RO#0PO161;P1P8P7PIO7b0b2b6PJPKPLPNPFb2b69`?;Cab;b:1D2;%b2R?'31:?2'412?;#@'4eW<X>6o"). Qed.

Lemma land_pg : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709547520 = (x / 4096 * 4096)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_flushshadow ()) [] "h06__sat1h11zh27__arithh34__ffh46__sat0h58__varmaph65__with72Hah84__x1h92Hxh:1xp;1p;2p;3p;4p;6p;7p;8g001Pj1:Tg000Uj18Tg00VMj2CTg00=>j29Tg00>Aj2?Tg0000j1QTg00Vjj1>Tg00WHj1ITg00Wfj20Tg00:Bj2<Tg00:_j26Tg0086j34Tg00;<j2dTg00XDj2]Tg00Xcj2YTg00YCj2WTg0070j2=Tg00Ycj2VTg00ZKj3UTg00Zoj2TTg0025j1PTg002Uj1OTg0035j1NTg003Sj1LTg0041j1KTg004\j27Tg006Nj2JTg007Jj2HTg008Pj3GTg008oj4MTg00[Pj3FTg00\9j3RTg00\bj3ETg00]Hj2STg00]lj6ATg00^Hj2DTg00C]j2fTg00DYj2eTg00^kj1cTg00_Ij3bTg005?j4@Tg00Jfj7\Tg00E_j1ZTg00JBj8[Tg00_lj3XTg00`Oj3^Tg00a2j3BTg00>\j2_Tg00I^j7`Tg00aVj6aTg00KJR0f0R1'_p=3%:1#:p=2g00MgR2f1R3g00NlP1C@p=;P3g00KhR4g00LGR5P5g00LgR6P1g00MGF`p=5P2f4R7f3f2R8P3P1Eap=1%31g00OSR9#:R:#8R;%::#2#2R:#8R<'CR=,91'?R>%Q9#2#8R?#>R@#IRA,03RB%><RC'0%2:#2#2#8RD,<8/6DRE9421X12RF10A3RG101C=42EX12P2103CRH,0APF1d3=RI10A1=42EX12RJP3PJPBPFP21]3@RJPF1Y3?RK/W?RLPF1C;?RM,6KPF1<3M161M=42EX121<3D/6D,=2PK1V;<RD190;RE%3<RM190=[RF[RN%3;ROg00b4RPAU;<3UW7RQ%3=\P^7OROP3g00bP1T0;'=PEeO1REPFg00P8RP#PRR%OPRP%N2RS%L2RT%K2RU1720RV172?';'51JU6RWP1P8g00QKRXg00QkRY'=1H18=4XYdAG203CMR0b3b5b6%3?P1b2b0b4b0RY9F3?D1PLARK?YD1PJAE3?YD1PB1S3@EAPG1DA3D1PIPDPNPQPOPEPFPRPP1f23PTPUP4P5P5P6PUP4P5P5P61e29R9,;V,5UP2P9g00NE172;%c:5b2C@,5UF\R:%Z5P:G[PWP0b3b5b6X82%33193='?\>^82P1f5P7O2b2b0b4b09X3=D1PHPDPNPQPOPEPFPRPPPSPT172<,;V,5UPWP0b3b5b6PMP1b2b0b4b09^3<D110GCABA3CEAPB1D3AD110AC,03AB3ACD1W9X:2o"). Qed.

Definition madv_ecall : Z := 0x68870.

Definition madv_regs (ra sp gp tp t0 t1 t2 s0 s1 : word) (PB PE : Z) (a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    : bvmap 5 word :=
  mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 PB) (Z_to_bv 64 (PE - PB)) (Z_to_bv 64 4) (Z_to_bv 64 4) a4 a5 a6
      (Z_to_bv 64 233) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition relA_post (K : mem -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (PB PE lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a4' a5' a6' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MSsvc (madv_regs ra sp gp tp t0' t1' t2' s0 s1 PB PE a4' a5' a6' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F
                (Z_to_bv 64 madv_ecall) (Z_to_bv 64 233) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp) /\ K m'.

Lemma rel_A_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (B E lo : Z),
  rel_cells m -> (0 <= B < 2^62)%Z -> (0 <= E < 2^62)%Z -> (pbeg B < pend E)%Z ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (kHighShadowEnd + 8 <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (relA_post rel_cells ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (pbeg B) (pend E) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 B) (Z_to_bv 64 E) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 rel_entry) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros CE HB HE HPE ST HLO HLO2 MI.
  unfold rel_cells in CE. destruct CE as (C1 & C2 & C3).
  unfold g_got_pagesize_cached, g_got_sealed, g_PageSizeCached, kHighShadowEnd in *.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 32%nat ST.
  repeat zstep.
  ifT.
  repeat zstep.
  ifF.
  repeat zstep.
  lazymatch goal with |- evt _ _ ?ms => idtac "MSG" ms end.
  rewrite (land_pg (B + 4095)) by lia.
  rewrite (land_pg E) by lia.
  unfold pbeg, pend in HPE.
  ifF.
  repeat zstep.
  lazymatch goal with |- evt _ _ ?ms => idtac "MSG" ms end.
  ifF.
  repeat zstep.
  ifT.
  repeat zstep.
  lazymatch goal with |- evt _ _ ?ms => idtac "MSG" ms end.
  step_ecall.
  release_frame FR ST (bv_unsigned sp).
  unfold relA_post, madv_regs, pbeg, pend.
  do 11 eexists.
  split; [reflexivity|].
  replace (bv_unsigned sp - 32)%Z with (bv_unsigned sp + -32)%Z by lia.
  refine (conj MU (conj WM (conj MI (conj ST _)))).
  unfold rel_cells. exact (conj C1 (conj C2 C3)).
Qed.

Lemma flush_A_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (P SZ lo : Z),
  m2s_cells m -> rel_cells m ->
  addr_in_mem P -> addr_in_mem (P + SZ) -> (0 <= SZ)%Z ->
  (pbeg (shad P) < pend (shad (P + SZ)))%Z ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (kHighShadowEnd + 8 <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (relA_post (fun m' => m2s_cells m' /\ rel_cells m') ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (pbeg (shad P)) (pend (shad (P + SZ))) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 flush_entry) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros MC CE HP HPS HSZ HPE ST HLO HLO2 MI.
  unfold m2s_cells in MC. destruct MC as (M1 & M2 & M3).
  unfold rel_cells in CE. destruct CE as (C1 & C2 & C3).
  unfold g_got_pagesize_cached, g_got_sealed, g_PageSizeCached, kHighShadowEnd, SHB, kHighMemEnd, kLowMemEnd in *.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 32%nat ST.
  repeat zstep.
  unfold addr_in_mem, kHighShadowEnd, kHighMemEnd, kLowMemEnd in *.
  destruct HP as [HP | HP]; destruct HPS as [HPS | HPS].
  all: assert (RP : 0 <= P < 2^64) by lia.
  all: assert (RQ : 0 <= P + SZ < 2^64) by lia.
  1: { repeat zstep. lowcond. repeat zstep. lowcond. repeat zstep.
  repeat first [zstep | closedcond].
  repeat first [zstep | closedcond | maxcond | hicond].
  assert (E1 : Z.land ((2147450880 + Z.shiftr P 3 + 4095) mod 18446744073709551616) 18446744073709547520 = pbeg (shad P)).
  { unfold pbeg, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite Z.mod_small by lia. rewrite land_pg by lia.
    replace (2147450880 + P / 8 + 4095)%Z with (P / 8 + 2147450880 + 4095)%Z by lia. reflexivity. }
  assert (E2 : Z.land ((2147450880 + Z.shiftr (SZ + P) 3) mod 18446744073709551616) 18446744073709547520 = pend (shad (P + SZ))).
  { unfold pend, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos (SZ + P) 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound (SZ + P) 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite Z.mod_small by lia. rewrite land_pg by lia.
    replace (2147450880 + (SZ + P) / 8)%Z with ((P + SZ) / 8 + 2147450880)%Z by (rewrite Z.add_comm; lia). reflexivity. }
  assert (E1' : Z.land (2147450880 + Z.shiftr P 3 + 4095) 18446744073709547520 = pbeg (shad P)).
  { unfold pbeg, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite land_pg by lia.
    replace (2147450880 + P / 8 + 4095)%Z with (P / 8 + 2147450880 + 4095)%Z by lia. reflexivity. }
  assert (E2' : Z.land (2147450880 + Z.shiftr (SZ + P) 3) 18446744073709547520 = pend (shad (P + SZ))).
  { unfold pend, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos (SZ + P) 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound (SZ + P) 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite land_pg by lia.
    replace (2147450880 + (SZ + P) / 8)%Z with ((P + SZ) / 8 + 2147450880)%Z by (rewrite Z.add_comm; lia). reflexivity. }
  try rewrite E1, E2.
  try rewrite E1', E2'.
  assert (SP : (0 <= shad P < 2^62)%Z) by (unfold shad, SHB; pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)); lia).
  assert (SQ : (0 <= shad (P + SZ) < 2^62)%Z) by (unfold shad, SHB; pose proof (Z.div_pos (P + SZ) 8 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound (P + SZ) 8 (2^61) ltac:(lia) ltac:(lia)); lia).
  pose proof (pbeg_facts (shad P) ltac:(lia)) as PB1. pose proof (pend_facts (shad (P + SZ)) ltac:(lia)) as PE1.
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota | symmetry; apply Bool.negb_false_iff; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia] end.
  repeat first [zstep | closedcond].
  try rewrite E1, E2.
  try rewrite E1', E2'.
  try (lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota | symmetry; apply Bool.negb_false_iff; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia] end).
  repeat first [zstep | closedcond | maxcond | hicond].
  step_ecall.
  release_frame FR ST (bv_unsigned sp).
  unfold relA_post, madv_regs.
  do 11 eexists.
  split; [reflexivity|].
  replace (bv_unsigned sp - 32)%Z with (bv_unsigned sp + -32)%Z by lia.
  refine (conj MU (conj WM (conj MI (conj ST _)))).
  split; [ exact (conj M1 (conj M2 M3)) | exact (conj C1 (conj C2 C3)) ].
  }
  1: { repeat zstep. lowcond. repeat zstep. lowcond. repeat zstep.
  repeat first [zstep | closedcond].
  repeat first [zstep | closedcond | maxcond | hicond].
  assert (E1 : Z.land ((2147450880 + Z.shiftr P 3 + 4095) mod 18446744073709551616) 18446744073709547520 = pbeg (shad P)).
  { unfold pbeg, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite Z.mod_small by lia. rewrite land_pg by lia.
    replace (2147450880 + P / 8 + 4095)%Z with (P / 8 + 2147450880 + 4095)%Z by lia. reflexivity. }
  assert (E2 : Z.land ((2147450880 + Z.shiftr (SZ + P) 3) mod 18446744073709551616) 18446744073709547520 = pend (shad (P + SZ))).
  { unfold pend, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos (SZ + P) 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound (SZ + P) 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite Z.mod_small by lia. rewrite land_pg by lia.
    replace (2147450880 + (SZ + P) / 8)%Z with ((P + SZ) / 8 + 2147450880)%Z by (rewrite Z.add_comm; lia). reflexivity. }
  assert (E1' : Z.land (2147450880 + Z.shiftr P 3 + 4095) 18446744073709547520 = pbeg (shad P)).
  { unfold pbeg, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite land_pg by lia.
    replace (2147450880 + P / 8 + 4095)%Z with (P / 8 + 2147450880 + 4095)%Z by lia. reflexivity. }
  assert (E2' : Z.land (2147450880 + Z.shiftr (SZ + P) 3) 18446744073709547520 = pend (shad (P + SZ))).
  { unfold pend, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos (SZ + P) 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound (SZ + P) 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite land_pg by lia.
    replace (2147450880 + (SZ + P) / 8)%Z with ((P + SZ) / 8 + 2147450880)%Z by (rewrite Z.add_comm; lia). reflexivity. }
  try rewrite E1, E2.
  try rewrite E1', E2'.
  assert (SP : (0 <= shad P < 2^62)%Z) by (unfold shad, SHB; pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)); lia).
  assert (SQ : (0 <= shad (P + SZ) < 2^62)%Z) by (unfold shad, SHB; pose proof (Z.div_pos (P + SZ) 8 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound (P + SZ) 8 (2^61) ltac:(lia) ltac:(lia)); lia).
  pose proof (pbeg_facts (shad P) ltac:(lia)) as PB1. pose proof (pend_facts (shad (P + SZ)) ltac:(lia)) as PE1.
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota | symmetry; apply Bool.negb_false_iff; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia] end.
  repeat first [zstep | closedcond].
  try rewrite E1, E2.
  try rewrite E1', E2'.
  try (lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota | symmetry; apply Bool.negb_false_iff; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia] end).
  repeat first [zstep | closedcond | maxcond | hicond].
  step_ecall.
  release_frame FR ST (bv_unsigned sp).
  unfold relA_post, madv_regs.
  do 11 eexists.
  split; [reflexivity|].
  replace (bv_unsigned sp - 32)%Z with (bv_unsigned sp + -32)%Z by lia.
  refine (conj MU (conj WM (conj MI (conj ST _)))).
  split; [ exact (conj M1 (conj M2 M3)) | exact (conj C1 (conj C2 C3)) ].
  }
  1: { exfalso. lia. }
  1: { repeat first [zstep | closedcond | lowcond | maxcond | hicond].
  repeat first [zstep | closedcond].
  repeat first [zstep | closedcond | maxcond | hicond].
  assert (E1 : Z.land ((2147450880 + Z.shiftr P 3 + 4095) mod 18446744073709551616) 18446744073709547520 = pbeg (shad P)).
  { unfold pbeg, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite Z.mod_small by lia. rewrite land_pg by lia.
    replace (2147450880 + P / 8 + 4095)%Z with (P / 8 + 2147450880 + 4095)%Z by lia. reflexivity. }
  assert (E2 : Z.land ((2147450880 + Z.shiftr (SZ + P) 3) mod 18446744073709551616) 18446744073709547520 = pend (shad (P + SZ))).
  { unfold pend, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos (SZ + P) 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound (SZ + P) 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite Z.mod_small by lia. rewrite land_pg by lia.
    replace (2147450880 + (SZ + P) / 8)%Z with ((P + SZ) / 8 + 2147450880)%Z by (rewrite Z.add_comm; lia). reflexivity. }
  assert (E1' : Z.land (2147450880 + Z.shiftr P 3 + 4095) 18446744073709547520 = pbeg (shad P)).
  { unfold pbeg, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite land_pg by lia.
    replace (2147450880 + P / 8 + 4095)%Z with (P / 8 + 2147450880 + 4095)%Z by lia. reflexivity. }
  assert (E2' : Z.land (2147450880 + Z.shiftr (SZ + P) 3) 18446744073709547520 = pend (shad (P + SZ))).
  { unfold pend, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3)%Z with 8%Z.
    pose proof (Z.div_pos (SZ + P) 8 ltac:(lia) ltac:(lia)) as DP. pose proof (Z.div_le_upper_bound (SZ + P) 8 (2^61) ltac:(lia) ltac:(lia)) as DU.
    rewrite land_pg by lia.
    replace (2147450880 + (SZ + P) / 8)%Z with ((P + SZ) / 8 + 2147450880)%Z by (rewrite Z.add_comm; lia). reflexivity. }
  try rewrite E1, E2.
  try rewrite E1', E2'.
  assert (SP : (0 <= shad P < 2^62)%Z) by (unfold shad, SHB; pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound P 8 (2^61) ltac:(lia) ltac:(lia)); lia).
  assert (SQ : (0 <= shad (P + SZ) < 2^62)%Z) by (unfold shad, SHB; pose proof (Z.div_pos (P + SZ) 8 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound (P + SZ) 8 (2^61) ltac:(lia) ltac:(lia)); lia).
  pose proof (pbeg_facts (shad P) ltac:(lia)) as PB1. pose proof (pend_facts (shad (P + SZ)) ltac:(lia)) as PE1.
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota | symmetry; apply Bool.negb_false_iff; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia] end.
  repeat first [zstep | closedcond].
  try rewrite E1, E2.
  try rewrite E1', E2'.
  try (lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota | symmetry; apply Bool.negb_false_iff; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia] end).
  repeat first [zstep | closedcond | maxcond | hicond].
  step_ecall.
  release_frame FR ST (bv_unsigned sp).
  unfold relA_post, madv_regs.
  do 11 eexists.
  split; [reflexivity|].
  replace (bv_unsigned sp - 32)%Z with (bv_unsigned sp + -32)%Z by lia.
  refine (conj MU (conj WM (conj MI (conj ST _)))).
  split; [ exact (conj M1 (conj M2 M3)) | exact (conj C1 (conj C2 C3)) ].
  }
Qed.
