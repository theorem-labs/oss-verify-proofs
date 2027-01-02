(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiD ZHarnessD ZInstD ZOkD ZInstOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface ZApiInst ZApiInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_iface D_defs D_kit D_libiface D_clx I_lift X_atexit L_libA HandoffImage Zlib_iface Zh_kit Zp_bkit Zd_needsA Zd_h_ifaceA Zd_h_kitA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zd_fuzzwA () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsKrespectful_per_obligation_1K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z;le_gt_casesC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic3iffC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr06K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z9mod_smallC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega7Formula01C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z>mod_unique_posC47Corelib4Init5Logic6eq_indK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula09K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_fuzzwA=size_test_genC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z9land_onesC47Corelib7Classes?RelationClasses>iff_TransitiveC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit<le8_of_bytesC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8K47Corelib4Init5Logic3and01C47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit?rw_cells_recastK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_constsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_fuzzwA9fzd_frameC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC45stdpp9bitvector;definitions;bv_unsignedC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_carveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacArw_cells_split_CBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac;mk_CB_cellsC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics5Riscv5Instr5instr07C45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesK4ELinuxProcessSemantics5Riscv3Sem4core01K47Corelib4Init9Datatypes4prod01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C47Corelib5Lists7ListDef6firstnC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC47Corelib4Init5Logic8eq_transC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4ztgtC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_ub_of_boundC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zsep_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@ro_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast=munch_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast;stk_write_nC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@ro_cells_read_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_luiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5b_luiK4ELinuxProcessSemantics5Riscv5Instr5instr01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_addiwC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFastAsf_store8_direct0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeAunsigned_lit_landC56Stdlib6ZArith6BinInt1Z6ltb_ltc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_fuzzwA>size_test_landC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith6BinInt1Z7add_0_rC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr04K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC56Stdlib6ZArith6BinInt1Z6ltb_gec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_fuzzwA<rw_CB8_to_C8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit<rw_cells_appK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_evt_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics5Riscv5Instr5instr06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutOg_shadow_memory_dynamic_addressC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout@g_GOT_detect_uarC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutOg_detect_stack_use_after_returnI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5ZApiD6ZD_MAXC46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5msize04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutHg_GOT_shadow_offset_cellC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:D_libiface6e_fuzzI4ELinuxProcessSemantics5Riscv3Sem4core00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02I47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums1N01C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C4ELinuxProcessSemantics5Riscv3Sem2w1C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState:interp_effC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;lift_resultC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState8step_genC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA8ZDH_DATAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA;ZDH_DATALENC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow5sh_okC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7eqb_neqK46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3sxbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAsext_extract_byteC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic5proj2C46Stdlib4Bool4Bool=negb_true_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<R_isPoisoned<signed_lit64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<R_isPoisoned9sxb_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlK4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr;branch_cond03C56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr9u8ro_readC45stdpp9bitvector;definitions7bv_wrapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec<bv_wrap8_modC45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5ZApiD7dictlenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3zxbK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAzext_extract_byteC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4znotK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA;ZDH_DICTLENC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceACe_test_dict_deflateC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceACe_test_dict_inflateC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6e_free".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi the_zapiD.

Lemma size_test_gen : forall k n, 0 <= n < 2^30 -> - 2^30 < k < 0 ->
  ((n + k) mod 18446744073709551616 < 18446744073709551616 + k + 1 <-> n < 1 \/ - k - 1 < n).
Proof.
ltac2:(KReplay.run1 (kr_t_Zd_fuzzwA ()) [] "h04__x1h14__x2h24__p1h37__arithh44__ffh56__sat0h66__sat1h78__varmaph85__with92Hah:4__p2h;6__sat2h<6__sat3h=1Gh>1zh?1Hh@2HkhA2HnhB1khC1nhD1op;1p;2p;3p;4p;7p;6p;8p-1R0p10000p4p710p9P0p1000SR1p4p710p9P0P1p4p7210p9P0P1p4p73110p9P0p10011p4p710p9g001ij12Tg002Nj1=Tg002lj1CTg003Qj2STg003nj20Tg004Jj25Tg004ej17Tg005Bj2YTg005gj2<Tg006CR0j2:Tg006]j21Tg007:j2FTg007Zj2>Tg0087j2@Tg008Pj2QTg0098j3NTg009\j1^Tg00:<j1]Tg00:\j2\Tg00;:j1[Tg00;Xj4ZTg00<6j1XTg00<Tj1WTg00=?j2KTg00=bj2JTg00>Ej1VTg00>gj2ATg00?Jj1HTg00?hj3OTg00@Kj3;Tg00@nj3TTg00AQj7qTg00B5j2pTg00BWj2oTg00C1j2nTg00C]j3DTg00D7j3hTg00DVj4gTg00EHj1MTg00Egj2GTg00FPj3LTg00G9j2dTg00Gej3cTg00HEj3bTg00Hhj6aTg00IFj1eTg00Idj3fTg00JGj4ETg00K2j2`Tg00KOj6_Tg00L7j6iTg00LSj7PTg00M7j6jTg00M[j7kTg00N?j7lTg00Ncj8mTg00OGR1f0R2'<p=4%22#2#2#2p=U%22#2p=r%22#2#2#2#2#2#2#2p=8g00OeR3f1R4g00PCP2CEp=BP4g00PjR5g00QIR6P6g00QiR7P2g00RIR8FPp=?P4P5P6P6P7P2Ejp=If2R9P5P6P6P7P3P4g00RiP2CEP8FPp=3P9P5P6P6P7P4P2Fkp=9P9P5P6P6P7P4P2Flp=Rf3R8P5P6P6P7P9P4P2Gmp=6%42g00SPR:#2R;#=R<%C:#C#C#2R=#=R>'SR?,02'5%7?R@/09RA1091RB'5%78RC/Y91<C9109C':P0f4R0#7RD/<8108Df5RD,10%2;#URE#r#8#8#8#8#8#8#8#=RF'F11FD%=:RG'1'0100G%7DRH/>G/00':'@P21<H0P3f6RI,1DRJf7RK,1F/1G,0210IG%7K/>G/0I':'@X>31Q<>RL101<RM%4>101?[[RN%4<ROg00T5RPAN<>4UW9R>%4?\P^9ORQp-0RRg00TQRS#^RT%]SRUP31\39P4%[3CZRV%X3RW%W3RX1K3;R;,J3RY1K3:RZ'B,?XR[%V6R\PX1IX0R]1A3<R^%H=5O3R=93XZR_59XP\A;3Z;R`1A3FRa=;3;1A3GRb5;3Rc53XPXP5P6P6P7A3XZbAT3Yb=3XZFqRb5RXC6C61pX7R7P2P9g00U=R6g00U]R5'o1n29=D65dAh314CgR5b4b7b8X03X13W2%74R6/<2Rd104?,58119811F8/1G'0109G1>CG/09':'@[[^03^13^2RP2f8RC#4Ref9RfPCP8PKO5b3b5b61FJFRgPLPNP>PQg00V=Rh#MRi#M,G31G3i1G3h5L35L3g00V\'d=cSTRSPUPVPWPXP[P\PX1A31R[93X;99X]P\PX1IXDRh=9X_P\1B[`,?XA3X`a59XC6C6C6P7P5b4b7b8X03X13X2RX:R158B109?,5D1180RB#410BF'5[[\d^03^13^2R^:RP2Pe10@fPfPCP8PIPKO7b3b5b69bJFEaW=P2O1100HPJPF%e:R:%=ERH,S<R0,1JRJ1Q<HR@%4H1010[\MRMAN<H4VPX9ORH%40\P^9OROPLPNP>PQPSPUPVPWPXA3XZYRYP\PX1J3==3X;=9X]P\PX1B[Z,?X=9XhP\%HE9O3^9;3`R^,B[,?XA3X^a59XC6C6C6P7P5b4b7b8X03X13X2RX:R1026R615A8%49/5D11B0RB#410BF'5[[[^03^13^2R^:RP2f:RR/0?f;R?/01P?PRPDPCPfO7b3b5b6b;b<P@PMPHPOPLPNP>PQPTPUPVPWP3P`g00WH1A3:9f3a=;3^CE,?XP7P5b4b7b8X03X131124Ra1`F:11a0'15D3^03^13P2P?PRO2b3b5b6b;b<E_AD3JgP311IKRJ/1011FC/1G,0210KG%7C/>G/0K':'@X>3P@PMPHPOPLPNP>PQPTPUPVPWPXPYP\A3X^c=RXbC6P7P5b4b7b8X03X131149/1011F9/1G'0104G%79/>G/04':'@\6^03^13P2f<P?PIO3b3b5b6b;b<1FJFP2Eib?W=P2O1n200100000021100011000bDW@WAXC3XB3o"). Qed.

Lemma size_test_land : forall n, 0 <= n < 2^30 ->
  (Z.land (n + -102401) 18446744073709551615 < 18446744073709449216 <-> n < 1 \/ 102400 < n).
Proof.
ltac2:(KReplay.run1 (kr_t_Zd_fuzzwA ()) [] "h07__arithh14__ffh26__sat0h36__sat1h48__varmaph55__with64__x1h72Hah82Hnh95lemmah:1nh;1zp;1p;2p;9p;3p;4p;8p;7p;6g001ij10Tg002Nj15Tg002lj12Tg003Qj2FTg003nj21Tg004Jj2>Tg00IFj1KTg006]j2<Tg007:j2ATg006Cj2:Tg0087R0j2@Tg004ej1GTg007Zj2YTg00Woj2XTg00X[l9WTg008Pj2VTg0098j3STg009\j1RTg00:<j1QTg00:\j2PTg00<6j1OTg00<Tj1NTg00>gj26Tg00=?j2LTg00JGj4=Tg00?Jj1JTg00?hj3MTg00>Ej1ITg00Ncj8HTg00B5j2TTg00BWj2UTg00C1j2iTg00C]j3hTg00D7j3gTg00DVj4fTg00;:j1eTg00=bj2CTg00YUj4^Tg00@nj3]Tg00N?j7\Tg00[9j1[Tg00[Wj2_Tg00\5j3ZTg00Hhj6`Tg005gj2aTg00LSj7bTg00M[j7cTg00AQj7dTg00OGR1f0R2'ap=8%22#2p=?%02#0p=;%02#0#0#0#0#0#0#0p=3%02#0#0#0p=E%22#2#2#2#2#2#2#2p=9f1R3g00PjR4g00QIR5P5g00QiR6P2g00RIFbp=4g00OeR7P3g00RiP2C=p=7f2R8P4P5P5P6P3P2Fcp=BP8P4P5P5P6P3P2Fdp=D%82g00SPR9#0R:#5R;%29R<#?R=#0R>#5R?'FR@,12'>RAP7%;<#2#0#;#3R<#2#KRB,<3RC%0:#ER:#5RD,F;'A%2=#?#9#9#9#9#9#;#2#?#E#3#5,12%59R=,18RE%0<#5R</18':RF'@X;7%;:#3#3#3#3#3#3#3#5R:,AC1<:B/<=RG'1113=%GB/Y=RH/13':'@p-0RIP0g00\X1<8B/A:/1G11H8,:EP2PFPF1XIFM9WW9PBP31V;?RI111;%8?111@[[RF%8;REg00T5RGAS;?3UW7R?%8@\G^7EREg00TQRG#RR:%QGRG1P73R0%O7RJ%N7RKP4P5P5P6P71671RLg00PCRM1L79R9C=,4K167;%J>5M7R>,79,4K5BKR;%I5P;GH1TK6R;P2P8g00U=RNg00U]RO'U1i28=hNOdAg713CfROb1b4b5X67%83113@'>\A^67P2f4RAf3O2b0b2b3PIPFP?PEP:PG%e7R3PJ1C7>167BR>'7,4K17>L,4K5BKP;POb1b4b5%G@/1B11B1'>P2b0b2b3C^PIPFP?PEP:PGP0PJPKP4P5P5P6167=R6,79,4KR51C7>=]76/79,4K5DK167</79,4K9DK5F\P;POb1b4b5X67112=R=11H2':11<2,:='@^67P2PAO1b0b2b3O2%[D,_CPIPFP?PEP:PGP3PJP7PLPM167DC=,4KP;POb1b4b5%8DP2b0b2b39ZCDE`W8X:7o"). Qed.

Definition fzd_frame (m : mem) (sp : Z) (j0 vc vl ra : word) : Prop :=
  rw_cells bsegs m (sp + -32) [C8 j0; C8 vc; C8 vl; C8 ra].

Lemma rw_CB8_to_C8 : forall (m : mem) a j cs, rw_cells bsegs m a (CB 8 j :: cs) -> exists v : word, rw_cells bsegs m a (C8 v :: cs).
Proof.
ltac2:(KReplay.run1 (kr_t_Zd_fuzzwA ()) [] "p'0h01vh12H0h21zh32_Hh41Eh51Hh61Lh71Wh83_H0h91ah:2csh;1eh<1jh=1lh>1mi001xp;1p;2p;4p;3p;6p;7p100]Ip4p7210g00HhR0p4p710p8g001ij17Tg00?Jj1HTg00^5j1FTg00^Xj1PTg00:<j1KTg00EHj11Tg00_:j28Tg00`Uj4DTg00b2j1;Tg00cQj1=Tg00d1j4:Tg00eIj1JTg00fdR1j26Tg00g>j19Tg00h[j13Tg00j;j4CTg00kVj1ITg00m2j2TTg005gj2ATg002Nj1ETg003Qj2STg003nj2BTg004JR2j25Tg00nRj2<Tg00o8j1>Tg00C]j34Tg010Nj4RTg010ij3@Tg00BWj2OTP0j6NTg011Fj7MTg012ij4LTg00Gej3?Tg013Cj4QTg014_R0f3R3f2R4g016:R5f1R6f0R73?CQp=21846=?57p=0A?567p=Gg00SP#7R8#7#7R9#7#7#7R:#HR;#FR<%H9#FR9#P[g00OeR=%K9R>%K5P3P4g00V=#1#1#1#1#1#1#1#1R5/86P7C2P7f4R?P31854P6C2P2P0f5R@P?A0534R4CDP0P@P?%;4#=C:f7R4f6RA%J7RBP?C2X0<,6<P7P0P4PAA05@?CDP2A05A@RC#9P0f8RDP4%3CCCP0f9RCPDA054A#;#=C:f;RAf:REPBPDC2X0<,6<[P7A05D4#9P2185C#I%9DP0f<RDPAA05EC#3CCP0f=RCPD185AR4/GE#;#=C:f?REf>RFPBPDC2X0<,6<[[P7%I4%9AP0PEPFA05CD#3CCP0f@R0PEA05FC#;#=C:1TE3g00OGRE/A7%E8%E:'SR:,B7'5R81<;7#>RF=4>0'5X2=,6=P1P=fAR194>F,58X2=fDR0fCRCPBP1C2X0<,6<P7A4>FC,58P21AE61B6:'51<;6#>=4>0fHR0fGR2PBfEC2X0<,6<P71AE31B3:'51<;?#>=4>2P<fKfJR?PBP0C2X0<1<;@R@P?fIR?A0502R5%J@/G2R;fFg00T5%92g017UPACRP>P0%30RA9@97A@9?A54>X=>%329@90,O>%>@P7EN%3;%3554>eFMCLW4W3P6P7O2n2001000000121000000W1X2=P6P7O2n2001000000121100000b;W8W3W7W6P6P7O2n2001000000121000000W1P6P7O2n2001000000121000000W1P6P7O2n2001000000121000000b1W5W:W<W9W>o"). Qed.

Lemma fzd_pro_walk : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (D n lo : Z),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 -> 0 <= n < 2^26 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (j0 : word) m',
      munch [(sp + -32, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ (((n < 1 \/ ZD_MAX < n) /\ exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
             ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc None m' (seg_rom bsegs)
             /\ a0' = wz 0 /\ stk bsegs m' lo sp)
          \/ (1 <= n <= ZD_MAX /\ exists t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
             ms' = MS (mkR ra (wz (sp + -32)) gp tp t0' t1' t2' s0 s1 (wz D) (wz n) (wz SHB) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (wz 0x8597c) fc None m' (seg_rom bsegs)
             /\ a2' = wz SHB /\ (exists j1, fzd_frame m' sp j0 j1 (wz 0) ra) /\ stk bsegs m' lo (sp + -32))))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_fuzz) fc None m (seg_rom bsegs)).
Proof.
  intros sp ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D n lo
    ST HSEG HLO H16 HSP HN CC MI.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold SEGTOP_A in HSEG.
  pose proof (munch_refl [(sp + -32, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 32%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 32 _ [] [8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  unfold e_fuzz.
  xsteps_to 0x85978.
  zstep. if_cases KN; zify_cond KN.
  -
    pose proof (proj1 (size_test_land n ltac:(lia)) KN) as KR.
    xsteps_to 0x859d8. lstep. lstep. release_frame FR ST sp. lstep.
    apply evt_done. exists (wz 0). eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    left. split; [unfold ZD_MAX; lia|]. do 15 eexists. split; [reflexivity|]. split; [reflexivity| exact ST].
  -
    assert (KR : 1 <= n <= 102400).
    { pose proof (proj2 (size_test_land n ltac:(lia))) as SZ.
      destruct (Z.lt_ge_cases n 1) as [Hl|Hl]; [specialize (SZ (or_introl Hl)); lia|].
      destruct (Z.lt_ge_cases 102400 n) as [Hh|Hh]; [specialize (SZ (or_intror Hh)); lia| lia]. }
    pose proof FR as FRc. destruct FRc as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (L0 & L1 & _).
    destruct (le8_of_bytes _ L0) as (z0 & _ & E0). destruct (le8_of_bytes _ L1) as (z1 & _ & E1).
    apply evt_done. exists (wz z0). eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    right. split; [unfold ZD_MAX; lia|]. do 13 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [| exact ST].
    exists (wz z1). unfold fzd_frame.
    eapply rw_cells_recast; [exact FR | cbn; tauto | cbn [cells_bytes cbytes]; rewrite E0, E1; reflexivity].
Qed.

Lemma fzd_stat_walk : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (D n lo : Z) (v1 v2 : word),
  stk bsegs m lo (sp + -32) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 -> 0 <= n < 2^26 -> 0 < D < 2^47 ->
  rw_cells bsegs m ZDH_DATA [C8 v1] -> rw_cells bsegs m ZDH_DATALEN [C8 v2] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists m' a3',
      ms' = MS (mkR ra (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) (wz SHB) a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz 0x8598c) fc None m' (seg_rom bsegs)
      /\ munch [(ZDH_DATA, ZDH_DATA + 8); (ZDH_DATALEN, ZDH_DATALEN + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' ZDH_DATA [C8 (wz D)] /\ rw_cells bsegs m' ZDH_DATALEN [C8 (wz n)]
      /\ stk bsegs m' lo (sp + -32))
    (MS (mkR ra (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) (wz SHB) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x8597c) fc None m (seg_rom bsegs)).
Proof.
  intros until v2. intros ST SL LS SM SH NR DR C1 C2 MI.
  pose proof (munch_refl [(ZDH_DATA, ZDH_DATA + 8); (ZDH_DATALEN, ZDH_DATALEN + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  unfold ZDH_DATA, ZDH_DATALEN in *.
  lstep. lstep. lstep. lstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

Lemma fzd_shad_walk : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (D n : Z) (b : byte),
  0 < D < 2^47 -> ro_cells bsegs m (shad D) [C1 b] -> sh_ok b D -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a2' a3',
      ms' = MS (mkR ra (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz 0x859a0) fc None m (seg_rom bsegs))
    (MS (mkR ra (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) (wz SHB) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x8598c) fc None m (seg_rom bsegs)).
Proof.
  intros until b. intros DR SB OK MI.
  apply ro_cells_bytes_at in SB. cbn [cells_bytes cbytes app] in SB.
  assert (EUD : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK as [?H|?H]; lia).
  pose proof (u8ro_read bsegs _ _ [b] 0 b (Z_to_bv 64 (Z.shiftr D 3 + SHB)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia)) as RS.
  clear SB. unfold SHB in *.
  lstep. if_cases KD; zify_cond KD; rewrite ?EUD in KD; [exfalso; lia|].
  lstep. lstep. lstep. rewrite (sxb_small _) by lia.
  lstep. if_cases KB; zify_cond KB.
  - destruct OK as [G0 | [G1 G2]]; [exfalso; lia|].
    lstep. rewrite land7 by lia. lstep. ifT_s.
    apply evt_done. do 2 eexists. reflexivity.
  - apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma fzd_dict_walk : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (D n p lo : Z) (v3 : word),
  stk bsegs m lo (sp + -32) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 -> 1 <= n <= ZD_MAX ->
  0 < D -> D + n < 2^47 -> 0 <= p < 256 ->
  rw_cells bsegs m ZDH_DICTLEN [C8 v3] -> bytes_at bsegs m D [Z_to_bv 8 p] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists m' a0' a2' a3',
      ms' = MS (mkR (wz 0x859c0) (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 a0' (wz (sp + -24 + 8)) a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz e_test_dict_deflate) fc None m' (seg_rom bsegs)
      /\ a0' = wz (sp + -24)
      /\ munch [(ZDH_DICTLEN, ZDH_DICTLEN + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' ZDH_DICTLEN [C8 (wz (dictlen p n))]
      /\ stk bsegs m' lo (sp + -32))
    (MS (mkR ra (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x859a0) fc None m (seg_rom bsegs)).
Proof.
  intros until v3. intros ST SL LS SM SH NR DP DH PR C3 BY MI.
  pose proof (munch_refl [(ZDH_DICTLEN, ZDH_DICTLEN + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  unfold ZDH_DICTLEN, dictlen, ZD_MAX, e_test_dict_deflate in *.
  assert (EUD : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
  assert (EUN : bv_unsigned (wz n) = n) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz p) = p) by (apply unsigned_lit; lia).
  pose proof (u8ro_read bsegs m _ _ 0 (Z_to_bv 8 p) (wa (D + 0)) BY eq_refl ltac:(lia) eq_refl) as R0.
  assert (ZX : bv_unsigned (Z_to_bv 8 p) = p) by (rewrite Z_to_bv_unsigned, bv_wrap8_mod; apply Z.mod_small; lia).
  lstep. (first [rewrite ZX | unfold zxb; rewrite ZX | idtac]). try (unfold zxb; rewrite ZX); try rewrite ZX.
  lstep.
  destruct (Z.ltb_spec n p) as [LT|LT].
  - if_true.
    lstep. lstep. lstep. lstep. lstep.
    apply evt_done. do 4 eexists. split; [reflexivity|]. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [|eassumption].
    replace (n <? p) with true by (symmetry; apply Z.ltb_lt; lia). eassumption.
  - if_false.
    lstep. lstep. lstep. lstep. lstep. lstep.
    apply evt_done. do 4 eexists. split; [reflexivity|]. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [|eassumption].
    replace (n <? p) with false by (symmetry; apply Z.ltb_ge; lia). eassumption.
Qed.

Lemma fzd_mid_walk : forall (sp : Z) (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (C cl : Z),
  0x7fff7f800000 <= sp < 2^47 -> rw_cells bsegs m (sp + -32 + 8) [C8 (wz C); C8 (wz cl)] -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (mkR (wz 0x859cc) (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 (wz C) (wz cl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz e_test_dict_inflate) fc None m (seg_rom bsegs))
    (MS (mkR (wz 0x859c0) (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x859c0) fc None m (seg_rom bsegs)).
Proof.
  intros until cl. intros SPR CL MI.
  replace (sp + -32 + 8) with (sp + -24) in CL by lia.
  unfold e_test_dict_inflate.
  assert (EUS : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  lstep. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma fzd_free_walk : forall (sp : Z) (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (C cl : Z),
  0x7fff7f800000 <= sp < 2^47 -> rw_cells bsegs m (sp + -32 + 8) [C8 (wz C); C8 (wz cl)] -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (mkR (wz 0x859d4) (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz e_free) fc None m (seg_rom bsegs))
    (MS (mkR (wz 0x859cc) (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x859cc) fc None m (seg_rom bsegs)).
Proof.
  intros until cl. intros SPR CL MI.
  replace (sp + -32 + 8) with (sp + -24) in CL by lia.
  unfold e_free.
  assert (EUS : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma fzd_ret_walk : forall (sp : Z) (x1 gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (j0 vc vl ra : word) F fc (m : mem) (lo : Z),
  stk bsegs m lo (sp + -32) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  fzd_frame m sp j0 vc vl ra -> mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom bsegs)
                       /\ stk bsegs m lo sp)
    (MS (mkR x1 (wz (sp + -32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x859d4) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST SL LS SM SH FR MI.
  unfold fzd_frame in FR. unfold SEGTOP_A in SL.
  assert (EUS : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  lstep. lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. split; [reflexivity | exact ST].
Qed.

