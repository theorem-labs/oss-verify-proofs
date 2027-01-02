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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApi ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit Zd_needsA Zd_h_ifaceA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KRzUD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require SymB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import SymAddrB.
Ltac2 kr_t_Zd_h_dwalkA () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC35stdpp7tactics<f_equal_helpC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_constsC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8entry_stI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes3nat02K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA9td_savedDI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewK47Corelib4Init9Datatypes6option02I47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_carveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacArw_cells_split_CBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac;mk_CB_cellsC47Corelib4Init9Datatypes3appC56Stdlib6ZArith6BinInt1Z7compareC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit6zal_exC56Stdlib6ZArith6BinInt1Z3mulC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC45stdpp9bitvector;definitions6bv_addC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFastAsf_store8_direct0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_ub_of_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zsep_storeI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast=munch_write_nC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiK4ELinuxProcessSemantics5Riscv5Instr5instr08C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4sx32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@sext_extract_le4K4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic6eq_symK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC47Corelib5Lists7ListDef6firstnK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit8land_m32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_evt_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega7EnvRing5PExpr03C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K4ELinuxProcessSemantics5Riscv5Instr5instr07C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memK4ELinuxProcessSemantics5Riscv3Sem4core01C47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4ztgtK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@ro_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_store8_directC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@ro_cells_read_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutOg_shadow_memory_dynamic_addressC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout@g_GOT_detect_uarC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutOg_detect_stack_use_after_returnI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00K46Stdlib9micromega=RingMicromega3Op201K4ELinuxProcessSemantics5Riscv5Instr5aluop01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1N01K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutHg_GOT_shadow_offset_cellC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA5E_SM2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceACe_test_dict_deflateI47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes:comparison00C4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init5Logic5False00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;ret_pc_evenK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell04C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState:interp_effC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;lift_resultC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState8step_genC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z7eqb_neqC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_luiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5b_luiK4ELinuxProcessSemantics5Riscv5Instr5instr01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_addiwC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_cb_splitC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_1'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit7le1_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_store_goalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cb_splitK4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K47Corelib4Init9Datatypes:comparison02K4ELinuxProcessSemantics5Riscv5Instr5aluop07c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA7tdd_sh0c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA6zrangeC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00K47Corelib4Init5Logic2or01C56Stdlib6ZArith6BinInt1Z4succC56Stdlib6ZArith4Znat5Nat2Z8inj_succK47Corelib4Init5Logic2or02C47Corelib4Init9Datatypes7nat_indC46Stdlib5Lists4List2InC46Stdlib5Lists4List7forallbC46Stdlib5Lists4List>forallb_forallc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA9zrange_inC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z6eqb_eqC45stdpp9bitvector;definitions5bv_eqI4ELinuxProcessSemantics5Riscv7Prelude4tree00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5ZApiD6dstratC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5ZApiD:dwbits_argC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5ZApiD:dlevel_argC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface4wintC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5ZApiD4dmemC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_mulC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5m_mulK4ELinuxProcessSemantics5Riscv5Instr5instr0BC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_slliC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_slliC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_subwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6w_subwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_sltiuC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9alu_sltiuC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_subC56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec4v_orC56Stdlib6ZArith6BinInt1Z3lorC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6alu_orc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA9tnode_eq3c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA>word_fun_eq256C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec6evt_eqC4ELinuxProcessSemantics5Riscv3Sem7mul_divC45stdpp9bitvector;definitions8bv_swrapK4ELinuxProcessSemantics5Riscv5Instr5instr0=K4ELinuxProcessSemantics5Riscv5Instr5mulop01K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop02K4ELinuxProcessSemantics5Riscv5Instr5aluop05K4ELinuxProcessSemantics5Riscv5Instr5aluop09C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow5sh_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z9mod_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec<bv_wrap8_modC45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacFbytes_at_write_other_sK46Stdlib9micromega5Tauto8GFormula01C47Corelib4Init5Logic9False_indK46Stdlib9micromega5Tauto8GFormula02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3sxbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAsext_extract_byteC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr9u8ro_readC46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3zxbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAzext_extract_bytec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA<param_blockAC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltsC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltK46Stdlib9micromega7EnvRing5PExpr06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<R_isPoisoned<signed_lit64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<R_isPoisoned9sxb_smallK46Stdlib9micromega5Tauto8GFormula0:C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA8ZDH_DATAK46Stdlib9micromega5Tauto4kind02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond03c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA4XB27C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=e_asan_memsetC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs=swrap32_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA=land255_smallc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA:wint_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface:A_ZVERSIONC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface9ZS_SIZEOFC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA?e_deflateInit2_C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@rw_cells_read_atc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA:sx32_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA;ZDH_DICTLENC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec4ZApi4Z_OKC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceAFe_deflateSetDictionaryC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA;ZDH_DATALENc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_dwalkA4XB22C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA>e_deflateBoundC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_needsA8e_callocC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface6zs_pubK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac9store_ctxK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wdesc01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac6wds_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>munch_write_wdC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_4'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface6ZS_PUBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA:ZDH_DICTIDI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wdesc00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface9e_deflateC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec4ZApi<Z_STREAM_ENDC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface<e_deflateEndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs<stderr_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:GOT_STDERRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:STDERR_VARC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;STDERR_FILEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8e_fwriteC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_needsA;ZDH_FMT_ERRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9e_fprintfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4znotC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6ret_stC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andK4ELinuxProcessSemantics5Riscv5Instr5instr04C4ELinuxProcessSemantics5Riscv3Sem2w1".
Ltac2 kr_run_b3 tab secs s :=
  KRzUD.run_rw [(constr:(817724%Z), constr:(820280%Z)); (constr:(817724%positive), constr:(820280%positive)); (constr:(817724%N), constr:(820280%N)); (constr:(573896%Z), constr:(574100%Z)); (constr:(573896%positive), constr:(574100%positive)); (constr:(573896%N), constr:(574100%N)); (constr:(6269684%Z), constr:(6271224%Z)); (constr:(6269684%positive), constr:(6271224%positive)); (constr:(6269684%N), constr:(6271224%N)); (constr:(2147548405%Z), constr:(2147548745%Z)); (constr:(2147548405%positive), constr:(2147548745%positive)); (constr:(2147548405%N), constr:(2147548745%N)); (constr:(781908%Z), constr:(782040%Z)); (constr:(781908%positive), constr:(782040%positive)); (constr:(781908%N), constr:(782040%N)); (constr:(784632%Z), constr:(782044%Z)); (constr:(784632%positive), constr:(782044%positive)); (constr:(784632%N), constr:(782044%N))] tab secs s.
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
Ltac xs := ls; fold_sx32; fold_closed_in_goal; try (first [if_true | if_false]).
Ltac xs_to p := repeat (tryif at_pc p then fail else xs).
Ltac xs_tdd o := let p := eval vm_compute in (SymB.s_test_dict_deflate + o) in xs_to p.
Ltac xs_tddE o tac := let p := eval vm_compute in (SymB.s_test_dict_deflate + o) in
  repeat (tryif at_pc p then fail else (xs; try tac)).

Local Notation wz := (Z_to_bv 64).

Definition XB27 : Z := symaddr (SymB.s_test_dict_deflate + 0x168 + 0x576000).
Definition XB22 : Z := symaddr (SymB.s_test_dict_deflate + 0x26c + 0x576000).

Definition E_SM2 : Z := 0x414b8.

Definition td_savedD (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition tdd_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

Lemma tdd_wA0 : forall (usp lo PC : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 160 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> 0 <= PC < 2^63 ->
  client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (j1 j2 j3 j4 j5 j6 : list byte),
      ms = entry_st (wz 0x84f08) (wz (usp + -160)) gp tp t0 t1 t2 (wz usp) (wz (usp + -160))
             (wz 192) a1' a2' a3 a4 a5 a6 a7 (wz SHB) (wz (PC + 8)) (wz PC) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc E_SM2 m1
      /\ munch [(usp - 160, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -160)
      /\ rw_cells bsegs m1 (usp + -160) (C8 (wz 0) :: CB 8 j1 :: CB 8 j2 :: CB 8 j3 :: CB 8 j4 :: CB 8 j5 :: CB 8 j6
                                          :: td_savedD s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz PC) (wz (PC + 8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_test_dict_deflate m).
Proof.
  intros until m. intros ST LO LOS SPH S32 PCR CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_test_dict_deflate, E_SM2, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address,
    g_GOT_detect_uar, g_detect_stack_use_after_return, td_savedD in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 160, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 160%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 160 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 8 lstep. do 7 lstep.
  lstep.
  lstep. rewrite (land_m32 (usp + -160)) by lia. replace (32 * ((usp + -160) / 32)) with (usp + -160) by (Z.div_mod_to_equations; lia).
  do 10 lstep. if_false.
  lstep. lstep.
  apply evt_done. do 9 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma tdd_wA16 : forall (usp lo PC : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 176 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> 0 <= PC < 2^63 ->
  client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (g0 g1 j2 j3 j4 j5 j6 j7 : list byte),
      ms = entry_st (wz 0x84f08) (wz (usp + -176)) gp tp t0 t1 t2 (wz usp) (wz (usp + -176))
             (wz 192) a1' a2' a3 a4 a5 a6 a7 (wz SHB) (wz (PC + 8)) (wz PC) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc E_SM2 m1
      /\ munch [(usp - 176, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -176)
      /\ rw_cells bsegs m1 (usp + -176) (CB 8 g0 :: CB 8 g1 :: C8 (wz 0) :: CB 8 j2 :: CB 8 j3 :: CB 8 j4 :: CB 8 j5 :: CB 8 j6 :: CB 8 j7
                                          :: td_savedD s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz PC) (wz (PC + 8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_test_dict_deflate m).
Proof.
  intros until m. intros ST LO LOS SPH S32 PCR CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_test_dict_deflate, E_SM2, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address,
    g_GOT_detect_uar, g_detect_stack_use_after_return, td_savedD in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 8 lstep. do 7 lstep.
  lstep.
  lstep. rewrite (land_m32 (usp + -160)) by lia. replace (32 * ((usp + -160) / 32)) with (usp + -176) by (Z.div_mod_to_equations; lia).
  do 10 lstep. if_false.
  lstep. lstep.
  apply evt_done. do 11 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma tdd_wB : forall (usp spa Fr PC : Z) (jh js jsl : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x61d000 <= Fr -> Fr mod 64 = 0 -> (Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 256 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 256 <= spa -> 0 <= PC < 2^63 ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (shad Fr) [CB 24 js] -> rw_cells bsegs m (spa + 24) [CB 8 jsl] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (h0 h1 h2 a0' a1' a2' a3' : word),
      ms = MS (mkR (wz 0x84f08) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0' a1' a2' a3' a4 a5 a6 a7
                   (wz SHB) (wz (PC + 8)) (wz PC) s5 s6 s7 (wz (shad Fr)) (wz Fr) s10 s11 t3 t4 t5 t6) F (wz 0x84ffc) fc None m' (seg_rom bsegs)
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 24); (spa + 24, spa + 32)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 h0; C8 h1; C8 h2] /\ rw_cells bsegs m' (shad Fr) tdd_sh0 /\ rw_cells bsegs m' (spa + 24) [C8 (wz Fr)])
    (MS (mkR (wz 0x84f08) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (PC + 8)) (wz PC) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz 0x84f08)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS PCR HDR SHF SLOT MI.
  unfold tdd_sh0 in *. unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 24); (spa + 24, spa + 32)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  ret_pc_lits.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 24 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 24 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : SEGTOP_A <= Fr / 8 + 2147450880) by (unfold SEGTOP_A in *; Z.div_mod_to_equations; lia). unfold SEGTOP_A in SEPD.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  xs_tddE 0xd0 ltac:(rewrite E3). xs_tddE 0x110 ltac:(rewrite E3). xs_tddE 0x140 ltac:(rewrite E3). xs_tddE 0x168 ltac:(rewrite E3).
  apply evt_done. do 8 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450904) with (Fr / 8 + 2147450880 + 24) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; assumption.
Qed.

Fixpoint zrange (i : Z) (k : nat) : list Z := match k with O => [] | S k' => i :: zrange (i + 1) k' end.
Lemma zrange_in : forall k i q, i <= q < i + Z.of_nat k -> In q (zrange i k).
Proof.
ltac2:(kr_run_b3 (kr_t_Zd_h_dwalkA ()) [] "p'0h01Hh14__x1h24__x2h31ih41kh51qh61xh77__arithh84__ffh94__p1h:8__varmaph;5__with<4__x3h=2H0h>2IHh?2NEh@4cstrhA1ei001ehB1mhC1ni011nhD1si021shE1yhF1zp;2p;1p;4p;<p;6p;3p;7p;Bp;8g005?j21Tg00`jR0j13Tg04PXj26Tg00>mR1j22Tg0068R2j2;Tg00E>j2DTg00aJj1CTg00\Gj24Tg02UUj4LTg02WCl<mTg01LPj6kTg01KCj4fTg009=j1[Tg00=oj1YTg00WTj2FTg00X2j1WTg02R`j4HTg00XPj1TTg00Xnj1OTg00YYj2>Tg001Wj1NTg02S>j4<Tg00[Bj2BTg02Whj39Tg00Gkj1KTg02iVj6MTg00[ej2PTg00\aj2QTg00HMj3ETg00]Mj3RTg00]lj4STg00AHj1:Tg04R7j2lTg00Hgj1ATg04RWR3j2jTg004Dj1iTg00W4j3GTg04S7j3eTg0019j7bTg04SQj1\Tg04Soj1ZTg02@Ej6]Tg01M9j1^Tg01fAj6_Tg003=j1`Tg04TSj3aTg04Tmj4XTg04UNj3cTg02V8l<dTg02V]lBVTg02Sij7gTg02TMj7hTg02U1j8UTf3R4f2R5f1R6f0R7'2';'Dp=0g037=R8?c67p=5g03CVR9P8P8P8P0P0P4P5P6g03HeR0g037[R:P7M<dp=JP8P8P8P8P8P8P1P7P6P5P1P4f4R1f5R;f6R<f7R=f8R>f9R?MBVp=IP6g03@LR@g03@kRAPAg03AKRBP7g03AkFgp=8P8P6g03?eP7C<p==P5P@PAPAPBP6P7Fhp=?P4P@PAPAPBP5P6P7GUp=@AE867p=71167RCP7P6%35C01654,56[^58^38RDX49PCP7P6%30REC01156RF125ERG,;6RH'DPFP6P5P:C0RIPFPHPFP7X68RHP:O1RJ,25RK,;6%CFP8P8P2PHP21;67#CXE8X68P6P61486PGPKPHPHPHP8P8g03C21267CL,48XB8XC8P5P51485PEPJPHPH%37,48X69148:CJM:IM<mEkP7CfPIp-0RIg03QPRH#[RJ%YHRHP81F85REP6%W8CH%T8RK%O8RGP8g03JBR2,>8RFg03BKRL%N2,>8RMC<,8GRN1B8:998F,=M,8G5?G%KAROPGP@PAPAPBP1EMC@1PGBRPP7P5g03EHRQg03IbRR'41Q75=EQRdAR8:6CSRRb8b:b;X18X28W91176P6P7P:C0P4[^18^28^9IP71610,54P4P1P6O4b7b=W0X58X38PCP7P6%:4#3C01l561756RC%AC'jP31745R3%A3%i2R3,21/6<9G81,54P71714RCP8P1117;P;P7%:>#3C01263/6?9G86,5<]0X381111P1P1%:=#3R?C017;;12;3R0/6>,5;148;3eW0P;P7P4FbWAP7O1%AC17;1160=,51P<P0P1P8P?11<;P;P<P7C0XF8P4%3=#\R<%Z=E]11;1P1P;P<C0%^>%3>,1:PJPHP8PEP61F84CHPKPGPGP@PAPAPBP8PFg03D5PMC<,8GE_POPG%`2,>8R21B83RB598998F,=M,8G9?GNPOP8A98FBRBPLPMC<,8GA98B2,=M,8G5?GC@C@PPPRb8b:b;X18X28X<81776g03T3[1165P5P61243C01253R3/14P4P3P1C0[[^18^28^<8P7f:#3P=P>P4P5O5b7b@b0O33aW?P7O1n200110200021010011101bD%:1,65,56eW0X58X38X>DX49P7CXX49o"). Qed.
Lemma word_fun_eq256 : forall (L R : Z -> word),
  forallb (fun i => bv_eqb (L i) (R i)) (zrange 0 256) = true -> forall q, 0 <= q < 256 -> L q = R q.
Proof.
ltac2:(kr_run_b3 (kr_t_Zd_h_dwalkA ()) [] "h01ih11xh21mh31nh41Eh54__x1h61Hh72H0h82Hqh91Lh:1Rh;7__arithh<4__ffh=8__varmaph>5__with?1qh@1yp;1p;3p;2p;4p;<p;6p;8p;Bp;7g001Wj12Tg002<j1gTg002Zj1PTg02<7j37Tg04PXj2[Tg04Uej3<Tg005?j2ATg004Dj1GTg0068R0j28Tg00E>R1j2>Tg04UNj3DTg04VAj3fTg00`jR2j1CTg00>mR3j2=Tg00\Gj24Tg01Kjj3YTg00aJj1XTg02UUj4WTg02WCl<OTg01LPj6NTg009=j1MTg00=oj1LTg00WTj2KTg00XPj1ITg00Xnj1HTg00[Bj2@Tg00YYj2JTg02S>j4:Tg00Gkj1FTg02Whj3ETg02U1j8QTg00[ej2RTg00\aj2STg00]Mj3TTg00]lj4eTg00ahj4dTg04Vdj4cTg04XFj6]Tg02?hj2BTg04Xaj2\Tg00`@j26Tg00HMj39Tg04YAj3ZTg03h4j4^Tg00AHj10Tg02V8l<_Tg02V]lB`Tg02Sij7aTg02TMj7bTf0R4#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=3g03EHR5g03IbR6794p=1g03CVR7g037=R8P8P8P2P2f5R2f4R9f3R:f2R;f1R<P4M<_p=VP8P8P8P8P8P8P3f7R=f6R>P2P3P9g037[R3P3P:P;P<P4MB`p=UP<g03@LR?g03@kR@P@g03AKRAP4g03AkFap=;P;P?P@P@PAP<P4Fbp=?A98<4p=5g03JBRB#2#2#2#2#2#2RC#gRD#PRE\8RFP;P4O1P<P4O157DX08g03He#3#3#3#3#3#3#3#3RG,[3RH5<8#11A34%2C#2#GRC,84'>RIP2P4O1RJP9P4O157DX08RK=<8H#1AD84HRLf8RMP4O1P=P4O1RN57DX08P<O1#1[^18[P>P4O1RO97DNX08P<O1#1\L^18A7DOJX08=<8H#1[Af8KHP;P<PGP3P<1A3<RH%CGRO,=3RJ,8<RL'>RN1=3CRP,8<RQ,>HRRPHPLPHPQp-0/4H9YHHP8P8P0P4X18RHP018<4#XX@8X18P<P<148<PJPPPHPHPHP8P8g03C21=<4CW,48X28X381483POPCPHPH%C4,48X17PGPC148CEVGUM<OENg03QPRG#M%LG1K8<%I8%H8RGP?P@P@PAP81@83R?g03BK1J8BRBC:,;GR7P8PBg03?eRH1@8CRCC:,;G5?G%F@P8PBPHAE8?CC:,;G9?G7GQ1RGAP4P;14561S4;#1dAT83<Ceb<b=b>X58PR\I^58P4P;P<O2b;CdPNeCcE]PKP<O1#1P11B<4#115;<[R115<41B;<#1RK[15:;\K1\<4P<n2001000000120000000X28X38P1^28^38P4P>P:O1,6DR1P2P:O1,6DR:P<O3151:P=P9O1R:P>P9O1R959EPMP2O1RM,6DP=P2O1R2,6D'5[16D:16D9'5A9EM2[AZD:9P4C^b4b7b4W8X?8W6X:FW9o"). Qed.
Lemma tnode_eq3 : forall {A} (l l' r r' : tree A) (o o' : option A), l = l' -> o = o' -> r = r' -> TNode l o r = TNode l' o' r'.
Proof.
ltac2:(kr_run_b3 (kr_t_Zd_h_dwalkA ()) [] "h01lh11oh21rh31Ah42l'h52o'h62r'p;1p;3p;4p;2p;6p200R0g0019R1p4p710p8g04Yej10Tg003bj13Tg00HMj31Tg00o3j42Tg00\Gj25TP1j64Tf0R1#0f1R2#0f2R3#0f3R4#0f4R5#3f5R6#3f6R7#0?165f7R8#3?132f8R9#0?165f9R:#0R;P8f:R<#0R=P<P1P6P8C2P<P9P5P7C2R>31X0;%3:R?P4P<P9P1P8C2=1=>X1?P;P6P<P9P5P1C2=1=>X2;P:P8P4P6C2,5;P7P1E4P5P2E4P9P3E4UUUW5W1W6W2W4W0X30o"). Qed.
Ltac trie_eq :=
  lazymatch goal with
  | |- TNode _ _ _ = TNode _ _ _ => apply tnode_eq3; trie_eq
  | |- TEmpty = TEmpty => reflexivity
  | |- @None _ = @None _ => reflexivity
  | |- Some _ = Some _ => first [reflexivity | apply f_equal]
  | |- _ => idtac
  end.

Lemma param_blockA : forall (p : Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (Q : machine_state -> Prop),
  0 <= p < 256 ->
  (forall x10' x11' x13' x14' x15' : word,
     evt bsegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10' x11' (wz 11) x13' x14' x15' x16 x17
                          (wz (dstrat p)) x19 x20 x21 (wz (dwbits_arg p)) (wint (dlevel_arg p)) x24 x25 (wz (dmem p)) x27 x28 x29 x30 x31)
                     F (wz 0x850a8) fc None m (seg_rom bsegs))) ->
  evt bsegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (wz 0x8502c) fc None m (seg_rom bsegs)).
Proof.
  intros until Q. intros PR K.
  assert (EUP : bv_unsigned (wz p) = p) by (apply unsigned_lit; lia).
  xs_tdd 0x214.
  lazymatch goal with |- evt _ _ (MS ?r ?F' ?pc ?fc' ?rv ?mm ?ro) =>
    refine (eq_rect _ (fun r0 => evt bsegs Q (MS r0 F' pc fc' rv mm ro)) (K _ _ _ _ _) r _) end.
  unfold mkR. trie_eq.
  all: try reflexivity.
  all: clear - PR; revert p PR; apply word_fun_eq256; vm_compute; reflexivity.
Qed.

Section Mid.
Variables (usp spa Fr PC : Z) (gp tp : word).
Hypothesis F0 : 0x61d000 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 256 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 0 <= usp < 2^63.
Hypothesis SEPS : Fr + 256 <= spa.
Hypothesis PCR : spa + 160 <= PC /\ PC + 16 <= 2^47.

Notation TDST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m :=
  (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
           s2v (wz (PC + 8)) (wz SHB) (wz (Fr + 32)) s6v s7v (wz (shad Fr)) (wz Fr) s4v (wz XB27) t3 t4 t5 t6) F pc fc None m (seg_rom bsegs)).

Lemma tdd_wC : forall (D p : Z) (b : byte) (jsl jpc : list byte)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < D -> D + 1 <= spa -> 0 <= p < 256 ->
  rw_cells bsegs m ZDH_DATA [C8 (wz D)] -> ro_cells bsegs m (shad D) [C1 b] -> sh_ok b D -> bytes_at bsegs m D [Z_to_bv 8 p] ->
  rw_cells bsegs m (spa + 48) [CB 8 jsl] -> rw_cells bsegs m (spa + 16) [CB 8 jpc] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a3' a4' a5' : word),
      ms = TDST (wz e_asan_memset) (wz 0x850b8) t0 t1 t2 (wz (Fr + 96)) (wz 0) (wz 24) a3' a4' a5' a6 a7
             (wz (dstrat p)) (wz (dmem p)) (wz (dwbits_arg p)) (wint (dlevel_arg p)) t3 t4 t5 t6 F fc m'
      /\ munch [(spa + 16, spa + 24); (spa + 48, spa + 56)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (spa + 48) [C8 (wz Fr)] /\ rw_cells bsegs m' (spa + 16) [C8 (wz PC)])
    (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
             (wz SHB) (wz (PC + 8)) (wz PC) s5 s6 s7 (wz (shad Fr)) (wz Fr) s10 s11 t3 t4 t5 t6) F (wz 0x84ffc) fc None m (seg_rom bsegs)).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. intros DR DS PR CD SB OK BY SL48 SL16 MI.
  unfold ZDH_DATA, XB27, e_asan_memset in *.
  pose proof (munch_refl [(spa + 16, spa + 24); (spa + 48, spa + 56)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUD : bv_unsigned (wz D) = D) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK as [?H|?H]; lia).
  assert (ED3 : D ≫ 3 = D / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SB. rewrite <- ED3 in SB.
  assert (ZX : bv_unsigned (Z_to_bv 8 p) = p) by (rewrite Z_to_bv_unsigned, bv_wrap8_mod; apply Z.mod_small; lia).
  assert (BYc : ro_cells bsegs m D [C1 (Z_to_bv 8 p)]) by (split; [cbn; repeat split; reflexivity | exact BY]).
  clear BY. unfold SHB in *.
  zhide.
  lstep. lstep. ls. lstep. if_cases KD; zify_cond KD; rewrite ?EUD in KD; [exfalso; lia|].
  ls. lstep. lstep. lstep. lstep. rewrite (sxb_small _) by lia.
  lstep. if_cases KB; zify_cond KB.
  - destruct OK as [G0 | [G1 G2]]; [exfalso; lia|].
    lstep. rewrite land7 by lia. lstep. ifT_s.
    lstep. lstep. (first [rewrite ZX | unfold zxb; rewrite ZX | idtac]). try (unfold zxb; rewrite ZX); try rewrite ZX.
    apply param_blockA; [exact PR|]. intros x10' x11' x13' x14' x15'.
    lstep. lstep. lstep. lstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; eassumption.
  - lstep. lstep. (first [rewrite ZX | unfold zxb; rewrite ZX | idtac]). try (unfold zxb; rewrite ZX); try rewrite ZX.
    apply param_blockA; [exact PR|]. intros x10' x11' x13' x14' x15'.
    lstep. lstep. lstep. lstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; eassumption.
Qed.

Lemma wint_small : forall x, 0 <= x < 2^64 -> wint x = wz x.
Proof.
ltac2:(kr_run_b3 (kr_t_Zd_h_dwalkA ()) ["Mid"] "h02Hah14__x1h22Hxh37__arithh44__ffh57__sat65h67__sat66h77__sat67h87__sat68h97__sat69h:7__sat70h;7__sat71h<8__varmaph=5__with>1xh?1zp;1p;2p;3p;4p;7p;8p;6g001Wj13Tg004Dj14Tg005[j26Tg0068j22Tg00E>j2?Tg002<j1OTg002Zj1GTg008Wj27Tg00HMj35Tg00\Gj2=Tg006Tj2>Tg003=j11Tg00TSj29Tg00U;j38Tg00Sbj2UTg009=j1TTg00=oj1STg00WTj2RTg00XPj1NTg00Xnj1LTg00[Bj2;Tg00YYj2FTg02S>j4<Tg00Z<j3ETg02TMj7HTg00Gkj1ITg02U1j8DTg00[ej2JTg00\aj2KTg00]Mj3CTg00]lj4BTg05Bnj3MTg0019j6ATg04^nj1PTg005?j2QTg02Sij7@Tg037[R0f0R1'Qp=0f1R2g03@LR3g03@kR4P4g03AKR5P1g03AkF@p=:g037=R6%01g03JBR7#3R8#4R9%38#3#3#3#3R:#4R;'6R<,21'?R=P6P2%O:R:#GR>17:1f2R?,7:35X?617:2R@,=>1>2<%17#1#1#1#1#4RA,991209RB%0A169ARC,20[[%09RDg03Q4REA89A2UW0%0C\E^0D%18#1#1#1#4R8,99%081698RC,20[\BA8982VEX0D%0C\E^0D199;%0;RC120<[\BA89;2VEX0D%0<\E^0Dp,2FrRD/U;%0D1>D;#0\C[g03QPRC#T%SC1R62%N6%L6RCP3P4P4P5PCP3P4P4P5P61;60g03BK1F67R7C<,:CP6P7g03?e1;69=E6:C<,:CFHR:%I4P:GD1JC5P1P?g03EHRCg03IbR5'=1K1?=5C5dAC602CBb4b<b=X16%02122<'?\=^16P1f9f8O2b3b5b6b7b8b9b:b;9M2<EA%P2=5>@eW2W>o"). Qed.
Lemma sx32_small : forall e, 0 <= e < 2^31 -> sx32 (wz e) = wz e.
Proof.
ltac2:(kr_run_b3 (kr_t_Zd_h_dwalkA ()) ["Mid"] "h02Hah14__x1h27__arithh34__ffh47__sat65h57__sat66h67__sat67h77__sat68h87__sat69h97__sat70h:7__sat71h;8__varmaph<5__with=1zh>2Heh?7__sat72h@7__sat73hA1ep;1p;2p;3p;4p;6p;7p;8g001Wj13Tg004Dj14Tg003=j11Tg005[j28Tg0068j22Tg00E>j2=Tg002<j1:Tg002Zj1JTg05:ej2@Tg008Wj26Tg00HMj37Tg00\Gj2DTg00TSj29Tg00U;j35Tg00Sbj2WTg006Tj2VTg009=j1UTg00=oj1TTg00WTj2PTg00XPj1OTg00Xnj1NTg00[Bj2ATg00YYj2KTg02S>j4;Tg00Z<j3?Tg00Gkj1ITg00[ej2LTg00\aj2HTg00]Mj3GTg00]lj4MTg05c?j2FTg0019j6CTg00`@j2QTg00^^j2ETg026Oj1RTg005?j2STg02Sij7ZTg02TMj7YTg02U1j8XTg037[R0f0R1'Sp=0f1R2g03@LR3g03@kR4P4g03AKR5P1g03AkFZp=<f2R6P3P4P4P5P2P1FYp=>f3P3P4P4P5P6P2P1GXp=Bg037=R3%01g03JBR7#3R8#4R9%17#1#1#1R:#4R;'8R<,21'=R=P3P2%38#3#3#3R>#3R?#:R@#JRA%:>R>/@1,6@16@6RB37X=3P3P216@1=7ABX=316@2RB,DA1@>2%1:#4R>,99RC1209RD%0>189>RE,20[[RF%09RGg03Q4RHA59>2UW0R>%0E\H^0GRE%18#1#1#1#4R8,99RI%081898RJ,20[\DRKA5982VHX0GR8%0J\H^0GRJ199;RL%0;120<[\DRMA59;2VHX0GR;%0<\H^0GRNp,2FrRO%4?R?'WRP%0O%0?RQ1VO?#0[[ROg03QPRR#URS%TRRR1P32RT%O3RU%N3RVP31A30g03BK1K37R7C;,<VRWP3P7g03?eRX1A39RY%::5?3C;,<V5>VR:%I4R4P:CB1LV5R5P1P6g03EHRZg03IbR['D1H16=7Z[dAG302CMR[b3b;b<X13%02RZ122<'=\=^13P1f9f8O2b2b4b5b6b7b8b9b:,F2EC1Q@BPCPFP>PEPIPKP8PJ199?189?RJ,20\Q\DA59?2VHX0G%0J\H^0GPLPMP;PNPPPOPSPRPTPUPVP:P4P3P7PXA?3Y@C;,<V9>VWCBP5P[b3b;b<X13122J,=Z\=^13P1f;f:O2b2b4b5b6b7b8b9b:b?b@,E2EC%RB=7ABeW>WAo"). Qed.
Lemma land255_small : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof.
ltac2:(kr_run_b3 (kr_t_Zd_h_dwalkA ()) ["Mid"] "h02Hah17__arithh24__ffh37__sat65h47__sat66h57__sat67h67__sat68h77__sat69h88__varmaph95__with:4__x1h;2Hxh<7__sat70h=7__sat71h>1xh?1zp;1p;2p;3p;4p;8p;6p;7g001Wj12Tg004Dj13Tg0068j24Tg00E>j2>Tg005[j2:Tg006Tj2=Tg00HMj3<Tg003=j11Tg00TSj29Tg00U;j38Tg00Sbj2@Tg009=j1?Tg00=oj1WTg00WTj2VTg00XPj1UTg00Xnj1MTg00[Bj25Tg00YYj2LTg02S>j47Tg00Gkj1GTg002<j1FTg00Z<j3ETg02U1j8DTg00[ej2HTg00\Gj2ITg00\aj2CTg00]Mj3JTg00]lj4KTg05Bnj3BTg05W>j1ATg01\Nj2NTg00X2j1OTg05W\j3PTg0019j6QTg005?j2RTg02Sij7STg02TMj7TTg037[R0f0R1'Rp=0f1R2g03@LR3g03@kR4P4g03AKR5P1g03AkFSp=6f2R6P3P4P4P5P2P1FTp=;g037=R7%01g03JBR8#2R9#2#2R:#2#2#2R;#2#2#3R<,41'>R=P7%39R>%3:R?':R@,=2A<716X?7%18#1#1#1#1#3RA,9>RB140>RC%0A1:>ARD,40[[RE%0>RFg03Q4RGA8>A2UW0RA%0D\G^0FRD19>?%0?RH140@[\CA8>?2VGX0F%0@\G^0F%19#1#1#1#3R9,9>RI%091:>9RJ,40[\CRCA8>92VGX0FR9%0J\G^0FRFp,2FrRG%3;R;'@RJ%0G%0;1=G;#0[[R;g03QPRG#?RK%WGRG1V72%U7RL%M7RMP3P4P4P5P71570R3g03BKRN1L78R8C7,6MROP7P8g03?eRP157<C7,6M5;M%G4P7P8PP157>%F:5E7C7,6M9;MOGD1HM5R5P1P6g03EHROg03IbR:'I1C16=<O:dAJ702CKR0b2b8b9X:7%02142@'>\=^:7P1f9f8O2b1b3b4b5b6b7b<b=9B2@%A?,N2PBPEPAPDPIPCP9PFPJP;PKPG%O7PLP7P3PN157?C7,6MP5P0b2b8b9PHP1b1b3b4b5b6b79P2?EQW;W>o"). Qed.

Lemma tdd_wF : forall (p : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= p < 256 ->
  evt bsegs (fun ms => ms = TDST (wz e_deflateInit2_) (wz 0x850e0) t0 t1 t2 (wz (Fr + 32)) (wint (dlevel_arg p)) (wint 8) (wint (dwbits_arg p))
                                  (wint (dmem p)) (wint (dstrat p)) (wz A_ZVERSION) (wz ZS_SIZEOF)
                                  (wz (dstrat p)) (wz (dmem p)) (wz (dwbits_arg p)) (wint (dlevel_arg p)) t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x850b8)) (wz 0x850b8) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
          (wz (dstrat p)) (wz (dmem p)) (wz (dwbits_arg p)) (wint (dlevel_arg p)) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. intros PR.
  unfold e_deflateInit2_, A_ZVERSION, ZS_SIZEOF.
  ret_pc_lits.
  xs_tdd 0x248. lstep.
  apply evt_done.
  assert (LL : forall x, 0 <= x < 256 -> Z.land (Z.land x 18446744073709551615) 255 = x)
    by (intros x Hx; change 18446744073709551615 with (Z.ones 64); change 255 with (Z.ones 8);
        rewrite !Z.land_ones by lia; rewrite (Z.mod_small x) by lia; apply Z.mod_small; lia).
  rewrite ?LL by (unfold dmem, dstrat; Z.div_mod_to_equations; lia).
  rewrite ?land255_small by (unfold dmem, dstrat; Z.div_mod_to_equations; lia).
  unfold wint. rewrite ?(Z.mod_small (dmem p) (2^64)), ?(Z.mod_small (dstrat p) (2^64)), ?(Z.mod_small (dwbits_arg p) (2^64)), ?(Z.mod_small 8 (2^64))
    by (unfold dmem, dstrat, dwbits_arg; Z.div_mod_to_equations; lia).
  reflexivity.
Qed.

Lemma tdd_wG : forall (D dl : Z) (jdl : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < D < 2^47 -> 0 <= dl < 256 ->
  rw_cells bsegs m ZDH_DATA [C8 (wz D)] -> rw_cells bsegs m ZDH_DICTLEN [C4 (wz dl); C4 jdl] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TDST (wz e_deflateSetDictionary) (wz 0x850f8) t0 t1 t2 (wz (Fr + 32)) (wz D) (wz dl) a3 a4 a5 a6 a7
                               s2v s4v s6v s7v t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x850e0)) (wz 0x850e0) t0 t1 t2 (wint Z_OK) a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros D dl jdl t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m HD Hdl CD CL MI.
  unfold ZDH_DATA, ZDH_DICTLEN in *. unfold XB27, wint, Z_OK. change (0 mod 2^64) with 0.
  ret_pc_lits.
  xsteps_to 0x850f4.
  rewrite ?(sx32_small dl) by lia.
  xstep.
  apply evt_done. unfold e_deflateSetDictionary. reflexivity.
Qed.

Lemma tdd_wH : forall (n : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= n < 2^63 ->
  rw_cells bsegs m ZDH_DATALEN [C8 (wz n)] -> rw_cells bsegs m (spa + 16) [C8 (wz PC)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TDST (wz e_deflateBound) (wz 0x85110) t0 t1 t2 (wz (Fr + 32)) (wz n) a2 a3 a4 a5 a6 a7
                               (wz PC) s4v (wz XB22) s7v t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x850f8)) (wz 0x850f8) t0 t1 t2 (wint Z_OK) a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros n t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m Hn CN CP MI.
  unfold ZDH_DATALEN in *. unfold XB27, XB22, wint, Z_OK. change (0 mod 2^64) with 0.
  ret_pc_lits.
  xsteps_to 0x8510c.
  xstep.
  apply evt_done. unfold e_deflateBound. reflexivity.
Qed.

Lemma tdd_wI : forall (bound : Z) (jl : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= bound < 2^40 -> PC mod 8 = 0 ->
  ro_cells bsegs m (shad (PC + 8)) [C1 (Z_to_bv 8 0)] -> rw_cells bsegs m (PC + 8) [C8 jl] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TDST (wz e_calloc) (wz 0x85140) t0 t1 t2 (wz 1) (wz (2 * bound + 100)) a2 a3 a4 a5 a6 a7
             s2v s4v (wz XB22) (wz (shad (PC + 8))) t3 t4 t5 t6 F fc m'
      /\ munch [(PC + 8, PC + 16)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (PC + 8) [C8 (wz (2 * bound + 100))])
    (TDST (ret_pc (wz 0x85110)) (wz 0x85110) t0 t1 t2 (wz bound) a1 a2 a3 a4 a5 a6 a7 s2v s4v (wz XB22) s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. intros BR P8 SH SLL MI.
  pose proof (munch_refl [(PC + 8, PC + 16)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  ret_pc_lits.
  unfold e_calloc, shad, SHB in *.
  assert (EUP : bv_unsigned (wz (PC + 8)) = PC + 8) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz bound) = bound) by (apply unsigned_lit; lia).
  assert (E3 : (PC + 8) ≫ 3 = (PC + 8) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (L7 : Z.land (PC + 8) 7 = 0) by (rewrite land7 by lia; Z.div_mod_to_equations; lia).
  zhide.
  xs_tddE 0x2a8 ltac:(first [rewrite E3 | rewrite L7]).
  lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. eassumption.
Qed.

Lemma tdd_wK : forall (C D n cl adler : Z) (jc jdi : word) (c0 c1 c2 c3 c4 dt resv : word) (p3 : list byte)
    (ni ai ti no ao to : Z) (p1 p2 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= C < 2^64 -> 0 < D < 2^47 -> PC mod 8 = 0 -> 0 <= n < 2^32 -> 0 <= cl < 2^32 -> 0 <= adler < 2^64 ->
  rw_cells bsegs m (spa + 16) [C8 (wz PC)] ->
  ro_cells bsegs m (shad PC) [C1 (Z_to_bv 8 0)] -> ro_cells bsegs m (shad (PC + 8)) [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m PC [C8 jc; C8 (wz cl)] ->
  rw_cells bsegs m (Fr + 32 + ZS_PUB) [C8 c0; C8 c1; C8 c2; C8 c3; C8 c4; C4 dt; CB 4 p3; C8 (wz adler); C8 resv] ->
  rw_cells bsegs m ZDH_DICTID [C8 jdi] -> rw_cells bsegs m ZDH_DATA [C8 (wz D)] -> rw_cells bsegs m ZDH_DATALEN [C8 (wz n)] ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a2' : word),
      ms = TDST (wz e_deflate) (wz 0x8519c) t0 t1 t2 (wz (Fr + 32)) (wz 4) a2' a3 a4 a5 a6 a7
             (wz PC) s4v (wz XB22) (wz (shad (PC + 8))) t3 t4 t5 t6 F fc m'
      /\ munch [(PC, PC + 8); (ZDH_DICTID, ZDH_DICTID + 8); (Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' PC [C8 (wz C); C8 (wz cl)] /\ rw_cells bsegs m' ZDH_DICTID [C8 (wz adler)]
      /\ rw_cells bsegs m' (Fr + 32) (zs_pub D n ti C cl to p1 p2))
    (TDST (ret_pc (wz 0x85140)) (wz 0x85140) t0 t1 t2 (wz C) a1 a2 a3 a4 a5 a6 a7 (wz PC) s4v (wz XB22) (wz (shad (PC + 8))) t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. intros CR DR P8 NR CLR AR SL SH1 SH2 PCC ZSP DI DD DN ZS MI.
  unfold zs_pub, ZS_PUB, ZDH_DICTID, ZDH_DATA, ZDH_DATALEN, XB22, XB27, e_deflate in *.
  replace (Fr + 32 + 48) with (Fr + 80) in ZSP by lia.
  ret_pc_lits.
  pose proof (munch_refl [(PC, PC + 8); (ZDH_DICTID, ZDH_DICTID + 8); (Fr + 32, Fr + 80)] m) as MU.
  unfold ZDH_DICTID in MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUP : bv_unsigned (wz PC) = PC) by (apply unsigned_lit; lia).
  assert (E3 : PC ≫ 3 = PC / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in *.
  assert (L7 : Z.land PC 7 = 0) by (rewrite land7 by lia; lia).
  assert (E38 : (PC + 8) ≫ 3 = (PC + 8) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  zhide.
  xs_tddE 0x2d0 ltac:(first [rewrite E3 | rewrite E38 | rewrite L7]). xs_tddE 0x304 ltac:(first [rewrite E3 | rewrite E38 | rewrite L7]).
  lstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

Lemma tdd_wL_end : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TDST (wz e_deflateEnd) (wz 0x851ac) t0 t1 t2 (wz (Fr + 32)) (wz 1) a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x8519c)) (wz 0x8519c) t0 t1 t2 (wint Z_STREAM_END) a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. unfold e_deflateEnd, wint, Z_STREAM_END. change (1 mod 2^64) with 1.
  ret_pc_lits.
  xs_tdd 0x314. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma tdd_wL_msg : forall (v : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= v < 2^64 -> v <> 1 ->
  stderr_cells m -> ro_cells bsegs m (shad STDERR_VAR) [C1 (Z_to_bv 8 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists a0' : word, a0' = wz 0x21020 /\
      ms = TDST (wz e_fwrite) (wz 0x853cc) t0 t1 t2 a0' (wz 40) (wz 1) (wz STDERR_FILE) a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x8519c)) (wz 0x8519c) t0 t1 t2 (wz v) a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m Hv Hv1 SC SH MI.
  destruct SC as (SC1 & SC2). unfold GOT_STDERR, STDERR_VAR, STDERR_FILE in *. unfold shad, SHB in SH.
  change (782920 / 8 + 2147450880) with 2147548745 in SH.
  unfold XB27, SHB.
  ret_pc_lits.
  xsteps_to 0x851a0.
  zstep. if_cases KV; zify_cond KV; rewrite ?unsigned_lit in KV by lia; [| exfalso; lia].
  xsteps_to 0x853c8.
  xstep.
  apply evt_done. exists (wz 0x21020). split; [reflexivity|]. unfold e_fwrite. reflexivity.
Qed.

Lemma tdd_wO_err : forall (v : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= v < 2^64 -> v <> 0 ->
  stderr_cells m -> ro_cells bsegs m (shad STDERR_VAR) [C1 (Z_to_bv 8 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TDST (wz e_fprintf) (wz 0x85404) t0 t1 t2 (wz STDERR_FILE) (wz ZDH_FMT_ERR) (wz 0x21080) (wz v) a4 a5 a6 a7
                               s2v s4v s6v s7v t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x851ac)) (wz 0x851ac) t0 t1 t2 (wz v) a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m Hv Hv0 SC SH MI.
  destruct SC as (SC1 & SC2). unfold GOT_STDERR, STDERR_VAR, STDERR_FILE in *. unfold shad, SHB in SH.
  change (782920 / 8 + 2147450880) with 2147548745 in SH.
  unfold XB27, ZDH_FMT_ERR, SHB.
  ret_pc_lits.
  zstep. if_cases KV; zify_cond KV; rewrite ?unsigned_lit in KV by lia; [| exfalso; lia].
  xsteps_to 0x85400.
  xstep.
  apply evt_done. unfold e_fprintf. reflexivity.
Qed.

Lemma tdd_wO_ok : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TDST (wz 0x851b0) (wz 0x851ac) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x851ac)) (wz 0x851ac) t0 t1 t2 (wint Z_OK) a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. unfold wint, Z_OK. change (0 mod 2^64) with 0.
  ret_pc_lits.
  xs_tdd 0x31c.
  apply evt_done. reflexivity.
Qed.

Lemma tdd_wJ1 : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TDST (wz 0x851b0) (wz 0x853cc) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x853cc)) (wz 0x853cc) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. ret_pc_lits.
  xs_tdd 0x31c.
  apply evt_done. reflexivity.
Qed.
Lemma tdd_wJ2 : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TDST (wz 0x851b0) (wz 0x85404) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m)
    (TDST (ret_pc (wz 0x85404)) (wz 0x85404) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. ret_pc_lits.
  xs_tdd 0x31c.
  apply evt_done. reflexivity.
Qed.

Lemma tdd_wE1a : forall (cs : list cell) (js2 : list byte) (h0 : word) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  cs = tdd_sh0 -> rw_cells bsegs m (shad Fr) cs -> rw_cells bsegs m (shad Fr + 24) [CB 8 js2] -> rw_cells bsegs m Fr [C8 h0] ->
  rw_cells bsegs m (spa + 24) [C8 (wz Fr)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a0' : word),
      ms = TDST (wz 0x85284) x1 t0 t1 t2 a0' (wz Fr) a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m'
      /\ munch [(shad Fr, shad Fr + 32); (Fr, Fr + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (TDST (wz 0x851b0) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. intros CS SH0 SH2 HDR SL MI. subst cs.
  unfold tdd_sh0, shad, SHB in *.
  replace (Fr / 8 + 2147450880 + 24) with (Fr / 8 + 2147450904) in SH2 by lia.
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : SEGTOP_A <= Fr / 8 + 2147450880) by (unfold SEGTOP_A in *; Z.div_mod_to_equations; lia). unfold SEGTOP_A in SEPD.
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 32); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  zhide.
  xs_tdd 0x350. xs_tdd 0x380. xs_tdd 0x3b0. xs_tdd 0x3d0. xs_tdd 0x3f0.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [first [exact MU | replace (Fr / 8 + 2147450912) with (Fr / 8 + 2147450880 + 32) by lia; exact MU]|].
  split; [exact WM|]. assumption.
Qed.

Lemma tdd_wE1b : forall (fl : Z) (x : byte) (x1 t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word) F fc (m : mem),
  0 < fl < 2^47 -> ro_cells bsegs m (Fr + 248) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 x] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TDST (wz 0x852f0) x1 t0 t1 t2 (wz fl) (wz Fr) a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)])
    (TDST (wz 0x85284) x1 t0 t1 t2 a0 (wz Fr) a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. intros FL0 FLP FLC MI.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide.
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.

Lemma tdd_wE2 : forall (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 : word)
    (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  rw_cells bsegs m (usp + -104) (td_savedD c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) -> mem_inv bsegs m ->
  evt bsegs (fun ms => ret_st cra (wz usp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m ms)
    (TDST (wz 0x852f0) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS PCR.
  intros until m. intros FR MI. unfold td_savedD in FR.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. do 13 lstep. lstep. lstep.
  apply evt_done. unfold ret_st. do 16 eexists.
  replace (usp + -160 + 160) with usp by lia. reflexivity.
Qed.

End Mid.
