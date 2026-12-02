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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit Zd_iface_inflA Zd_needsA Zd_h_ifaceA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KRzUD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require SymB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import SymAddrB.
Ltac2 kr_t_Zd_h_iwalkA () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions8bv_swrapK47Corelib4Init5Logic2eq01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr06C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7SysStep=swrap32_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4sx32K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_constsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02K47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface>e_stack_mallocC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8entry_stI47Corelib4Init9Datatypes4prod00K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_iwalkA9tdi_savedI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_carveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacArw_cells_split_CBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac;mk_CB_cellsC47Corelib4Init9Datatypes3appC56Stdlib6ZArith6BinInt1Z7compareC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit6zal_exC56Stdlib6ZArith6BinInt1Z3mulC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC45stdpp9bitvector;definitions6bv_addC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFastAsf_store8_direct0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step7zhandleC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3TacAstore_ub_of_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step5zsizeC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zsepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zsep_storeI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4zinsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast=munch_write_nC56Stdlib6ZArith6BinInt1Z7add_0_rC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiK4ELinuxProcessSemantics5Riscv5Instr5instr08C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@sext_extract_le4K4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_symK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC47Corelib5Lists7ListDef6firstnK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit8land_m32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_evt_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega7EnvRing5PExpr03C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K4ELinuxProcessSemantics5Riscv5Instr5instr07C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memK4ELinuxProcessSemantics5Riscv3Sem4core01C47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4ztgtK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@ro_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_store8_directC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@ro_cells_read_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutOg_shadow_memory_dynamic_addressC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout@g_GOT_detect_uarC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutOg_detect_stack_use_after_returnI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00K46Stdlib9micromega=RingMicromega3Op201K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1N01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6LayoutHg_GOT_shadow_offset_cellC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceACe_test_dict_inflateK46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes:comparison00C4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init5Logic5False00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;ret_pc_evenK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell04C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState:interp_effC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;lift_resultC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState8step_genC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z7eqb_neqC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_luiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5b_luiK4ELinuxProcessSemantics5Riscv5Instr5instr01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_addiwC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_cb_splitC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_1'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit7le1_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac@rw_cells_frame_sC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_store_goalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cb_splitK4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K47Corelib4Init9Datatypes:comparison02K4ELinuxProcessSemantics5Riscv5Instr5aluop07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=e_asan_memsetc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_iwalkA7tdi_sh0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface6zs_pubC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_8'K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac9store_ctxK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wdesc01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac6wds_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac>munch_write_wdC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_4'C56Stdlib6ZArith4Znat5Nat2Z8inj_succI47Corelib7Numbers7BinNums8positive00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5wdesc00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface:A_ZVERSIONC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface9ZS_SIZEOFC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface>e_inflateInit_C46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA;ZDH_DATALENc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_iwalkA6ZDH_B1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_needsA8e_callocC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step4znotC46Stdlib9micromega;ZifyClasses8or_morphc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_iwalkA6ZDH_B3c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_iwalkA6ZDH_B2c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_iwalkA6ZDH_B4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface9e_inflateC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface<e_inflateEndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Zh_kit<rw_cells_appC47Corelib4Init5Logic5proj1K47Corelib4Init5Logic2or02C56Stdlib6ZArith6BinInt1Z6eqb_eqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@rw_cells_read_atK47Corelib4Init5Logic2or01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_iwalkA;sx32_small'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface6ZS_PUBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA8ZDH_DATAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA;ZDH_DICTLENC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA:ZDH_DICTIDC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zd_iface_inflAFe_inflateSetDictionaryC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs<stderr_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3zxbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemAzext_extract_byteC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_pair_eq1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_pair_eq2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:GOT_STDERRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:STDERR_VARC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;STDERR_FILEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_needsA;ZDH_FMT_ERRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9e_fprintfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zd_needsA6e_bcmpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6e_freeC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC45stdpp9bitvector;definitions5bv_eqC47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8e_fwriteI47Corelib7Numbers7BinNums1N00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6ret_stC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr04C4ELinuxProcessSemantics5Riscv3Sem2w1".
Ltac2 kr_run_b3 tab secs s :=
  KRzUD.run_rw [(constr:(817724%Z), constr:(820280%Z)); (constr:(817724%positive), constr:(820280%positive)); (constr:(817724%N), constr:(820280%N)); (constr:(6270924%Z), constr:(6268368%Z)); (constr:(6270924%positive), constr:(6268368%positive)); (constr:(6270924%N), constr:(6268368%N)); (constr:(6270956%Z), constr:(6268400%Z)); (constr:(6270956%positive), constr:(6268400%positive)); (constr:(6270956%N), constr:(6268400%N)); (constr:(6270960%Z), constr:(6268404%Z)); (constr:(6270960%positive), constr:(6268404%positive)); (constr:(6270960%N), constr:(6268404%N)); (constr:(2147548405%Z), constr:(2147548745%Z)); (constr:(2147548405%positive), constr:(2147548745%positive)); (constr:(2147548405%N), constr:(2147548745%N)); (constr:(646868%Z), constr:(649604%Z)); (constr:(646868%positive), constr:(649604%positive)); (constr:(646868%N), constr:(649604%N)); (constr:(783812%Z), constr:(788048%Z)); (constr:(783812%positive), constr:(788048%positive)); (constr:(783812%N), constr:(788048%N)); (constr:(97525%Z), constr:(97865%Z)); (constr:(97525%positive), constr:(97865%positive)); (constr:(97525%N), constr:(97865%N))] tab secs s.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.
Ltac ret_pc_lit := repeat match goal with |- context [ret_pc (Z_to_bv 64 ?p)] => is_Zlit p;
  replace (ret_pc (Z_to_bv 64 p)) with (Z_to_bv 64 p) by (symmetry; apply ret_pc_even; [lia | reflexivity]) end.
Ltac shad_lit H := match type of H with context [shad ?x] => is_Zlit x;
  let v := eval vm_compute in (shad x) in change (shad x) with v in H end.

Lemma sx32_small' : forall z, 0 <= z < 2^31 -> sx32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
ltac2:(kr_run_b3 (kr_t_Zd_h_iwalkA ()) [] "h02Hah14__x1h27__arithh34__ffh46__sat0h56__sat1h68__varmaph75__with81zh92Hzh:6__sat2h;6__sat3p;1p;2p;3p;4p;6p;8p;7p10000p4p7210g000\R0p4p710p8g001:j11Tg001_j18Tg002=j13Tg002bj2BTg003?j22Tg003[j29Tg0046j16Tg004Tj1KTg0057j1Hj2GTg005]j2ETg006Gj2>Tg006nj2CTg007Hj3:Tg007bj2@Tg008Jj3?Tg008nj1WTg009Nj1VTg009nj2UTg00:Lj1TTg00:jj1QTg00;Uj2=Tg00<8j2LTg00<[j44Tg00=Fj3<Tg00=ij1ITg00>Kj2JTg00>nj2FTg00?Pj2MTg00@<j3NTg00@[j4OTg00AMj1PTg00Ajj2;Tg00BFj2DTg00Cjj2RTP0j6STg00ELj8\Tg00Eij1[Tg00G@j7ZTg00Gdj7YTg00HHj8XTg00HlR0f0R1';p=0f1R2g00IJR3g00IiR4P4g00JIR5P1g00JiFZp=5f2R6P3P4P4P5P2P1FYp=7f3R7P3P4P4P5P6P2P1GXp=Ag00KIR3%01g00KgR8#1R9#8R:%38#3#3#3R;#8R<'BR=,21'9R>P3%19#1#1#1R9#1R?#6R@#KRA%H@RBPB%69R91G@2RC,E@RD'>P2PA\3/CBP3P21>91=:36X831@:<R9120:RB%0<120=[[RE%0:RFg00LLRGA?:<2UW0R<%0=\G^0FRHg00LhRI#WRJ%VIRI1U32RK%T3RL%Q3RMP31=30g00MTRN1L38R8C4,5MROP3P8g00N;RP1=3:RQ%6;5<3R;C4,5MRR57MRS%I4R4P31J3;PNP8C4,5M=7MRCA1FM5R5P1P6g00NbRRg00OBRN'C1M16=:RNdAN302CORNb3b6b7X13%P=/;2122='9\>^13P1f4P7O2b2b4b5,D2PD%8?R?,@:%0?1B:?RD,20[\BA?:?2VGX0F%0D\G^0FP9PEP<PHPJPIPKPLPMPSP4P3P8PPA<3Q@C4,5M97MOCAP5PNb3b6b7X13%02122D'9\>^13P1f6f5O2b2b4b5b:b;,R2ESG\%[C=:ACeW9W8o"). Qed.

Definition ZDH_B1 : Z := symaddr (SymB.s_test_dict_inflate + 0x178 + 0x575000).
Definition ZDH_B2 : Z := symaddr (SymB.s_test_dict_inflate + 0x198 + 0x575000).
Definition ZDH_B3 : Z := symaddr (SymB.s_test_dict_inflate + 0x1a8 + 0x575000).
Definition ZDH_B4 : Z := symaddr (SymB.s_test_dict_inflate + 0x19c + 0x575000).

Definition tdi_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition tdi_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

Lemma tdi_wA0 : forall (usp lo C cl : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 160 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (j1 j2 j3 j4 j5 j6 : list byte),
      ms = entry_st (wz 0x854d4) (wz (usp + -160)) gp tp t0 t1 t2 (wz usp) (wz (usp + -160))
             (wz 192) a1' a2' a3 a4 a5 a6 a7 s2 s3 (wz cl) (wz C) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 160, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -160)
      /\ rw_cells bsegs m1 (usp + -160) (C8 (wz 0) :: CB 8 j1 :: CB 8 j2 :: CB 8 j3 :: CB 8 j4 :: CB 8 j5 :: CB 8 j6
                                         :: tdi_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz C) (wz cl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_test_dict_inflate m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_test_dict_inflate, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address,
    g_GOT_detect_uar, g_detect_stack_use_after_return, tdi_saved in *.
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

Lemma tdi_wA16 : forall (usp lo C cl : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 176 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (jg0 jg1 j1 j2 j3 j4 j5 j6 : list byte),
      ms = entry_st (wz 0x854d4) (wz (usp + -176)) gp tp t0 t1 t2 (wz usp) (wz (usp + -176))
             (wz 192) a1' a2' a3 a4 a5 a6 a7 s2 s3 (wz cl) (wz C) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 176, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -176)
      /\ rw_cells bsegs m1 (usp + -176) (CB 8 jg0 :: CB 8 jg1 :: C8 (wz 0) :: CB 8 j1 :: CB 8 j2 :: CB 8 j3 :: CB 8 j4 :: CB 8 j5 :: CB 8 j6
                                         :: tdi_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz C) (wz cl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_test_dict_inflate m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_test_dict_inflate, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address,
    g_GOT_detect_uar, g_detect_stack_use_after_return, tdi_saved in *.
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

Lemma tdi_wB : forall (usp spa Fr C cl : Z) (jh js jsl : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x5f9a80 <= Fr -> Fr mod 64 = 0 -> (Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 256 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 256 <= spa ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (shad Fr) [CB 24 js] -> rw_cells bsegs m (spa + 48) [CB 8 jsl] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (h0 h1 h2 : word),
      ms = entry_st (wz 0x855b0) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) a3 a4 a5 a6 a7
             (wz Fr) (wz (Fr + 32)) (wz cl) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s9 s10 s11 t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 24); (spa + 48, spa + 56)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 h0; C8 h1; C8 h2] /\ rw_cells bsegs m' (shad Fr) tdi_sh0 /\ rw_cells bsegs m' (spa + 48) [C8 (wz Fr)])
    (MS (mkR (wz 0x854d4) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             s2 s3 (wz cl) (wz C) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz 0x854d4)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS HDR SHF SLOT MI.
  unfold tdi_sh0, entry_st, e_asan_memset in *. unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 24); (spa + 48, spa + 56)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  ret_pc_lit.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 24 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 24 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : SEGTOP_A <= Fr / 8 + 2147450880) by (unfold SEGTOP_A; Z.div_mod_to_equations; lia). unfold SEGTOP_A in SEPD.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  lstep. lstep. lstep. lstep. if_true.
  lstep. lstep. lstep. lstep. lstep. lstep. rewrite E3.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  ls. ls. ls. ls.
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  lstep. lstep. lstep. lstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450904) with (Fr / 8 + 2147450880 + 24) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; assumption.
Qed.

Section Mid.
Variables (usp spa Fr cl : Z) (gp tp : word).
Hypothesis F0 : 0x5f9a80 <= Fr.
Hypothesis F64 : Fr mod 64 = 0.
Hypothesis FSEG : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis FH : Fr + 256 < 2^47.
Hypothesis SPA : 0x7fff7f800000 <= spa < 2^63.
Hypothesis USP : 0 <= usp < 2^63.
Hypothesis SEPS : Fr + 256 <= spa.
Hypothesis CL0 : 0 <= cl < 2^63.

Notation TIST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x20 x21 x24 x25 x26 x27 t3 t4 t5 t6 F fc m :=
  (MS (mkR x1 (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
           x18 (wz (Fr + 32)) x20 x21 (wz (shad Fr)) (wz Fr) x24 x25 x26 x27 t3 t4 t5 t6) F pc fc None m (seg_rom bsegs)).

Notation TISL pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 U t3 t4 t5 t6 F fc m :=
  (TIST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 (wz U) (wz ZDH_B1) (wz ZDH_B2) (wz 1) (wz ZDH_B4) (wz 2) t3 t4 t5 t6 F fc m).

Lemma tdi_wC : forall (C ni ai ti no ao to : Z) (p1 p2 : list byte) (rest : list cell)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= C < 2^63 -> rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2 ++ rest) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TIST (wz e_inflateInit_) (wz 0x855cc) t0 t1 t2 (wz (Fr + 32)) (wz A_ZVERSION) (wz ZS_SIZEOF) a3 a4 a5 a6 a7
                (wz Fr) (wz cl) (wz C) (wz SHB) s9 s10 s11 t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (Fr + 32) (zs_pub C cl ti no ao to p1 p2 ++ rest))
    (TIST (ret_pc (wz 0x855b0)) (wz 0x855b0) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) (wz cl) (wz C) (wz SHB) s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros CR ZS MI.
  unfold zs_pub, A_ZVERSION, ZS_SIZEOF, e_inflateInit_ in *.
  cbn [app] in ZS.
  ret_pc_lit.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. cbn [app]. eassumption.
Qed.

Lemma tdi_wD : forall (n : Z) (j16 j24 : list byte) (x21v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= n < 2^63 ->
  rw_cells bsegs m (spa + 16) [CB 8 j16; CB 8 j24] -> rw_cells bsegs m ZDH_DATALEN [C8 (wz n)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TIST (wz e_calloc) (wz 0x855ec) t0 t1 t2 (wz 1) (wz n) a2 a3 a4 a5 a6 a7
                (wz Fr) (wz cl) (wz ZDH_B1) (wz SHB) (wz 1) s10 s11 t3 t4 t5 t6 F fc m'
      /\ munch [(spa + 16, spa + 32)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (spa + 16) [C8 (wz SHB); C8 (wz Fr)])
    (TIST (ret_pc (wz 0x855cc)) (wz 0x855cc) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Fr) (wz cl) x21v (wz SHB) s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros NR SL DN MI.
  unfold ZDH_DATALEN, ZDH_B1, e_calloc in *.
  ret_pc_lit.
  pose proof (munch_refl [(spa + 16, spa + 32)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  zhide.
  lstep. if_false.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. eassumption.
Qed.

Lemma tdi_wF : forall (U n ni ai ti no ao to : Z) (p1 p2 : list byte) (rest : list cell)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= U < 2^63 -> 0 <= n < 2^63 ->
  rw_cells bsegs m (Fr + 32) (zs_pub ni ai ti no ao to p1 p2 ++ rest) -> rw_cells bsegs m ZDH_DATALEN [C8 (wz n)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TISL (wz 0x8560c) (wz 0x855ec) t0 t1 t2 (wz n) a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m'
      /\ munch [(Fr + 32, Fr + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (Fr + 32) (zs_pub ni ai ti U n to p1 p2 ++ rest))
    (TIST (ret_pc (wz 0x855ec)) (wz 0x855ec) t0 t1 t2 (wz U) a1 a2 a3 a4 a5 a6 a7
          (wz Fr) (wz cl) (wz ZDH_B1) (wz SHB) (wz 1) s10 s11 t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros UR NR ZS DN MI.
  unfold zs_pub, ZDH_DATALEN, ZDH_B1, ZDH_B2, ZDH_B3, ZDH_B4 in *.
  cbn [app] in ZS.
  ret_pc_lit.
  pose proof (munch_refl [(Fr + 32, Fr + 80)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. cbn [app]. eassumption.
Qed.

Lemma tdi_wL : forall (U : Z) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TISL (wz e_inflate) (wz 0x85618) t0 t1 t2 (wz (Fr + 32)) (wz 0) a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m)
    (TISL (wz 0x8560c) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m.
  unfold e_inflate.
  lstep. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma tdi_wLr_ok : forall (U : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TISL (wz 0x8560c) (wz 0x85618) t0 t1 t2 (wz 0) a1 a2 (wz 0) a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x85618)) (wz 0x85618) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. ret_pc_lit.
  repeat (first [solve [apply evt_done; reflexivity] | if_true | if_false | lstep]).
Qed.

Lemma tdi_wLr_end : forall (U : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TISL (wz e_inflateEnd) (wz 0x85690) t0 t1 t2 (wz (Fr + 32)) a1 a2 (wz 1) a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x85618)) (wz 0x85618) t0 t1 t2 (wz 1) a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m.
  unfold e_inflateEnd.
  ret_pc_lit.
  lstep. if_false. lstep. lstep. if_true. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma tdi_wLr_nd : forall (U D dictId adl dl : Z) (cpriv : list cell) (resv : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= dictId < 2^64 -> 0 <= adl < 2^64 -> 0 <= D < 2^63 -> 0 <= dl < 2^31 ->
  rw_cells bsegs m (Fr + 32 + ZS_PUB) (cpriv ++ [C8 (wz adl); C8 resv]) -> Z.of_nat (cells_size cpriv) = 48 ->
  rw_cells bsegs m ZDH_DATA [C8 (wz D)] -> rw_cells bsegs m ZDH_DICTLEN [C4 (wz dl); C4 (wz 0)] -> rw_cells bsegs m ZDH_DICTID [C8 (wz dictId)] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms =>
      (adl = dictId /\ ms = TISL (wz e_inflateSetDictionary) (wz 0x85648) t0 t1 t2 (wz (Fr + 32)) (wz D) (wz dl) a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m)
      \/ (adl <> dictId /\ ms = TISL (wz 0x856ec) (wz 0x85618) t0 t1 t2 (wz adl) (wz dictId) a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m))
    (TISL (ret_pc (wz 0x85618)) (wz 0x85618) t0 t1 t2 (wz 2) a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros DIR ADR DR DLR ZP CSZ DD DL DI MI.
  apply rw_cells_app in ZP. destruct ZP as [ZP1 ZP2]. rewrite CSZ in ZP2.
  unfold ZS_PUB, ZDH_DATA, ZDH_DICTLEN, ZDH_DICTID, ZDH_B1, ZDH_B2, ZDH_B3, ZDH_B4, e_inflateSetDictionary in *.
  replace (Fr + 32 + 48 + 48) with (Fr + 128) in ZP2 by lia.
  ret_pc_lit.
  assert (EUA : bv_unsigned (wz adl) = adl) by (apply unsigned_lit; lia).
  assert (EUI : bv_unsigned (wz dictId) = dictId) by (apply unsigned_lit; lia).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  lstep. if_true. lstep. lstep. lstep.
  destruct (Z.eq_dec adl dictId) as [EQ|NE].
  - if_false. lstep. lstep. try rewrite sx32_small' by lia. lstep. lstep.
    apply evt_done. left. split; [exact EQ|reflexivity].
  - if_true. apply evt_done. right. split; [exact NE|reflexivity].
Qed.

Lemma tdi_wLr_err : forall (U v : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= v < 2^64 -> v <> 0 -> v <> 1 -> v <> 2 ->
  evt bsegs (fun ms => ms = TISL (wz 0x85650) (wz 0x85618) t0 t1 t2 (wz v) a1 a2 (wz v) a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x85618)) (wz 0x85618) t0 t1 t2 (wz v) a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros VR V0 V1 V2.
  ret_pc_lit.
  assert (EV : bv_unsigned (wz v) = v) by (apply unsigned_lit; lia).
  lstep. if_false. lstep. lstep. if_false. lstep. if_false. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma tdi_wSr_ok : forall (U : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TISL (wz 0x8560c) (wz 0x85648) t0 t1 t2 (wz 0) a1 a2 (wz 0) a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x85648)) (wz 0x85648) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. ret_pc_lit.
  repeat (first [solve [apply evt_done; reflexivity] | if_true | if_false | lstep]).
Qed.

Lemma tdi_wSr_err : forall (U v : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= v < 2^64 -> v <> 0 ->
  evt bsegs (fun ms => ms = TISL (wz 0x85650) (wz 0x85648) t0 t1 t2 (wz v) a1 a2 (wz v) a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x85648)) (wz 0x85648) t0 t1 t2 (wz v) a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros VR V0.
  ret_pc_lit.
  assert (EV : bv_unsigned (wz v) = v) by (apply unsigned_lit; lia).
  lstep. lstep. if_false.
  apply evt_done. reflexivity.
Qed.

Lemma tdi_wI : forall (U : Z) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  stderr_cells m -> ro_cells bsegs m (shad STDERR_VAR) [C1 (Z_to_bv 8 0)] -> rw_cells bsegs m (spa + 16) [C8 (wz SHB); C8 (wz Fr)] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TISL (wz e_fprintf) (wz 0x85760) t0 t1 t2 (wz STDERR_FILE) (wz ZDH_FMT_ERR) (wz 0x21100) a3 a4 a5 a6 a7 (wz Fr) U
                               t3 t4 t5 t6 F fc m)
    (TISL (wz 0x85650) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros SC SH SL MI.
  destruct SC as (G1 & G2). unfold GOT_STDERR, STDERR_VAR, STDERR_FILE, ZDH_FMT_ERR, e_fprintf in *.
  shad_lit SH.
  unfold SHB in *.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_false.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma tdi_wM : forall (U D n : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= D < 2^63 -> 0 <= n < 2^63 ->
  rw_cells bsegs m ZDH_DATA [C8 (wz D)] -> rw_cells bsegs m ZDH_DATALEN [C8 (wz n)] -> rw_cells bsegs m (spa + 16) [C8 (wz SHB); C8 (wz Fr)] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TISL (wz e_bcmp) (wz 0x856a8) t0 t1 t2 (wz U) (wz D) (wz n) a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x85690)) (wz 0x85690) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros DR NR DD DN SL MI.
  unfold ZDH_DATA, ZDH_DATALEN, ZDH_B1, ZDH_B2, ZDH_B3, ZDH_B4, e_bcmp in *.
  ret_pc_lit.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. if_false.
  lstep. lstep. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma tdi_wN_ok : forall (U : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TISL (wz e_free) (wz 0x856b4) t0 t1 t2 (wz U) a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x856a8)) (wz 0x856a8) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m.
  unfold e_free.
  ret_pc_lit.
  lstep. if_false. lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma tdi_wN_bad : forall (U : Z) (v : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  v <> wz 0 -> stderr_cells m -> ro_cells bsegs m (shad STDERR_VAR) [C1 (Z_to_bv 8 0)] -> rw_cells bsegs m (spa + 16) [C8 (wz SHB); C8 (wz Fr)] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists a0' : word, a0' = wz 0x21160 /\
                 ms = TISL (wz e_fwrite) (wz 0x85914) t0 t1 t2 a0' (wz 22) (wz 1) (wz STDERR_FILE) a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x856a8)) (wz 0x856a8) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros VN SC SH SL MI.
  destruct SC as (G1 & G2). unfold GOT_STDERR, STDERR_VAR, STDERR_FILE, e_fwrite in *.
  shad_lit SH.
  unfold SHB in *.
  ret_pc_lit.
  assert (VNZ : bv_unsigned v <> 0) by (intro HV; apply VN; apply bv_eq; rewrite HV; reflexivity).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  zhide.
  lstep. if_true.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_false.
  lstep. lstep. lstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; reflexivity.
Qed.

Lemma tdi_wK : forall (U : Z) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  stderr_cells m -> ro_cells bsegs m (shad STDERR_VAR) [C1 (Z_to_bv 8 0)] -> rw_cells bsegs m (spa + 16) [C8 (wz SHB); C8 (wz Fr)] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists a0' : word, a0' = wz 0x210c0 /\
                 ms = TISL (wz e_fwrite) (wz 0x85720) t0 t1 t2 a0' (wz 21) (wz 1) (wz STDERR_FILE) a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m)
    (TISL (wz 0x856ec) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros SC SH SL MI.
  destruct SC as (G1 & G2). unfold GOT_STDERR, STDERR_VAR, STDERR_FILE, e_fwrite in *.
  shad_lit SH.
  unfold SHB in *.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_false.
  lstep. lstep. lstep. lstep. lstep. lstep.
  apply evt_done. eexists. split; reflexivity.
Qed.

Lemma tdi_wJ0 : forall (U : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TISL (wz 0x85760) (wz 0x856b4) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x856b4)) (wz 0x856b4) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. ret_pc_lit.
  repeat (first [solve [apply evt_done; reflexivity] | if_true | if_false | lstep]).
Qed.

Lemma tdi_wJ2 : forall (U : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (spa + 16) [C8 (wz SHB); C8 (wz Fr)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = TISL (wz 0x85760) (wz 0x85720) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x85720)) (wz 0x85720) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz ZDH_B3) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros SL MI.
  ret_pc_lit.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep.
  apply evt_done. reflexivity.
Qed.

Lemma tdi_wJ3 : forall (U : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (fun ms => ms = TISL (wz 0x85760) (wz 0x85914) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m)
    (TISL (ret_pc (wz 0x85914)) (wz 0x85914) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. ret_pc_lit.
  repeat (first [solve [apply evt_done; reflexivity] | if_true | if_false | lstep]).
Qed.

Lemma tdi_wE1a : forall (U : Z) (cs : list cell) (js2 : list byte) (h0 : word) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  cs = tdi_sh0 -> rw_cells bsegs m (shad Fr) cs -> rw_cells bsegs m (shad Fr + 24) [CB 8 js2] -> rw_cells bsegs m Fr [C8 h0] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a0' : word),
      ms = TISL (wz 0x85830) x1 t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m'
      /\ munch [(shad Fr, shad Fr + 32); (Fr, Fr + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (TISL (wz 0x85760) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros CS SH0 SH2 HDR MI. subst cs.
  unfold tdi_sh0, shad, SHB in *.
  replace (Fr / 8 + 2147450880 + 24) with (Fr / 8 + 2147450904) in SH2 by lia.
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : SEGTOP_A <= Fr / 8 + 2147450880) by (unfold SEGTOP_A; Z.div_mod_to_equations; lia). unfold SEGTOP_A in SEPD.
  pose proof (munch_refl [(Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 32); (Fr, Fr + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  zhide.
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  lstep. lstep. lstep.
  lstep. if_false.
  lstep.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [first [exact MU | replace (Fr / 8 + 2147450912) with (Fr / 8 + 2147450880 + 32) by lia; exact MU]|].
  split; [exact WM|]. assumption.
Qed.

Lemma tdi_wE1b : forall (U fl : Z) (x : byte) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < fl < 2^47 -> ro_cells bsegs m (Fr + 248) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 x] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = TISL (wz 0x8589c) x1 t0 t1 t2 (wz fl) a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)])
    (TISL (wz 0x85830) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros FL0 FLP FLC MI.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide.
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; assumption.
Qed.

Lemma tdi_wE2 : forall (U : Z) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  rw_cells bsegs m (usp + -104) (tdi_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) -> mem_inv bsegs m ->
  evt bsegs (fun ms => ret_st cra (wz usp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m ms)
    (TISL (wz 0x8589c) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) U t3 t4 t5 t6 F fc m).
Proof using F0 F64 FSEG FH SPA USP SEPS CL0.
  intros until m. intros FR MI. unfold tdi_saved in FR.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zhide.
  lstep. lstep. do 13 lstep. lstep. lstep.
  apply evt_done. unfold ret_st. do 16 eexists.
  replace (usp + -160 + 160) with usp by lia. reflexivity.
Qed.

End Mid.
