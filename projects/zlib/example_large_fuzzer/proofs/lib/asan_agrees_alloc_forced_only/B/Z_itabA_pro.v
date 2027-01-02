(* reloc-zl14c ef99fb4c1caf5ae437f57883e43a7177 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_itabA_pro () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_constsC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface>e_stack_mallocC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8entry_stI47Corelib4Init9Datatypes4prod00K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_itabA_pro9itA_savedI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewK47Corelib4Init9Datatypes6option02I47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:wmono_reflC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame9stk_carveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacArw_cells_split_CBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac;mk_CB_cellsC56Stdlib6ZArith6BinInt1Z7compareC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit6zal_exC56Stdlib6ZArith6BinInt1Z3mulC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC45stdpp9bitvector;definitions6bv_addC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFastAsf_store8_direct0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_writeC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacAstore_ub_of_boundC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zsepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac:zsep_storeI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zinsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast=munch_write_nC56Stdlib6ZArith6BinInt1Z7add_0_rC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_andiC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_andiK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@Z_to_bv_lit_selfC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_load_goalC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem4sx32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem@sext_extract_le4K4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_symK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast:sf_transMRC47Corelib5Lists7ListDef6firstnK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit8land_m32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast:sf_evt_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega7EnvRing5PExpr03C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K4ELinuxProcessSemantics5Riscv5Instr5instr07C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memK4ELinuxProcessSemantics5Riscv3Sem4core01C47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step4ztgtK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac@ro_cells_frame_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_store8_directC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@ro_cells_read_atK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6LayoutOg_shadow_memory_dynamic_addressC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout@g_GOT_detect_uarC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6LayoutOg_detect_stack_use_after_returnI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00K46Stdlib9micromega=RingMicromega3Op201K4ELinuxProcessSemantics5Riscv5Instr5aluop01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1N01K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6LayoutHg_GOT_shadow_offset_cellC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_itabA_pro@ZA_INFLATE_TABLEI47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes:comparison00C4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init5Logic5False00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState:interp_effC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;lift_resultC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState8step_genC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z7eqb_neqC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_luiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5b_luiK4ELinuxProcessSemantics5Riscv5Instr5instr01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_srliC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7v_addiwC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>store_bytes_1'K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac9store_ctxK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5wdesc01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac>munch_write_wdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit7le1_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac@rw_cells_frame_sC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step=wa_of_Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_store_goalC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac6wds_okK4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K47Corelib4Init9Datatypes:comparison02K4ELinuxProcessSemantics5Riscv5Instr5aluop07I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5wdesc00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=e_asan_memsetc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_itabA_pro7itA_sh0".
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

Definition ZA_INFLATE_TABLE : Z := 0xa51bc.

Definition itA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition itA_j14 (j : list byte) : list cell := mk_CB_cells [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat j.

Lemma itA_wA0 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 256 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j16 j17 j18 : list byte),
      ms = entry_st (wz 0xa5240) (wz (usp + -256)) gp tp t0 t1 t2 (wz usp) (wz (usp + -256))
             (wz 160) a1' a2' a3 a4 a5 a6 a7 s2 a4 (wz SHB) a5 a1 a0 s8 a2 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 256, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -256)
      /\ rw_cells bsegs m1 (usp + -256) ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8; CB 8 j9; CB 8 j10; CB 8 j11; CB 8 j12; CB 8 j13; CB 8 j14; C8 a3; CB 8 j16; CB 8 j17; CB 8 j18]
                                        ++ itA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_INFLATE_TABLE m).
Proof.
  (* a tactic walk, replacing the 1.3.1 replay *)
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_INFLATE_TABLE, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, itA_saved in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 256%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 256 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -256)) by lia. replace (32 * ((usp + -256) / 32)) with (usp + -256) by (Z.div_mod_to_equations; lia).
  do 6 lstep.
  do 4 xstep.

  clear G1 G3. xstep. clear G4.
  xsteps_to 0x413e4%Z.
  apply evt_done. do 20 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma itA_wA16 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 272 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (j0 j1 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j16 j17 j18 j19 j20 : list byte),
      ms = entry_st (wz 0xa5240) (wz (usp + -272)) gp tp t0 t1 t2 (wz usp) (wz (usp + -272))
             (wz 160) a1' a2' a3 a4 a5 a6 a7 s2 a4 (wz SHB) a5 a1 a0 s8 a2 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 272, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -272)
      /\ rw_cells bsegs m1 (usp + -272) ([CB 8 j0; CB 8 j1; C8 (wz 0); CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8; CB 8 j9; CB 8 j10; CB 8 j11; CB 8 j12; CB 8 j13; CB 8 j14; C8 a3;
                                         CB 8 j16; CB 8 j17; CB 8 j18; CB 8 j19; CB 8 j20]
                                        ++ itA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_INFLATE_TABLE m).
Proof.
  (* a tactic walk, replacing the 1.3.1 replay *)
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_INFLATE_TABLE, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, itA_saved in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 272, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 272%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 272 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -256)) by lia. replace (32 * ((usp + -256) / 32)) with (usp + -272) by (Z.div_mod_to_equations; lia).
  do 6 lstep.
  do 4 xstep.
  clear G1 G3. xstep. clear G4.
  xsteps_to 0x413e4%Z.
  apply evt_done. do 22 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Definition itA_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

Lemma itA_wB : forall (usp spa Fr : Z) (jh js jsl : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x61d000 <= Fr -> Fr mod 64 = 0 -> (Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 256 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 256 <= spa ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (shad Fr) [CB 32 js] -> rw_cells bsegs m (spa + 144) [CB 8 jsl] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (h0 h1 h2 : word) (js2 : list byte),
      ms = entry_st (wz 0xa5318) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 32)) (wz 0) (wz 32) a3 a4 a5 a6 a7
             (wz Fr) s3 (wz SHB) s5 s6 s7 (wz (Fr + 32)) s9 (wz (shad Fr)) (wz Fr) t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 20); (spa + 144, spa + 152)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 h0; C8 h1; C8 h2] /\ rw_cells bsegs m' (shad Fr) (itA_sh0 ++ [CB 12 js2]) /\ rw_cells bsegs m' (spa + 144) [C8 (wz Fr)])
    (MS (mkR (wz 0xa5240) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             s2 s3 (wz SHB) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz 0xa5240)) fc None m (seg_rom bsegs)).
Proof.
  (* a tactic walk, replacing the 1.3.1 replay *)
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS HDR SHF SLOT MI.
  unfold entry_st, e_asan_memset, itA_sh0 in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 20); (spa + 144, spa + 152)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0xa5240)) with (wz 0xa5240) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (Z.div_mod_to_equations; lia).
  assert (SEPD : 6264456 <= Fr / 8 + 2147450880) by (Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  apply (rw_cells_split_CB bsegs _ _ [] 32 _ [] [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 12]%nat) in SHF; [| reflexivity]. cbn [mk_CB_cells app] in SHF.
  zhide.
  lstep. lstep. lstep. if_true.
  lstep. lstep. lstep. lstep. lstep. lstep. rewrite E3. lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep. lstep.
  ls. ls. ls. ls. lstep. ls. ls. ls. ls. lstep. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls. ls.
  lstep. lstep. lstep.
  xsteps_to 0x55d48%Z.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [replace (Fr / 8 + 2147450900) with (Fr / 8 + 2147450880 + 20) by lia; exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; [cbn [app]; eassumption| assumption].
Qed.
