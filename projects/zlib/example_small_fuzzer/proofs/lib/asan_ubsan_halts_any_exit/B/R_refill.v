                                                  


(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_small R_m2s R_cache_defs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_refill () := "C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs7pc_addrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs8pc_cellsC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs4T_okC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init9Datatypes4prod00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill=refill_A_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs6cacheTC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame9stk_carveI47Corelib4Init5Logic2ex00K47Corelib7Numbers7BinNums1Z03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill6zal_exC45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesK4ELinuxProcessSemantics5Riscv3Sem4core01K47Corelib4Init9Datatypes4prod01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cb_splitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill5zhnd1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill3zszC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill2qdK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill2ztC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega7EnvRing5PExpr07C47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le8C47Corelib4Init5Logic8eq_ind_rK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill1K01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill2qiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill<qstore_ctx_iC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill6qstoreC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega7EnvRing5PExpr05I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill1YC47Corelib4Init5Logic5proj1C47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill7qzsep_sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill=qrw_cells_fraC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill1qC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill7qzins_sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill:qmunch_wriC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill8qstk_wriC56Stdlib6ZArith6BinInt1Z7add_0_rK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4sx32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_srliwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv7Prelude4zextC4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_srliwK4ELinuxProcessSemantics5Riscv5Instr5instr0<C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC56Stdlib6ZArith6BinInt1Z9add_assocC45stdpp9bitvector;definitions7bv_wrapK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs<srliw1_smallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7R_small<sx32_small_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega6VarMap1t03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsK46Stdlib9micromega7EnvRing5PExpr03C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepArw_cells_cb_splitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>rw_cells_writeC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init5Logic3and01K46Stdlib9micromega5Tauto8GFormula06C56Stdlib6ZArith6BinInt1Z6shiftrC45stdpp9bitvector;definitions8bv_swrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs6cstatsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs;img_hull_loC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs;img_hull_hiC46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00K46Stdlib9micromega=RingMicromega3Op203I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s>kHighShadowEndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B<R_cache_defs4INSTc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill<refill_entryK47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5aluop07c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill;refill_retBc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill9gfa_entryc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill=refill_B_postC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step=wa_of_Z_to_bvC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_4'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_store_goalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le4K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill2Wd01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill3qwdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill;qmunch_writC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8R_refill2Wd00C4ELinuxProcessSemantics5Riscv3Sem2w1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_refill ()) [] "h04__x1h11rh21Hh32Hkh47__arithh54__ffh66__sat0h78__varmaph85__with91kh:1qh;1xp;2p;3p;1p;4p;6p;8p;7g0000j28Tg000Lj22Tg000lj30Tg001Fj23Tg001cj27Tg002@j25Tg002]j2CTg003Nj21Tg003jj1=Tg004Jj1<Tg004jj2;Tg005Hj1:Tg005fj19Tg006Qj2LTg0074j2KTg007Wj44Tg008Bj1JTg008dj6ITg009Hj8BTg009lj2@Tg00:Nj2ATg00:hj2?Tg00;Tj3>Tg00<3j4DTg00<ej3ETg00=Fj6FTg00=bj4GTg00><j7HTf1R0g00>`R1g00??R2P2g00?_R3f0R4g00@?FHp=6g00@_R5g00A=R6f2R7'8f3R8,27=050P5f4R9f5R:/34/78505X:51589P51289159:,3:/749059X151C891168116:f6R;,2:,16[[g00A[R:#=%<:1;50%:5%95R:P1P2P2P3P51L56R<g00BGg00Bn,K5R=C4,6:%J2P:P1P2P2P3P5P=g00CSP<C4,6:EIGB1@:3P4P7g00D:R:g00DZR3'A1?47=0:3dA>560CDb5b7b8X051864A0506g00E:[[^05P4P;P8O2b4b69E89P7P4EFCGW2W3X15X;5W9o"). Qed.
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


Definition zhnd1 {T : Type} (x : T) : T := x.
Definition zsz {T : Type} (A : Z) (L : T) (e s : Z) : Prop := e = s.
Definition zt (A sT k : Z) : Prop := True.


Definition qd (P : Prop) : Prop := P.
Record K := QIB { qib_l : option Z; qib_h : option Z; qib_L : option Z; qib_U : option Z; qib_PQ : option (Z * Z) }.
Definition qopt (o : option Z) (P : Z -> Prop) : Prop := match o with Some z => P z | None => True end.
Definition qi (X lo hi : Z) (b : K) : Prop :=
  qopt (qib_l b) (fun l => lo = X + l)%Z /\ qopt (qib_h b) (fun h => hi = X + h)%Z /\
  qopt (qib_L b) (fun L => L <= lo)%Z /\ qopt (qib_U b) (fun U => hi <= U)%Z /\
  match qib_PQ b with Some (P, Q) => (hi <= P \/ Q <= lo)%Z | None => True end.
Record Wd := QWD { qwd_l : option Z; qwd_h : option Z; qwd_lo : option Z; qwd_hi : option Z }.
Definition qwd_ok (X lo hi : Z) (w : Wd) : Prop :=
  qopt (qwd_l w) (fun l => lo = X + l)%Z /\ qopt (qwd_h w) (fun h => hi = X + h)%Z /\
  qopt (qwd_lo w) (fun v => lo = v)%Z /\ qopt (qwd_hi w) (fun v => hi = v)%Z.
Fixpoint qwd (X : Z) (W : list ivl) (D : list Wd) : Prop :=
  match W, D with
  | [], [] => True
  | (lo, hi) :: W', w :: D' => qwd_ok X lo hi w /\ qwd X W' D'
  | _, _ => False
  end.
Definition qchk1 (w : Wd) (b : K) (n : Z) : bool :=
  orb (match qib_l b, qwd_l w, qwd_h w with
       | Some d, Some l, Some h => andb (Z.leb l d) (Z.leb (d + n) h)
       | _, _, _ => false
       end)
      (match qib_L b, qib_U b, qwd_lo w, qwd_hi w with
       | Some L, Some U, Some lo, Some hi => andb (Z.leb lo L) (Z.leb U hi)
       | _, _, _, _ => false
       end).
Fixpoint qchk (D : list Wd) (b : K) (n : Z) : bool :=
  match D with [] => false | w :: D' => orb (qchk1 w b n) (qchk D' b n) end.
Definition qstore (a n X : Z) (b : K) : Prop :=
  (0 <= a)%Z /\ (a + n <= 2^64)%Z /\ qi X a (a + n) b.
Lemma qstore_ctx_i : forall a n X b,
  (0 <= a)%Z -> (a + n <= 2^64)%Z -> qi X a (a + n) b -> qstore a n X b.
Proof. intros a n X b H1 H2 H3. exact (conj H1 (conj H2 H3)). Qed.

Definition q (W : list ivl) (A sT : Z) : Prop := inside W A sT.
Definition Y (A sT A2 s2 : Z) : Prop := (A2 + s2 <= A \/ A + sT <= A2).
Lemma qzsep_s : forall A sT A2 s2 k n,
  Y A sT A2 s2 -> andb (0 <=? k) (k + n <=? sT) = true -> (A2 + s2 <= A + k \/ A + k + n <= A2).
Proof.
  intros A sT A2 s2 k n H Hb. apply Bool.andb_true_iff in Hb as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. unfold Y in H. lia.
Qed.

Lemma qinside_sub : forall W A sT k n, inside W A sT -> (0 <= k)%Z -> (k + n <= sT)%Z -> inside W (A + k) n.
Proof.
  induction W as [|[lo hi] W' IH]; intros A sT k n H Hk Hkn; simpl in H |- *.
  - contradiction.
  - destruct H as [[H1 H2] | H].
    + left. split; lia.
    + right. exact (IH A sT k n H Hk Hkn).
Qed.
Lemma qzins_s : forall W A sT k n, q W A sT -> andb (0 <=? k) (k + n <=? sT) = true -> inside W (A + k) n.
Proof.
  intros W A sT k n H Hb. apply Bool.andb_true_iff in Hb as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. exact (qinside_sub W A sT k n H H1 H2).
Qed.

Lemma qchk_sound : forall W D X a n b, qwd X W D -> qi X a (a + n) b -> qchk D b n = true -> inside W a n.
Proof.
  induction W as [|[lo hi] W' IH]; intros D X a n b Hw Hi Hc.
  - destruct D as [|w D']; simpl in *; first [contradiction | discriminate].
  - destruct D as [|w D']; simpl in *.
    + first [contradiction | discriminate].
    + destruct Hw as [Hwd Hw'].
      assert (Hi0 := Hi).
      destruct w as [wl wh wlo whi], b as [bl bh bL bU bPQ].
      apply Bool.orb_true_iff in Hc as [Hc | Hc].
      * unfold qchk1 in Hc. simpl in Hc.
        apply Bool.orb_true_iff in Hc as [Hc | Hc].
        -- left. unfold qwd_ok, qopt in Hwd. simpl in Hwd.
           unfold qi, qopt in Hi0. simpl in Hi0.
           destruct Hwd as [Hwl [Hwh _]]. destruct Hi0 as [Hbl _].
           destruct bl as [d|], wl as [l|], wh as [h|]; simpl in *; try discriminate.
           apply Bool.andb_true_iff in Hc as [Hc1 Hc2]. apply Z.leb_le in Hc1. apply Z.leb_le in Hc2.
           split; lia.
        -- left. unfold qwd_ok, qopt in Hwd. simpl in Hwd.
           unfold qi, qopt in Hi0. simpl in Hi0.
           destruct Hwd as [_ [_ [Hwlo Hwhi]]]. destruct Hi0 as [_ [_ [HbL [HbU _]]]].
           destruct bL as [L|], bU as [U|], wlo as [lo'|], whi as [hi'|]; simpl in *; try discriminate.
           apply Bool.andb_true_iff in Hc as [Hc1 Hc2]. apply Z.leb_le in Hc1. apply Z.leb_le in Hc2.
           split; lia.
      * right. exact (IH _ _ _ _ _ Hw' Hi0 Hc).
Qed.

Lemma qmunch_wri : forall W m0 m a bs X b,
  qstore a (Z.of_nat (length bs)) X b -> munch W m0 m -> inside W a (Z.of_nat (length bs)) ->
  munch W m0 (write_to_mem m (wa a) bs).
Proof.
  intros W m0 m a bs X b [H1 [H2 _]] Hm Hi.
  exact (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Frame.munch_write W m0 m a bs Hm H1 H2 Hi).
Qed.

Lemma qmunch_writ : forall W m0 m a bs X b D,
  qstore a (Z.of_nat (length bs)) X b -> qwd X W D -> munch W m0 m ->
  qchk D b (Z.of_nat (length bs)) = true ->
  munch W m0 (write_to_mem m (wa a) bs).
Proof.
  intros W m0 m a bs X b D Hs Hw Hm Hc.
  destruct Hs as [Ha [Hl Hq]].
  exact (qmunch_wri W m0 m a bs X b (conj Ha (conj Hl Hq)) Hm (qchk_sound W D X a (Z.of_nat (length bs)) b Hw Hq Hc)).
Qed.


Section QS.
Variable segs : list Segment.

Lemma qstk_wri : forall m lo hi a bs X b,
  qstore a (Z.of_nat (length bs)) X b -> stk segs m lo hi -> stk segs (write_to_mem m (wa a) bs) lo hi.
Proof.
  intros m lo hi a bs X b [H1 [H2 _]] Hs.
  exact (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Frame.stk_write segs m lo hi a bs Hs H1 H2).
Qed.

Lemma qrw_cells_fra : forall m a bs (n : Z) A cs (s : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsz A cs (Z.of_nat (cells_size cs)) s ->
  rw_cells segs m A cs -> (A + s <= a \/ a + n <= A) -> rw_cells segs (write_to_mem m (wa a) bs) A cs.
Proof.
  intros m a bs n A cs s Hn Ha Hl Hz Hrw Hsep. subst n. unfold zsz in Hz. rewrite <- Hz in Hsep.
  exact (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.rw_cells_frame segs m A cs a bs Hrw Ha Hl Hsep).
Qed.
End QS.
Notation mem := (word -> option byte).

Definition refill_entry : Z := 0x3a864.
Definition refill_retB : Z := 0x3a8a4.
Definition gfa_entry : Z := 0x3a964.

Definition refill_A_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (T c P n lo : Z) (W : list (Z * Z)) (m : mem) (K : mem -> Prop) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (junk : list byte),
    ms' = MS (mkR (Z_to_bv 64 refill_retB) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0' t1' t2' (Z_to_bv 64 P) (Z_to_bv 64 n)
                  (Z_to_bv 64 INST) (Z_to_bv 64 (cstats T)) (Z_to_bv 64 c) (Z_to_bv 64 (P + 16)) (Z_to_bv 64 n) a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 gfa_entry) fc None m' (seg_rom bsegs)
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ rw_cells bsegs m' (bv_unsigned sp - 32) [CB 8 junk; C8 s1; C8 s0; C8 ra]
    /\ stk bsegs m' lo (bv_unsigned sp - 32)
    /\ K m'.

Lemma refill_A_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (ACEIL T c cnt mc cs lo : Z),
  (1 <= c <= 31)%Z ->
  pc_cells m (pc_addr T c) cnt mc cs -> (0 <= cnt < 2^31)%Z -> (1 <= mc < 2^31)%Z -> (0 <= cs < 2^63)%Z ->
  T_ok ACEIL T ->
  stk bsegs m lo (bv_unsigned sp) -> (ACEIL <= lo)%Z -> (kHighShadowEnd + 8 <= lo)%Z -> (lo <= bv_unsigned sp - 32)%Z ->
  (bv_unsigned sp <= 2^47)%Z ->
  mem_inv bsegs m ->
  evt bsegs (refill_A_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc T c (pc_addr T c) (mc / 2) lo
               [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m (fun m' => pc_cells m' (pc_addr T c) cnt mc cs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (cacheT T)) (Z_to_bv 64 (pc_addr T c)) (Z_to_bv 64 INST) (Z_to_bv 64 c)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 refill_entry) fc None m (seg_rom bsegs)).
Proof.
intros ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ACEIL T c cnt mc cs lo Hc Hpc Hcnt Hmc Hcs HT ST HA HK HL HSP MI.
unfold pc_cells in Hpc.
change (2^31)%Z with 2147483648%Z in Hcnt, Hmc.
change (2^63)%Z with 9223372036854775808%Z in Hcs.
unfold T_ok in HT; destruct HT as (HT1 & HT2 & HT3 & HT4 & HT5).
change (2^47)%Z with 140737488355328%Z in HSP, HT4.
unfold pc_addr in *.
carve_frame 32%nat ST.
pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)]%Z m) as MU.
pose proof (wmono_refl bsegs m) as WM.
Local Ltac sh := lazymatch goal with |- ?g => fail 0 g end.
repeat zstep.
Local Ltac sh2 := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => fail 0 pc end.
assert (Eb : bv_eqb (Z_to_bv 64 mc) (Z_to_bv 64 0) = false).
{ apply OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Common.PropExec.bv_eqb_neq. intro H. apply (f_equal bv_unsigned) in H.
  first [ rewrite !bv_unsigned_Z_to_bv in H | rewrite !Z_to_bv_unsigned in H | unfold Z_to_bv in H ].
  unfold bv_wrap in H. rewrite !Z.mod_small in H by (split; [lia | change (bv_modulus 64) with 18446744073709551616%Z; lia]). lia. }
rewrite (sx32_small_A mc) by lia. rewrite Eb. cbv iota.
repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 239972) _ _ _ _) => fail | _ => zstep end).
rewrite (srliw1_small mc) by lia.
replace (cacheT T + 2560)%Z with (cstats T) by (unfold cacheT, cstats; lia).
apply evt_done. unfold refill_A_post.
do 11 eexists. exists (firstn 8 (firstn 16 (firstn 24 junk))).
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
all: try reflexivity.
all: try assumption.
all: try (unfold pc_cells; assumption).
all: lazymatch goal with |- ?g => let n := numgoals in fail 0 n g end.
Qed.

Definition refill_B_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P n mc cs lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(P, P + 4); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ pc_cells m' P n mc cs
    /\ stk bsegs m' lo (bv_unsigned sp).

Lemma refill_B_spec : forall ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (s0o s1o : word) (junk : list byte) (ACEIL T c P n cnt mc cs lo : Z),
  (1 <= c <= 31)%Z -> P = pc_addr T c ->
  pc_cells m P cnt mc cs -> (0 <= cnt < 2^31)%Z -> (0 <= n < 2^31)%Z -> (0 <= mc < 2^31)%Z -> (0 <= cs < 2^63)%Z ->
  T_ok ACEIL T ->
  rw_cells bsegs m (bv_unsigned sp - 32) [CB 8 junk; C8 s1o; C8 s0o; C8 ra] ->
  stk bsegs m lo (bv_unsigned sp - 32) -> (ACEIL <= lo)%Z -> (kHighShadowEnd + 8 <= lo)%Z -> (lo <= bv_unsigned sp - 32)%Z ->
  (bv_unsigned sp <= 2^47)%Z ->
  mem_inv bsegs m ->
  evt bsegs (refill_B_post ra sp gp tp s0o s1o s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P n mc cs lo m)
    (MS (mkR (Z_to_bv 64 refill_retB) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0 t1 t2 (Z_to_bv 64 P) (Z_to_bv 64 n)
             (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 refill_retB) fc None m (seg_rom bsegs)).
Proof.
ltac2:(KReplay.run1 (kr_t_R_refill ()) [] "p'0h02m'h13t6'h23t5'h33t4'h43t3'h54__x1h63a7'h71Hh83a6'h93a5'h:1xi001xh;3a4'h<1bh=7__arithh>4__p1h?7__sat13h@3a3'hA1zhB4__ffhC8__varmaphD5__withE3a2'hF4__x2hG3a1'hH2FRhI3HB0hJ2SThK7__sat12hL1nhM3sfEhN1thO3t2'hP1yhQ2HahR2MIhS2MUhT2WMhU4__p2hV4__x3hW4__x4hX4__x5hY4__x6hZ4dHa0h[1mh\1qh]3t1'h^3zhSh_5ACEILh`2CHha2EPhb1Fhc2HBhd3HLOhe4HLO2hf4HLOHhg3HSPhh2HThi3HT1hj3HT2hk3HT3hl3HT4hm3HT5hn2Hcho4Hcnthp3Hcshq3Hmchr2Hnhs3Hzqht1Phu2PChv1Thw2a1hx2a2hy2a3hz2a4h{2a5h|2a6h}2a7h~2bsi011ci023cnti032csi044cstri053dHai063dHdi073dHli084dHl0i093dSCi0:3dWDi0;9diet_hulli0<1ei0=2fci0>2gpi0?4junki0@1li0A2loi0B2m0i0C2mci0D1oi0E2rai0F3s0oi0G3s10i0H3s11i0I3s1oi0J2s2i0K2s3i0L2s4i0M2s5i0N2s6i0O2s7i0P2s8i0Q2s9i0R2spi0S2t0i0T3t0'i0U2t1i0V2t2i0W2t3i0X2t4i0Y2t5i0Z2t6i0[2tpi0\3zhBi0]3zhDi0^3zhLi0_4zhL0i0`4zhL1i0a4zhS0i0b3zhTi0c2zqp%0p%1p%2p&0p&1p&2p;1p;2p;5p;4p;Hp;Op;3p;7p;9p;6p;8p;<p;;p;:p;>p;Ip;Bg00EWj1<Tg00F<k104Tg00FZk10ZTg00G=j1MTg00Gbk22=Tg00HNk103Tg004Jk10_Tg00I0j1LTg003NR0j2;Tg00INk21@Tg00K0j5ITg00LSk20JTg0000j2aTg00M0R1j29Tg00MKk21hTg00[Sj1WTg00b`k20^Tg01HKj1wTg003jk10KTg02d=k40STg00Njj2:Tg02]>k20ETg000Lk20DTg001cR2j24Tg03T<lHSmI1KTg00SVj25Tg00T<lO=Tg008Bk10?Tg00UUk122Tg00P1k20dTg00OTj2QTg00W8k21yTg00XXk30HTg00Z3k21vTg00^<k20~Tg00:Nj28Tg00d<k51lTg001Fk20|Tg00ahR3j21Tg02@<k41[Tg00hPk11XTg00i=j22Tg00i_j40Tg02@hk30uTg00jLj76Tg000lj37k11jTg02kKj1sTg02lKj1oTg00fAk302Tg00mhj3UTg02AUm91CTg02C:k41BTg02D[k20RTg00=Fk609Tg02GUj4gTg00eYk20pTg02h;k20QTg03U`k40GTg02L\k10oTg00nMk20nTg01NDj3Ok20mk11ATg00\2R4j1RTg02m<j1\Tg025Vk10FTg01oSk10OTg015Hj6yTg03V`k30lTg03XBk80kTg0204k107Tg028Qk21?Tg01Igk10MTg03X_m<1>Tg01Umj6TTg03ZHk11=Tg013_k208Tg012:k306Tg03[kk51<Tg00kek41;Tg00oJk50BTg0103j4YTg010Sk20<Tg01;1k10ATg01<Qm;2<Tg01A9k20iTg01BUk11:Tg01D5k50hTg01EOk52;Tg01G2k119Tg01KBm:2:Tg030Vk727Tg01Lhk10gTg032?m;26Tg01OHk317Tg01Pfk325Tg00\Rk116Tg02aLk421Tg01R?k30eTg033bk60PTg01Rej4zTg00]0k21~Tg00]Xk31}Tg004jk20>Tg005Hk11{Tg005fk11zTg006Qk211Tg0074k200Tg009lk21xTg00:hk21wTg00;Tk31uTg00<3k41tTg00_^k40aTg01SLk31sTg01Sok201Tg03]Qk11pTg01VKk51oTg015fk61nTg02RGk31mTg035Sj4PTg01Wek40}Tg01Y>k71kTg01Zak41iTg01\>k11gTg01\cj2xTg01]Lk21fTg01^5k31eTg01^^k30;Tg01_Gk21dTg01`3j3VTg00^]k11cTg00_;k30yTg01`Sk31bTg007Wk40]Tg035nk71aTg01a6k20tTg01aPk41`Tg01bhk30wTg01cCk31_Tg01c^k81^Tg01e<m>1]Tg03^ok40vTg03`Jk31YTg03adm<1WTg01lSk61VTg01n4m:1TTg022Uk11STg023Uk41RTg02=dk50YTg03cFk40\Tg017bk50XTg03dem:0VTg02>Tm;0WTg02gSk30sTg00flk31QTg02i]k41PTg02Pfk50zTg03fMk20{Tg03g2k30=Tg03gWj1CTg03i4k11OTg03jYk31NTg03kEk81MTg02c:m<0UTg00=bk40TTg02W?k41JTg03lfk11ITg02[ek410Tg02^Yk31HTg02`1k318Tg02f=k20rTg02g0k312Tg02jIk21GTg02aom<0qTg02bTmB14Tg00><k715Tg034Kk61FTg034ok723Tg02eZk324Tg009Hk81ETg02c_k41DTg02=8k528Tg039:mB29Tf0R5#M#Mp>0If2R6f1R7';/95p=_g00@_R8?775p=Eg00A=R9/;5p=?%M5#Lp=d1:67/Q5p=c%W5#Wp>1Ug03A0R:%w7;V5p=hAV:759V:6p>0@g03:^R;P6P7P5H10p={1467/;5p=J%<5#<p=@%<5Tf1#Lp=`A7859p>0Cg03<:,;7g03=`/;5+0tp=f1975,96p>0jf3R<1:67/Q5'5p=nf7R=f6R>f5R?f4R@P<P6P7P5F661H;p=[P8P8P6P7CY=V<5p>1|P8P8P<1467CY=V@5p=GB18;75p>0`1459p=X%M5#<p=D%<5#<#<#Mp=i%<5#Mp=p20r75:12<6p=FP>P?P@P<P6C0P7P5C0p=3P@P<1267P5C0p=B21G;5p=vg00D:RAg03C8RB775p=Zg03CXS00P8P7P5CYp=tg03DDS0100<5p=u1885p=>1475,56p=e12:5p=~%L5-0r7:12<6p=^1575,26p>05%W5#W#W#Wp=}1575$07p>0Lg03?jRCP8P8P8P4P4P<P6P7g03JKRDP9P5N<0qp>20P8P8P8P8P8P8P2P5P7P6P2P<P@P?P>P=P9f8RENB14p>13P8P8P0P?P0P@P9P9P<P6P7P5N<0Up>0fPCP8P8P8P4P4P?P@P<P6P7P5N<0qp>0NP8P8P8P8P8P8P2P5P7P6P2P<P@P?P>P=PEf9S02NB14p=bP8P8P0P=P0P>P?P@P<P6P7P5N<0Up>0:P6g00>`S03g00??R0P0g00?_R2P8P7g03@IP5H0]g00@?R4K15p=]P7Q03P0P0P2P5J1Fp>0cP6Q03P0P0P2P7P5K23p>0bB24875p=kP<Q03P0P0P2P6P7P5L1Ep=j21185p=m&075$0gp=lP8P6P7P5H1Dp=|P7Q03P0P0P2P5P4K15p>0xP8P8P?P@CYP8P8P6P7CY=V<55V>p>1\AV6759V@<p>1ZP8P81Q<6P7CY=V@5p=Hg03Klg00DZS04P6P7P5I28p>0[P>P?P@P<P6P7P5C0C0p=AB18;>?P;P6P7P5H10,9<,9@'9p=KQ01?7?@B0H<67/95'9p=NQ01?775p>1LP8P8P61475CYp>1qAV@<6@0H75p>1rP>P?P@P<P6P7P5H0TH0Tp=rP;P5P7P6P<P@P?P>P=PEQ02f:S05f;S06f<S07f=S08f>S09f?S0:f@S0;NB29p=qg00BnR4#<RF#<RG#<RH#<S0<#<RI#<S0=$04RJ$0ZRK%MFRL$04RM02=K&04IRN$0ZS0>&04H$0ZRO$03\KRP&0_OS0?%L4S0@%M4S0A#MRQ$0IRR#LS0B,;>S0C7_>21@E=,E>Q09P=P?P@P<DI%?>%LFRSQ0B+0JRT,a>'9%?E1aET'9%?=RU1a=T'9%dR-0JS,a=,9UQ0:Q09+1hP;fDS0DfaS0E%LIRI5cJ%WDS0F#WS0G#WS0H#WRU#WS0I#W$1US0JfAS0K+0^fBS0L#wfCS0MfbRR&0K:S0N'h'h40@H0SfES0OQ02AcJRI3{Q0LQ05';g03Eg%LHS0PQ063JQ07feRH=cJI';ffRT,:J&0IL#d-0JSRV';fJRW-0E;P1fFRX,a9Q0=#<S0Q#<S0R#<#@R TP g00EWg00EWg00EWg00EWg00EWg00EWg00EWg00EWg00EWg00EWg00EWg00EWg00BnO1O1O1O1O1O1O1O1O1O1O1O1M2`RY-0DX$0C14XYRZfGS0S';Q0S1fZX7_V40jfjRZfiS0TfhR[fgR\fKR]PWf\R^f[S0UfZS0VfYS0WfXS0XfWS0YfVR_fUR`fTS0ZfSS0[fNRafMRbQ0OQ0DQ0LQ0KQ0;fLRcMHSg03Q:,5JS0\PJPJQ0TPICnP[P\PTPHfdRdQ0O,5JQ0D,5JQ0@,5JRefcRfPRQ0Ef`S0]f_S0^f^S0_f]S0`P^Q0UQ0VQ0WQ0XQ0YP_P`Q0ZQ0[fRRgfQS0afPS0bfOS0cMO=PaQ0\Pb&0?KRhPc&22;RiG[P=fHS0d,a9fIRj00DY$0C14jYRk/;W1fkj9_WV40jP120DWY$0C14WYRk1fkW9_]V7_]fnRkfmRlflS0efkS0fQ0cPaQ0]Q0^Q0_Q0`P^Q0UQ0VQ0WQ0XQ0YPgQ0aPjQ0dPXQ0OQ0DQ0bMHSQ0\PJPJPlPICnQ0eQ0fPZQ0TP[15JjQ0d,5JPeP\PTPHPdPfPRQ0EQ0]Q0^Q0_Q0`P^Q0UQ0VQ0WQ0XQ0YP_P`Q0ZQ0[MO=PgQ0\Q0aPhQ0bPiG[P520DcY$0C14bYRX1fXb9_aV7_aP114aYRXQ0c';Q0c1fXa7_VfrS0gfqRXfpRmfoRnQ0[PgPdPfPRQ0EQ0]Q0^Q0_Q0`P^Q0UP_P`PbPcPWPjQ0dQ0ZMHSQ0\PJPJPXPICnPmPnPkPlQ0e15Jb15JcPeQ0fPZQ0TP[P\PTPHPdPfPRQ0EQ0]Q0^Q0_Q0`P^Q0UQ0VQ0WQ0XQ0YMO=P_Q0\P`PhQ0ZPiG[P5Q0bQ0a7JYQ0a/4YQ0a'f9_gVP1Q0[/;V14gY/fgfvS0hfuRgftS0ifsS0jQ0YP_P[P\PTPHPdPfPRQ0EQ0]Q0^Q0VQ0WQ0aQ0bPaPbPcQ0XMHSQ0\PJPJPgPICnQ0iQ0jQ0gPXPmQ0a,5JQ0b,5JPePnPkPlQ0eQ0fPZQ0TP[P\PTPHPdPfPRQ0EQ0]Q0^Q0_Q0`P^Q0UMO=Q0VQ0\Q0WPhQ0XPiG[P51;`V14`Y/f`20d88RVQ0ZQ0Z%LGRcPVfxS0k,:JRa/QIS0lPa&0KVRaH1|DGR1Q0U+1yQ0UQ0U60H121v;^20`^^PYQ0XP9g03KFS0m20~9Y'81a9YeQ06I1lQ0W20|Y5#XR1'EX\8,18P3P8Q0V/E1X\8f}R3f|Rjf{S0nfzRWQ0_Q0`PnPkPlQ0eQ0fPZQ0TP[P\PTQ0EQ0]Q0XQ0YP`Q0ZQ0[Q0^MHS%<Q#D#D#iS0o#pRQ#<R`#@R TP g00EWg00EWg00G=g00G=g00G=g00G=g00EWg00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00EWg00EWg00G=g00EWg00EWg00G=g00EWg00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2`S0p,5JRoPJPJPjPICnQ0nPWfyRpQ0kfwS0qQ0X,5JS0rQ0Y,5JPeQ0hPgQ0iQ0jQ0gPXPmPnPkPlQ0eQ0fPZQ0TP[P\PTPHPdPfPRMO=Q0EPoQ0]PhQ0^PiG[P51E^1p+01AR1p+01@Rqf~RrP3Q0EQ0]Q0gPXPmPnPkPlQ0eQ0fPZQ0TPdPfQ0UQ0VQ0XQ0YP_PRMHSPoPJPJPqPICnRsPrP3PjQ0nPWQ0U,5JRtQ0V,5JS0sPePpQ0kQ0qQ0hPgQ0iQ0jQ0gPXPmPnPkPlQ0eQ0fPZQ0TP[P\PTPHMO=PdPoPfPhPRPiPN%<LS0t#<#@S0u#<#D#@$0I#i#dRLPNPLCFRLg03O7PMQ0t#LRuPMPuCFPMP9PMP9CFQ0A#<S0v#MS0w$04RuQ0PPuQ0PCFRvH1[RwPcPKPKPKPKPKPK&1XKRx12KHPx12KgS0xPxF312KWS0yPKPxPKPlPxDBS0z12KrS0{PKPKPx12KXPx12KpS0|PKPxPKQ0TPxDBF3S0}F312KoS0~PKPKPKPxPKQ0jPxDBS10Q0s,2KPKPxPKQ0fPxDBRy12KjS11PKPKPxPKPnPxDBS12Q0q,2KS13PKPxPKP\PxDBS14C0S15F3PhPKPKPKPKPxPKQ0iPxDBS1612KtPKPxPKQ0ePxDBS1712K3S18PKPKPxPKPmPxDBS19Q0k,2KS1:PKPxPKP[PxDBS1;C0S1<F3S1=PKPsPKPKPKPxPKQ0gPxDBS1>12KeRsPKPxPKPZPxDBS1?Q0n,2KS1@PKPKPxPKPkPxDBRzQ0h,2KR{PKPxPKPTPxDBS1AC0F3DBF3PdPAPK15J9R|:0uJeS1B%MQS1C#@R TP g00EWg00EWg00G=g00EWg00EWg00EWg00G=g00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00EWg00EWg00G=g00G=g00EWg00G=g00EWg00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2`RQ,5JS1D%D`R TP g00EWg00EWg00EWg00EWg00EWg00EWg00G=g00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2`R`,5JS1En0100000020000S1FPfPhPRPiF6Q0>$03R}Q0>/2LR~'8%vo=7}~d18ABS1G%sL#ZdQ0000d8S00$03R~Q001twc'2Rw'8%oL=7~wdPKPKPKPKPKQ1AP{PxC0Q1@Pz12KqS1APKQ1>Q0yQ1?C0S1?F3Q0~Q1=PhPKPKPKPKPxQ0xPxC0S0x15J^Rw,2KQ0zQ0{Q0}F3RLPKPJPJP1PICnPKPKQ10PsPyQ11Q15F3DBF3S15PHP5PdPhPfPiF6#uXPKPAPKg03Oi:0uJeB02uJv9UJo15JcS1=9UJon0100000020000Q1FQ1BQ0pPQP`PcPuPv%>Q%>`N91CH1BPAQ1BPBQ0@#>Q0@1:JeR`'ERQdPQP8Q0@1:J|R|-0R5#ZXA81889S0pA789|RQdPQP8P9Q0@00R5#ZXA8Q1GP|P5J09b7P`P5J09b720R`|#ZeQ1B#ZeCgQ1B97ABPAPBp+01CRBp+01BR|P1PqPfPRQ0iQ0jQ0gPXPmPnPkPlQ0eQ0fPTPHQ0`P^Q0VQ0WQ0XPdMHSS1FPKPKPKPKPKQ14Q13PxC0Q11Q1212K1S14PKQ10Q1@PyC0S10F3Q0~PLPhPKPKPKPKPxP{PxC0Q0`,5JR{,2KPzQ1AQ1?F3S1?PKPJPJP|PICnPKPKQ16PsQ17Q18Q1<F3DBF3S1<PTPAPKP5Q1DQ1En0100000020000PHPhPdPiG[X<APKQ0v#<S0v$04RzPzP9PzP9CFS1>+0pS1H-0Qw&03PRLPAPLP;PdP5PUH0G&0ow,:N-0nUS1I9Od5,2P&0?PRyn0100000020000Q0`%RDR`'4#\&0FwRQ5OdS1J,2PRv37X<KRuPKQ1H9eJ^PuP8P^PAPLP;Pd15J5S1KPUH0GQ1KQ1I5Od,2PPyn0100000020000=7LvXA8Q0?&0FtRuQ0?PAPLP;PdP{PUH0GAOd{5,2PPyn0100000020000=7LvY0@PAQ04PAPLP5AOd{QS1L,2PPyn0100000020000=7LvX<AQ0?PP14^`Ry#\RQ-0mf20mfwPuPuPKQ0?PP[S1M&1AfRoPoPQPwQ1M\K/8oPKPwPQP8Py%X^RoP^%>yS1MP8P^PoP8PoP^&0O^S1NCgS1OCgEy:0ly^CgL0kQ0?/8uL0kAOfQuS1PAOfwu57PPPQ1J12P5Q0_/4`#\&0F{5OH,2P57LZ0DP18LvQ1LP5J09b7P;PfPwPUH0GP;PfP^Q0s$07RvQ0W,5JS0s$07Q0rQ0N'h40@S0rPDPvPUPwQ0Z&03:S1L%~vRu'8Q1LQ0r01?D;7ue18CURu&0Mv97CUePKPQPwP8P^PoPyQ1OP8PyPoQ1MCgEy:0l^yCgN<1>ET&0ot,:N-0nURy&1=tETPoQ1NET1:JwQ1H5eJQ1H-08^ETQ1>:02zJS1N9UJwRoQ1>:06wzETP;PfPoPUPyI1<RyQ1P,2PRo57LePoPLe97LyQ1FQ1<PTQ1EPHPhPdPiPN%MGS1F#<#D#@Ry#p#@#@#i#i#dRLPNPLCFRLg03NKPMQ0PPMPyC^PMQ1F#LS1PPMQ1PCFQ1>H1;RyPcQ1<PTQ1DPHPhQ1JPiF6RoQ0>/2LRw,8}Q1E#v=7}wdQ1G%sL#ZdQ001tyc'2Ry,8~%oL=7~ydP;PiPdQ1N9UJ{PUQ1IQ1Jg03LXS1J00dPS1IQ1JPPPKPKPKPKPKQ1;Q1:PxC0Q18Q1912K|S19PKQ16Q11Q17C0F3Q0~Q1?PhPKPKPKPKPxQ13PxQ0_:05KJQ12F3Q14Q10AcJBI:05KJPKPKQ0xPsQ0zQ0{Q0}F3F3F3P\Q1EQ1=5UJPTPhI0BP5CY+0<X:P%uoRoP5&0AoN;2<&0_:R:&07tQ0sQ0N'h80@v+0iP:Q0<#LRv#>S0<P:Q0_P5&1:5#RS0sPvI0hP;PTQ0^P7Q0YI2;Q0^#?Q0^Q0J#}#}S0}#RS0zQ0=#LRt-0JSRo3J'9$19P5Q0]#?Q0]Q0z;Jo'9R{eP{P;P[Q0E/4`#\R{Q0]-0LJRyPbg03EKRbP;P[Q0EP<PDQ0^-0LJRL&0MyQ0WQ1L%~L'8&0ML,8CN:2:K27&0gy9O[{-0E;P;Q0TPRP@PDPyQ0E-0LJR{Q0VQ1L%~y'8PuPbN;26P;Q0T14R`#\&0g{3OPRB17@D{H0S20LJR:17?D-0i:P:Q0<P:PdP5Q0sPvI0hPbB25Hv9R{eP{14T`R{#?S0x%XTRu#?P5X:8Ry1;75$16XP8X:8RLQ0pP{PuPyPyPyP8P8g03?F1475H21#>X[8XL8S10PTPT%>TS12P`PyPy%R5S13#>X:CS1?Q0pH20S17N913J0f%?TRuQ0z,4TS16/;oR{'9AJTvo,9uS1:PuP{PuPyPvO1R{,4TRw/;op-0RQ/8uA7Quue:0euuPyPLQ16PwPyPyPyQ10PTPTQ12Q0zP{PyPyQ1?Q0}PvQ0<J0NS12M:bPoPo%>oS161EooeS1;L0:J0PP?CzQ1:21~StS1:1a9SS1<%?t1a9o[S1M[S1O%?SRwg03JjRuB1}St7UWQS0r%?o\u^QwS1QP7Q0m20~9S'8Q1<eO1S1<Q1Mg00A[S0m$0KS1RQ0m$0_S1S20>87S1T&1{8S1U&1z8Rw21189Rt20084S1V5]w20cw<S1W60bw&0?0S1XQ1V/ktS1Y9]wtCj21xw2S1ZP5P6Q04,8AS1[21w56Q0457AdB1u897H1tS04bBbCbDX58X>Q%?5/97%X7S1\#?[^58^>QP5Q0f?JvoQ0fP@O3b=b?bKb?bIH0aQ0xPCPU14[`RAQ13;JoXLC14\`RC%RUS13'4S0x/;oS1]%X\Rt/4cR4/;oPyPLQ0xP4PyPyPyQ10PCPtPyPyPyQ10P\P\%>\S0xP`Q17N913Q13PcPyPyQ1?PUPc%>cS13J0NM:bPoPoQ16L0:%?C%?tRtPyPLQ0pPCPyP9O1R4,4\PyPyPyQ10P\P\Q0xP`P4Q17M:bJ0fP5CzPt%?[RtQ0z,4[S0x/;oS16'9AJ[vo,9tS1^PtQ16Pt14[{S16/;o18QtA7Qtte:0ettPyPLQ0xQ16PyPyPyQ10P[P[%>[Q0zP{Q12M:bPoPoQ1;L0:J0PP=CzQ1^Q1:Q1OQ0rQ1QQ1<Q1MQ1RQ1SQ1TQ1UPwQ1WQ1V%mvS1^'k%mS>1s8JRt5]w60bwQ1XQ1Y%mc'k=]wtCjQ1ZQ04bBbCbDX58X>QAJ5vo,97Q1\?Jco[^58^>QP5%?lPlP@O3b=b?bKb?bIbZH0aQ1]e15JTRt$0F-01O&1ptET%lt-01O#R=JCoRCePC%>A%X[,EA$19&0?VRA&03V14Z`RCQ0T,5J#l-01O#RS1]PZ1289S1\128cS1Y&0?8RtPtPAI1oS1WP<P6%XZRA,ECQ1],4CS1614Zc'ES0x19uuS1_,9uS1`'9P7Q0xQ1`P814Cc14AcS0x149c,4ZS1aP8P8145cXN8PCPAP7J1nP8Q1aQ0xB1mZ9cCgEyPuQ1_PbPuPuPbPbCPS0xCPS1aCPCPPZPCQ16Q1WH0}eK1kPCQ1]PZQ1WH1iQ0J00^n%wmp+01QRCQ0N'h,hX40@-0i:P:%>IS1]P:AcJCIP5Q0sPII0h14l`S0sQ0e,5J#l-01O#RR:'4RA/;o%Xl?J:oS16PyPLPA14l4S1bPyP:O1RA'4PyPyPyQ10Q0sQ1bPyPyPyQ10PlPl%>lP`P4Q17M:bP:PA%>A1E:AeM:bPoPoQ1;L0:P?CzQ1614k`RA#?R:%Xk#?S16PyPLQ0pPA14k4PyPyPyQ10PkPk%>kP`P4Q17M:bJ0fP=CzQ16%?nR4Q0z,4nS16/;oS17'9AJnvo,94S0pP4Q17P414n{S17/;o18Q4A7Q44e:0e44PyPLQ16Q17PyPyPyQ10PnPn%>nQ0zP{Q12M:bPoPoQ1;L0:J0PQ09CzQ0p15Jn#lR{-01ORL$1g%RL#?Q1:Q1OQ0rQ1QQ1<Q1MQ0mQ0I,x81x8UQ0H,x8Q0G,x8Q0u#LRU-1f8Q0F,x861e81x8D60;860;860;860;860;8g03MA+1dQ1R3VQ1S20>8@20>8>&1c8S0m7|>7|620>8?Q0m7|>Q0m7|<7|7Q1UPwQ0t-008RDQ1V%mIS0t60y8S0F5]wQ1XPwQ1F-008RL=]wDQ1XPw2008GRG%mY'k=]wLQ1XPwP82008FS1Fg00CSS0uQ0w#<#@R TP g00EWg00EWg00EWg00EWg00G=g00EWg00G=g00BnO1O1O1O1O1O1O1M2`RF#m,kG%mUQ0A-008RG61b8'kH0]-0xwQ1XPw20cwEQ0B#m9]wG60bwQ1XPwQ03P0P0P2Q02-0cwQ1FQ1^'kQ0F5]wK1aCjCjCjCjCjQ1ZQ04bBbCbDX58XF8XV8XW8XX8XY8X>QXUQ1Q5IS1^,;?1;?>AJ?Y>14>F20|U?'4,E@Q05Q0C'9Q071Q?I9J>v+0t[[[[[^58^F8^V8^W8^X8^Y8^>Q^UQP5p+01ZRQ,:JRU/QIS0C/4IS03/;gQ0@Q0h';PmQ0kQ0qQ0hPgPUPfPHP_PkPnO=b=b?bKb?c04bIbZc08PlPvp+01RR_=cJIPIH1`RUePUP;PgPA15Jl#lRUPcp+01SS0B=cJIRFP6PIQ13201OU#R,4ARO/;oRoPkPAPOQ1WH0}RO'9RY>0w:<B1_:Y<:0woOP7Q0]PkPvPFPIP9PcP5Q1[L1^N>1]P;%\A=OgUPFP6H0S%XnRF,EnRU14ncRA/EAROQ1_'9Ro'9Q1`,9uRY/9uPUPoP8PFPn&0OnCgPOQ1_%>AQ0xCPCPPYPuPuQ1`PbQ1aCPPbCPCPPVPnPAPVp+01TS1a,:JRA/QIPAPaK1\g03nPRAQ1\Q1YPtPtH0vPAPtPtPtPtH0v&0KAI1ZRA61YnRtePtPVPmPmPcPVp+01US1Y,:JRtPIPtPaDHDGRtQ0qQ0q14m`RbP{PmQ1WPAP?P5P]Q1[N<1WQ0qQ0q%\b;O{60HtP;Q0kQ0k14X`#\Rt15Jm#lR{P]J1VQ0kQ0k?Ot{+0`P;PpPlp+01WR{=cJIRtQ0g/4`R]15JX#lRbQ0gQ1WP=PfN:1T%\]=Opb?{ltQ0j/4`#\Q0g,5J#l5OWPPPQp+01YR`p+01XRtP{PWPpp+01LRbp+01KR]p+01JRAp+01IRup+01HRYp+01GROp+01FRFp+01ERop+01DRUPBP3PjQ0iQ0jPXPmPnQ0nMHSS1WPKPKPKPKPKPKPxQ0{Pxp+01OR:,2KS1[PxF3Q1a,2KS1\PKPx12KOS1`PxC0S0x12KtS1_PKPKPx12K]S13PxC0S0AQ0B,2KS0wPKPx12KBS0GPxC0S0HC0S0IF3S1MQ0~PKPKPKPxp+01MR2,2KS1<PxC0S1QQ0j:05KJPKPx12KoS0rPxC0S1Op+01VS1:,2KS0pPKPKPx12KuS1;PxC0S1212KCS17PKPxQ14PxC0S16C0S1bF3S0sPhPKPKPKPKPxp+01NR0,2KS1cPxC0S1dQ0i:05KJPKPx12KFS1ePxC0S1f12K{S1gPKPKPx12KAS1hPxC0S1i12K_S1jPKPxQ19PxC0S1kC0S1lF3S1mAcJ`IRG,5JRL,2KS1nPKPKPKPx12KbS1oPxC0S1pPsPKPx12KUS1qPxC0S1rQ1Y,2KS1sPKPKPx12KYS1tPxC0S1up+01PRD,2KS1vPKPxQ1APxC0S1wC0F3S1xC0S1yF3P3Q1DPjPhP5PiPNQ0v#<R4#<#@#DS0v#p#D#iS1z#@#i#dS1{PNQ1{CFS1{PMQ0@PMQ1zC^S1zPMPSPMQ0vC^Pz%L4R4PzP4CFS0v40[S1|PcPKPKQ1M12KQS1}Q0sC0S0sPhQ1yC0S1yP3Q1C#DR TP g00EWg00EWg00EWg00G=g00EWg00EWg00G=g00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00EWg00EWg00EWg00EWg00G=g00G=g00EWg00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2`,5JS1CPjPhP5PiF6S1~Q0>Q1{'2S20,8}Q1D#vQ2057}dQ1GQ1{#s#ZdQ00Q1|/tc'2S1|,8~Q1{#oQ1|57~dP;PiP5Q0v:02zJ9UJLS1|Q0JQ0?PJg03MmPJ&1S5H1RW~S0?PQQ1IQ1JPPPMPKQ1zP5PKPKPKPKPKQ1wQ1vPxC0Q1sQ1u12K`S1wPKQ1pQ1\Q1rC0S1rF3S1zQ0~Q1mPhPKPKPKPKPxQ1[PxC0S0~PK15JgQ0xDBQ1_Q0IQ0C,5JS0C,2KS1{PKPKQ1QPsQ1OQ0pQ1bF3S20F3S21F3I0YPrQ1DQ1=5UJP3PhI0BP7CY+0<X:KQ1~#uS1~P;P5PGPEQ0}#}#}S1DPQQ1|P?Q1L%wQ#~'8Q1|14G4S22Q1D#R,4GPKQ1|1:JLS1|=eJ4Q22,5JQ0v:06Lz208G4EyPGP4Q1D%>4H0\I0XN:0VQ1~$0AN;0WQ1WQ1yP3Q1CPjPhP5PiPNQ0Q#DS0Q#p#D#D#@S1y#@#i#dR4PNP4CFR4PMQ0PPMQ1yC^S1yPMPSPMQ0QC^PzPvPzPvCFS0Q40[S1~PcPKQ0sPhPKPKPKQ1dQ0yQ1fQ1gQ1lF3S0yQ1nQ1xC0S1xC0S1nP3Q0o#DS0o#<S0s#@R TP g00EWg00EWg00G=g00G=g00EWg00EWg00G=g00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00EWg00EWg00G=g00EWg00G=g00G=g00EWg00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2`,5JS0vPjPhP5PiF6S22Q0>/24S23,8}Q1C#vQ2357}dQ1G%s4#ZdQ00Q1~/tc'2S1~,8~%o4Q1~57~dP;PiP5Q0Q:02zJ9UJLS1~Q0JQ0?PWQ1IQ1JPPPMPKQ1yP5PKPKQ1zp+01[R4,2KS1yQ1mC0S1mPhQ21C0I0YPrQ1CQ1=5UJP3PhI0BP7CY+0<X:KQ22#uS22P;P5PGPEQ0}PWQ1~P?Q1L%wW#~'8Q1~14GvS1CQ0z,4GPKQ1~Q1|=eJvQ1C,5JQ0Q:06Lz208GvEyPGPvQ0}Q0<H0\I0XN:0VQ22$0AN;0WQ1WQ1nP3Q0vPjPhP5PiPNQ0=#DS0=#p#D#D#pS1n#@#i#dRvPNPvCFRvPMQ1PPMQ1nC^S1nPMPSPMQ0=C^PzQ0PPzQ0PCFS0=40[S1PPcPKPKQ1MQ1}PKPKQ1QQ0|Q1OQ0pQ1bF3PhQ1xF3P3Q0s#DR TP g00EWg00EWg00EWg00EWg00G=g00EWg00G=g00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00EWg00EWg00EWg00G=g00G=g00G=g00EWg00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2`,5JS0sPjPhP5PiF6S1xQ0>/2vS1b,8}Q0v#vQ1b57}dQ1G%sv#ZdQ00Q1P/tc'2S1P,8~%ovQ1P57~dP;PiP5Q0=:02zJ9UJLRvQ0JQ0?PpQ1IQ1JPPPMPKQ1nP5PKQ1mPhPKPKPKQ0~Q1@Q0xQ1_Q0IF3S1@Q1{Q20C0S1{C0I0YPrQ0vQ1=5UJP3PhI0BP7CY+0<X:KQ1x#uS1xP;P5PGPEQ0JPpPvP?Q1L%wp#~'8PvQ0P,4GS1LQ0J#R,4GPKPvQ1|Q0P5eJQ1L,5JQ0=:06LzQ0P-08GEyPGQ0PQ0JQ0P#>H0\I0XN:0VQ1x$0AN;0WPKPzPIPzPICFS1x-0pzRv-0QLQ03,5JS0397K5X<KS0PPKAeJGvQ0PAeJGIS0P,8KQ0PQ0P57KeQ1|=eJv208GvETg03BLRvQ1x:02zJS1|80sLRGQ1x:1QLzETQ0PPKe97KGP4PQP`PtQ0nPWP2PbP]PAPuPYPOPFPoPUPrP3PgQ0iQ0gPXPmPjMHSPKPKQ1zQ1yQ0yC0S0yPhQ1{C0PrQ0sP3PhP7PiPNQ0R#MS1{#<S1z#@#@#@#DRG#@#D#p#dRLPNPLCFRLPvPMPSPMPGC^PMPSPMQ1zC^Q1xH1PRSPcPKQ0yPhPKQ1@Q03,2KQ20FAPrQ0o#M#@R TP g00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00EWg00EWg00G=g00G=g00G=g00G=g00EWg00G=g00EWg00EWg00EWg00G=g00EWg00G=g00EWg00G=g00G=g00BnO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1M2`,5JS0oP3PhP7PiF6Q0>/2LRG,8}Q0s#v=7}GdQ1G%sL#ZdQ001tSc'2RS,8~%oL=7~SdPKPKPKPKPKPKQ16Q17PxQ0pQ12F3Q1}PKQ1QQ1sQ1OC0S16p+01\RS,2KS0sQ1@F3S1@PhPKPKPKPKPxQ1vPxC0S20Q11Q1uQ1wQ1rF3S1112K5S0yPKPKQ1dPsQ1fQ1gQ1lF3S1lFAPqQ0oPrPhP6PiF6#uXNKQ0CQ1|60svQ03P5I0zPKQ1H-0Q4g03ok-0{JS1H:0=J5%CSRv57KX<KP81:J4RLQ1K20{JeRG60=J=7KvXA8PKP4B0=J5G=7KvX<K%C4RG,8KA7KGGe15JL&1O4ET%XL&0OLETQ1N9UJ4S03Q1>:064zETQ03Q1H60=JPGPKe57KPSP4PQP`PjQ0nP0P2PbP]PAPuPYPOPFPoPqPrQ0hPgQ0jQ0gPXP3MHSPKQ1@PhPKQ111QLI/4IRG:05KJQ1lFAS1lPqQ0oPrPhP6PiPNQ1{#M#@$0I#dRzPNPzCFRzPMP9PMQ0RC^PMQ0@PMQ0@CFQ1>41NRMPcQ1lPqPvPrPhP6PiF6Q0>/2zR9,8}Q0o#v=7}9dQ1G%sz#ZdQ001tMc'2RM,8~%oz=7~MdPKPKPKPKPKPKQ1kQ1jPxC0Q1gQ1iQ1yPKQ1dQ0pQ1fC0RMF3p+01]R~,2KS1kQ11PhPKPKPKPKPxQ17PxC0S17Q18Q12Q1}Q16F3RzPK1:JSS16/QIR9/4IS18,5JPKPKQ0~PsQ0xQ1_Q0IF3DBF3P1P5PqPhP<PiF6#uXNKQ1N9UJSQ1H60=JPvP5I0zQ1RQ1SQ1TQ1UP8Q1VQ0uQ0FQ0t'kH0]-0xwQ1ZQ04bBbCbDX58S0FQ1^/4I,E5^58S1^P5Q16O1b=1ELGP8Q16p+01^RGP~PSP4PrP3PDP:P0P2PbP]PAPuPYPOP|P1Q0kQ0qPgQ0iQ0jPqMHSRLPKPKPKPKPKQ0HQ0wPxQ1_Q0AF3Q0sPKQ0~Q1gQ0xC0S0H12KGS0uPzF3RzPhPKPKPKPKPxQ1jPxC0S1jQ0{Q1iQ1yPMF3RvQ1K,2KPKPKQ20PsQ1uQ1wQ1rF3R}FAP|%CGRNP1PhP@PiG[XA8PKPSPLPKPzPhPKPvQ0yP}FAP|PNP1PhP@PiG[X<KP;P<Q0gP9Q0JQ0n+0^%wjQ0N,h~,h340@RNP@PEQ1RQ1S20>86Q0m7|7Q1UPwQ1VQ1FQ0t60y85]wRwQ1XPwCjQ1ZQ04bBbCbDX58XF81Q7I,;51Q6I,;7[^58^F8P51:J~RwQ0jPTO3b=L1MQ0g&1:N#R,495{<1QwIR9Q1D#}#}RN#RR}'4Rv,EwS1D149IRz,EwP8P8&1j8RLPyPL1E75$16XP8X:8PwPw%>wPvPzPyPyPyQ10P9P9%>9P}PIPyPyQ1?PNPIQ1]J0NM:bN<0UQ0FQ1^P51:JGRNO1b=H0aQ1DP81QNI/4}A{>g5XA8P7PNP5ETQ0i={?NP;p+01`RNp+01_R}PGP~P1PqP_PCPDP:P0P2PbP]PAPuPUPBPWPpQ0qQ0hPgP|MHSPKPKPKPKPKQ1OQ1sPxC0Q1}Q1QQ0uPKQ17Q1wQ12C0S1OF312KNS1DPKPKPKPxQ0wPxC0S0wQ1AQ0AQ0sQ0HF3PhPKPKPKPKPxQ1\PxC0S1\Q14Q1pQ1kPKQ20Q1_Q1uC0S14F3S1A12K}S1^PKPKQ1jPsQ1iC0Q1yPMFAF3PU%CNS0FPBPhP>PiF6S1]PKPKPKPKPKPKQ1\p+01dRM,2KS1?PxC0p+01iS10,2KS04PKPxQ0sPxC0S1Zp+01mS1X,2KS1VPKPKPxQ1DPxC0S1Fp+01hS0t,2KS1UPKPxQ1_PxC0S0mC0F3p+01oRy,2KPKPKPKPxp+01bR9,2KS1SPxC0Q1[PKPxQ1}PxC0S1[p+01kS1R,2KS0NPKPKPxQ0uPxC0S0Jp+01fRz,2KS0yPKPxQ0pPxC0S1rC0S1KF3S0{PhPKPKPKPKPxp+01cRv,2KS1TPxQ1vPKPxQ1yPxC0S1vF3p+01lS1H,2KS1NPKPKPxQ1^PxC0S0Ip+01gS11,2KS00PKPxQ1gPxC0S1GC0S0op+01nS0>,2KS1lPKPKPKPxp+01aRw,2KS1>PxC0S0@PsPKPxQ1wPxC0S0Rp+01jS1{,2KS1@PKPKPxQ1kPxC0S03p+01eRL,2KS1|PKPxQ1sPxC0S1sC0S0CF3F3F3Q0B%CyS1xP_PhQ0OPiF6PyQ0>Q1XQ1HQ09Q08Q07PDP:PeQ06Q05Q02PEP=P>P?PwPNP}PGP~PSP4PQP`PtP@P<P6P7MO=Q0BQ1xP_PhP5PiF6PVPAPAPcPVQ0>,:JS1xPIQ1xPaDHDGPCP5PCP520E;5RyP5PAPuPOPFDIP5PoQ1xFKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8K,1KX9K,1KX;K,1KX@K,1KXEK,1KXGK,1KXOK,1KX]K,1KZ0TKPSPKPKPKPKPKPKQ0wQ1TPxC0Q1UQ1vQ1NQ0oF3Q1lPKPKQ0@Q1cQ0RQ1@Q0CF3S1cPhPKQ0{Q1VPKPKQ1FPsQ0mC0Q04PKQ1ZQ1?Q1\C0S0{FAF3P_Q0>#CS0@PCPhQ0DPiF6Q0>Q1XQ1HQ1RQ1{Q08Q07P:P0PeQ06Q05Q02PEP=P>P?PNP}PGP~PSP4PQP`PtP{P@P<P6P7MO=P_Q0@PCPhP5PiF6PVPuPuPcPVQ1X,:JS0@PIQ0@PaDHDGPDP5PDP5PyP5PuPYPFPoDIP5PUQ0@FKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8K,1KX9K,1KX;K,1KX@K,1KXEK,1KXGK,1KXOK,1KX]KP4PKPKPKPKPKPKQ1jQ1SPxC0Q00Q1[Q0NQ1KF3Q1VPKPKQ1FQ1<Q0mQ04Q0{F3S1<PhPKQ1cQ1NPKPKQ0IPsQ1GC0Q1UPKQ1vQ1TQ0wC0S1cFAF3PCQ1X#CS1FPDPhQ0MPiF6Q1XQ1HQ1RQ1{Q10Q0tQ07P0P2PeQ06Q05Q02PEP=P>P?P}PGP~PSP4PQP`PtP{Q1:P@P<P6P7MO=PCQ1FPDPhP5PiF6PVPYPYPcPVQ1H,:JS1FPIQ1FPaDHDGP:P5P:P5PyP5PYPOPoPUDIP5PBQ1FFKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8K,1KX9K,1KX;K,1KX@K,1KXEK,1KXGK,1KXOKPQPKPKPKPKPKPKQ17Q1>PxC0Q0yQ0RQ1@Q0CF3Q1NPKPKQ0IQ1oQ1GQ1UQ1cF3S1oPhPKQ1<Q0NPKPKQ0JPsQ1rC0Q00PKQ1[Q1SQ1jC0S1<FAF3PDQ1H#CS0IP:PhQ0LPiF6Q1HQ1RQ1{Q10Q0tQ11PzP2PbPeQ06Q05Q02PEP=P>P?PGP~PSP4PQP`PtP{Q1:Q1YP@P<P6P7MO=PDQ0IP:PhP5PiF6PVPOPOPcPVQ1R,:JS0IPIQ0IPaDHDGP0P5P0P5PyP5POPFPUPBDIP5P|Q0IFKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8K,1KX9K,1KX;K,1KX@K,1KXEK,1KXGKP`PKPKPKPKPKPKQ20Q1DPxC0Q1|Q0mQ04Q0{F3Q0NPKPKQ0JQ13Q1rQ00Q1<F3S13PhPKQ1oQ1@PKPKQ03PsQ1sC0Q0yPKQ0RQ1>Q17C0S1oFAF3P:Q1R#CS0JP0PhQ0KPiF6Q1RQ1{Q10Q0tQ11PzPLPbP]PePMQ05Q02PEP=P>P?P~PSP4PQP`PtP{Q1:Q1YQ1aP@P<P6P7MO=P:Q0JP0PhP5PiF6PVPFPFPcPVQ1{,:JS0JPIQ0JPaDHDGP2P5P2P5PyP5PFPoPBP|DIP5P1Q0JFKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8K,1KX9K,1KX;K,1KX@K,1KXEKPtPKPKPKPKPKPKQ0~Q1^PxC0Q1?Q1GQ1UQ1cF3Q1@PKPKQ03Q1hQ1sQ0yQ1oF3S1hPhPKQ13Q04PKPKQ1ZPsQ1\C0Q1|PKQ0mQ1DQ20C0S13FAF3P0Q1{#CS03P2PhQ0;PiF6Q1{Q10Q0tQ11PzPLPMP]PAPePvP9Q02PEP=P>P?PSP4PQP`PtP{Q1:Q1YQ1aQ0BP@P<P6P7MO=P0Q03P2PhP5PiF6PVPoPoPcPVQ10,:JS03PIQ03PaDHDGPbP5PbP5PyP5PoPUP|P1DIP5PqQ03FKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8K,1KX9K,1KX;K,1KX@KP{PKPKPKPKPKPKQ1dQ0uPxC0Q1TQ1rQ00Q1<F3Q04PKPKQ1ZQ1;Q1\Q1|Q13F3S1;PhPKQ1hQ1UPKPKQ1vPsQ0wC0Q1?PKQ1GQ1^Q0~C0S1hFAF3P2Q10#CS1ZPbPhQ0:PiF6Q10Q0tQ11PzPLPMPvPAPuPeP9PwPNPEP=P>P?P4PQP`PtP{Q1:Q1YQ1aQ0BP_P@P<P6P7MO=P2Q1ZPbPhP5PiF6PVPUPUPcPVQ0t,:JS1ZPIQ1ZPaDHDGP]P5P]P5PyP5PUPBP1PqDIP5PrQ1ZFKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8K,1KX9K,1KX;KQ1:PKPKPKPKPKPKQ1QQ1kPxC0Q1SQ1sQ0yQ1oF3Q1UPKPKQ1vQ1tQ0wQ1?Q1hF3S1tPhPKQ1;Q00PKPKQ1[PsQ1jC0Q1TPKQ1rQ0uQ1dC0S1;FAF3PbQ0t#CS1vP]PhQ09PiF6Q0tQ11PzPLPMPvP9PuPYPePwPNP}PGP=P>P?PQP`PtP{Q1:Q1YQ1aQ0BP_PCP@P<P6P7MO=PbQ1vP]PhP5PiF6PVPBPBPcPVQ11,:JS1vPIQ1vPaDHDGPAP5PAP5PyP5PBP|PqPrDIP5P3Q1vFKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8K,1KX9KQ1YPKPKPKPKPKPKQ1pQ0sPxC0Q1>Q1\Q1|Q13F3Q00PKPKQ1[Q1`Q1jQ1TQ1;F3S1`PhPKQ1tQ0yPKPKQ0RPsQ17C0Q1SPKQ1sQ1kQ1QC0S1tFAF3P]Q11#CS1[PAPhQ08PiF6Q11PzPLPMPvP9PwPYPOPePNP}PGP~PSP>P?P`PtP{Q1:Q1YQ1aQ0BP_PCPDP@P<P6P7MO=P]Q1[PAPhP5PiF6PVP|P|PcPV1:JzS1[PIQ1[PaDHDGPuP5PuP5PyP5P|P1PrP3DIP5PjQ1[FKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6K,1KX8KQ1aPKPKPKPKPKPKQ0AQ1yPxC0Q1DQ0wQ1?Q1hF3Q0yPKPKQ0RQ1eQ17Q1SQ1tF3S1ePhPKQ1`Q1|PKPKQ0mPsQ20C0Q1>PKQ1\Q0sQ1pC0S1`FAF3PA%CzS0RPuPhQ07PiF6PzPLPMPvP9PwPNPOPFPeP}PGP~PSP4PQP?PtP{Q1:Q1YQ1aQ0BP_PCPDP:P@P<P6P7MO=PAQ0RPuPhP5PiF6PVP1P1PcPV1:JLR?PIP?PaDHDGPYP5PYP5PyP5P1PqP3PjDIP5Q0nP?FKENX0P,1PX1K,1KX2K,1KX3K,1KX4K,1KX6KQ0BPKPKPKPKPKPKQ1iQ1}PxC0Q1^Q1jQ1TQ1;F3Q1|PKPKQ0mQ0rQ20Q1>Q1`F3S0rPhPKQ1eQ1?PKPKQ1GPsQ0~C0Q1DPKQ0wQ1yQ0AC0R?FAF3Pu%CLRzPYPhQ06PiF6PLPMPvP9PwPNP}PFPoPePGP~PSP4PQP`PtP{Q1:Q1YQ1aQ0BP_PCPDP:P0P@P<P6P7MO=PuPzPYPhP5PiF6PVPqPqPcPV1:JMRzPIPzPaDHDGPOP5POP5PyP5PqPrPjQ0nDIP5PWPzFKENX0P,1PX1K,1KX2K,1KX3K,1KX4KPYPKPKPKPKPKPKQ12Q1wPxC0Q0uQ17Q1SQ1tF3Q1?PKPKQ1GQ1qQ0~Q1DP?F3RzPhPKQ0rQ1TPKPKQ1rPsQ1dC0Q1^PKQ1jQ1}Q1iC0R@FAF3PY%CMRLPOPhQ05PiF6PMPvP9PwPNP}PGPoPUPeP~PSP4PQP`PtP{Q1:Q1YQ1aQ0BP_PCPDP:P0P2PbP<P6P7MO=PYPLPOPhP5PiF6PVPrPrPcPV1:JvRLPIPLPaDHDGPFP5PFP5PyP5PrP3Q0nPWDIP5PpPLFKENX0P,1PX1K,1KX2K,1KX3KPOPKPKPKPKPKPKQ1uQ1_PxC0Q1kQ20Q1>Q1`F3Q1TPKPKQ1rQ0GQ1dQ1^P@F3RLPhPKPzQ1SPKPKQ1sPsQ1QC0Q0uQ1OFAF3PO%CvRzPFPhQ02PiF6PvP9PwPNP}PGP~PUPBPePSP4PQP`PtP{Q1:Q1YQ1aQ0BP_PCPDP:P0P2PbP]PAP6P7MO=POPzPFPhP5PiF6PVP3P3PcPV1:J9RzPIPzPaDHDGPoP5PoP5PyP5P3PjPWPpDIP5Q0kPzFKENX0P,1PX1K,1KX2KPFPKPKPKPKPKPKQ0xQ1gPxC0Q0sQ0~Q1DP?F3Q1SPKPKQ1sQ19Q1QQ0uQ1OF3R?PhPKPLQ1>PKPKQ1\PsQ1pC0Q1kQ14FAF3PF%C9RLPoPhPEPiF6P9PwPNP}PGP~PSPBP|PeP4PQP`PtP{Q1:Q1YQ1aQ0BP_PCPDP:P0P2PbP]PAPuPYP7MO=PFPLPoPhP5PiF6PVPjPjPcPV1:JwRLPIPLPaDHDGPUP5PUP5PyP5PjQ0nPpQ0kDIP5Q0qPLFKENX0P,1PX1KPoPPPKPKPKPKPKQ1fQ0pPxC0Q1yQ1dQ1^P@F3Q1>Q1APhPKP?Q1DPKPKQ0wPsQ0AC0Q0sQ0HFAF3Po%CwRsPUPhP=PiF6PwPNP}PGP~PSP4P|P1PePQP`PtP{Q1:Q1YQ1aQ0BP_PCPDP:P0P2PbP]PAPuPYPOPFMO=PoPsPUPhP5PiF6PVQ0nQ0nPcPV1:JNRsPIPsPaDHDGPBP5PBP5PyP5Q0nPWQ0kQ0qDIP5Q0hPsFKENX0PP>Q1]PNP}PGP~PSP4PQP1PqPeP`PtP{Q1:Q1YQ1aQ0BP_PCPDP:P0P2PbP]PAPuPYPOPFPoMO=PUQ0FPBPhP>PiF6Ro+1LPVB1qWWcPV1:J}RVPIPVPaDHP|P>I1rRa20`|>RI20E;>R;P>PWPpQ0qQ0hDIRcA{>gVRV'9R>'9RF'9RO'9Q01/8oPaPOQ02PIPFPEP;P>Q0dPcPVQ0SP5CPCPCPCPCPH0TFrFrFrFrFrFrFrPNP}PGP~P1PqP_PCPDP:P0P2PbP]PAPuPUPBPWPpQ0qQ0hPgP|Q1]NI1KeH1JbJb7bHQ16,5J&1ISETQ18P5J09b7MAqbMMAqbMMAqMAqMAqc0BbJbTbSc0:bHc0]b^c0`c09c0;c06c07c05c0bc0ac0_b`bRbcc0\b^c0^MAqbMP|P1PqPrPRQ0EQ0jQ0gPXPmPnPkPlQ0eQ0fPZPHPdP^Q0UQ0WQ0XQ0YPfMHSQ15PHQ1EPdPhPfPiG[eQ1BP5J09b7MAqWsZ0c8P7P5O2n2001000000121100000c0<bTbSPpQ0kQ0qQ0hQ0VQ0WQ0fPZQ0TP[P\PTPHPdPfPRQ0`P^Q0ZQ0[Q0aQ0bQ0cQ0UMHSQ0\Q0l,5JQ0qQ0hPgQ0iQ0jQ0Z,5JQ0[,5JPeQ0gPXPmPnPkPlQ0eQ0fPZQ0TP[P\PTPHPdPfPRQ0EQ0]Q0^Q0_MO=Q0`Q0\P^PhQ0UPiG[RiePieWmWlP7P5O2n2001000000121000000W7WkP7P5O2n2001000000121000000W7WjP7P5O2n2001000000121000000W7WiP7P5O2n2001000000121000000WRWgWeWfWdWJWHWhWpWqWrWoWuWaWnZ0A8Z038Z0C8Z028XL8Xt8Z018Xv8X_8Y0?Z0IKZ0FKW[Y0=WbZ0ZKZ0YKZ0XKZ0WKZ0HKZ0GKZ0QKZ0PKZ0OKZ0NKZ0MKZ0LKZ0KKZ0JKX}KX|KX{KXzKXyKXxKXwKZ0VKZ0UKZ0SKZ0[KZ0>KZ0RKY0Eo"). Qed.
