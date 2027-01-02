(* reloc-zl14c 9178fbd13b9923962d885d0f12cae687 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk Image.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_small R_m2s R_cache_defs R_prim_defs R_asan_defs R_prim_kit
  R_glue_defs R_depot_defs R_quar_defs R_qput R_deallocate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_R_qdrain () := "C47Corelib5Lists7ListDef3mapC47Corelib4Init9Datatypes3fstC46Stdlib5Lists4List8map_consC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modK47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00C47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_glue_defs:qcache_repC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs3qwfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs6qbytesK47Corelib7Numbers7BinNums1Z02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8R_qdrain6q_lockC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs3r24C56Stdlib6ZArith6BinInt1Z3powC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs9qbytes_geC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs6qfirstC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs5qlastC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_glue_defs6qchainI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs>qcache_rep_iffC47Corelib4Init5Logic5proj1c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8R_qdrain?qdrain_ret_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_prim_defs3boxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_prim_defs5boxedC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z7compareC47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes3nat02C47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega;ZifyClasses;rew_iff_revK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:wmono_reflK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame9stk_carveI47Corelib4Init5Logic2ex00K47Corelib7Numbers7BinNums1Z03K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState:interp_effC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;lift_resultC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState8step_genK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextC56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cb_splitC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step4ztgtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacAstore_ub_of_boundC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zinsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast=munch_write_nC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zdisC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacDrw_cells_transport_sK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_andiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_andiK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A<R_deallocate:hdr3_to_c4K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02C4ELinuxProcessSemantics5Riscv3Sem;amo_alignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem4sx32C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv5Instr5instr0DK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC47Corelib4Init9Datatypes4negbK4ELinuxProcessSemantics5Riscv3Sem3eff06C4ELinuxProcessSemantics5Riscv3Sem5is_x0K4ELinuxProcessSemantics5Riscv3Sem3eff01K4ELinuxProcessSemantics5Riscv3Sem3eff07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_xorC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_xorK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_andK4ELinuxProcessSemantics5Riscv5Instr5instr0EC56Stdlib6ZArith6BinInt1Z3eqbC4ELinuxProcessSemantics5Riscv3Sem5low32K4ELinuxProcessSemantics5Riscv3Sem3eff08C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>store_bytes_4'C56Stdlib6ZArith6BinInt1Z8eqb_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zsepI47Corelib4Init5Logic2or00K4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_cong1C46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic5proj2C56Stdlib6ZArith6BinInt1Z7eqb_neqK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z7add_0_rC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac:zsep_storeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFastAsf_store8_direct0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0>C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A<R_deallocate:c4_to_hdr3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>store_bytes_1'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z3ltbC46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z6ltb_geC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@Z_to_bv_lit_selfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;stk_releaseC46Stdlib9micromega;ZifyClasses5mkrelC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcK4ELinuxProcessSemantics5Riscv5Instr5instr04K46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs9qchain_toC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs;qchain_to_0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_prim_defs5unboxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs:qwf_regionI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs?qchain_to_frameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast:sf_evt_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7R_small<sx32_small_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepArw_cells_cb_splitC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_writeC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac@rw_cells_frame_sK4ELinuxProcessSemantics5Riscv5Instr5instr06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z8inj_succK46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega:ZMicromega;ZArithProof01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K47Corelib4Init5Logic4True01I47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6R_qput<qdrain_entryI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison03C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr6awidth01I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics5Riscv3Sem3eff00I47Corelib7Numbers7BinNums1N00I47Corelib7Numbers7BinNums8positive00K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5aluop06C4ELinuxProcessSemantics5Riscv3Sem2w1K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06I46Stdlib5Lists4List6Exists00C47Corelib4Init9Datatypes3appC47Corelib4Init9Datatypes3sndI47Corelib4Init5Peano2le00C46Stdlib5Lists4List7map_appC46Stdlib5Lists4ListBNoDup_app_remove_lC46Stdlib5Lists4List:Forall_appI46Stdlib5Lists4List5NoDup00C46Stdlib5Lists4List9in_or_appC47Corelib4Init9Datatypes8list_indK47Corelib4Init5Logic2or02K47Corelib4Init5Logic2or01C46Stdlib5Lists4List6in_mapc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8R_qdrain>nodup_app_disjC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs:align_disjC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs:qbytes_appC47Corelib4Init3Nat3addC46Stdlib5Lists4List:length_appC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs:qwf_prefixc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8R_qdrain:qwf_suffixC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs=qbytes_nonnegC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs8qwf_lastC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_glue_defs6qbatchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs>qchain_to_snocC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs4bsumC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs:qbatch_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs:qlast_snocc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8R_qdrain6zal_exK46Stdlib9micromega:ZMicromega;ZArithProof03K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac9store_ctxK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5wdesc01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac6wds_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac>munch_write_wdK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs=qwf_snoc_disjC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs=qchain_to_appC46Stdlib9micromega;ZifyClasses8or_morphC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr@u64arr_transportc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8R_qdrain<qwf_app_disjC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs<qlast_app_neC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs7snoc_neC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_quar_defs=qfirst_app_neC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr6u64arrC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z6inj_leI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5wdesc00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8R_qdrain?qdrain_rec_postC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_slliC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_sllwC45stdpp9bitvector;definitions8bv_swrapC56Stdlib6ZArith6BinInt1Z6shiftlC4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6w_sllwK4ELinuxProcessSemantics5Riscv5Instr5instr0=C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_srlwC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6w_srlwK4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop07".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_qdrain ()) [] "h04__x1h11rh21Hh32Hkh47__arithh54__ffh66__sat0h78__varmaph85__with91kh:1qh;1xp;2p;3p;1p;4p;6p;8p;7p-1R0p10000R1p4p710p8P0P1p4p7210p8P0p1000LR1p4p710p8P0P1p4p7210p8p1000ip4p7210g001FR1p4p710p8g001bj28Tg002>j22Tg002^j30Tg0038j23Tg003Uj27Tg0042j25Tg004Oj2CTg005@j21Tg005\j1=Tg006<j1<Tg006\j2;Tg007:j1:Tg007Xj19Tg008Cj2LTg008fj2KTg009Ij44Tg00:4j1JTg00:Vj6ITg00;:j8BTg00;^j2@Tg00<@j2ATg00<Zj2?Tg00=Fj3>Tg00=ej4DTg00>Wj3ETP1j6FTg00?8j4GTg00?Rj7HTf1R1g00@6R0g00@UR2P2g00A5R3f0R4g00AUFHp=6g00B5R5g00BSR6f2R7'8f3R8,27=051P5f4R9f5R:/34/78505X:51589P51289159:,3:/749059X151C891168116:f6R;,2:,16[[g00C1R:#=%<:1;51%:5%95R:P0P2P2P3P51L56R<g00C]g00DD,K5R=C4,6:%J2P:P0P2P2P3P5P=g00DiP<C4,6:EIGB1@:3P4P7g00EPR:g00F0R3'A1?47=0:3dA>561CDb5b7b8X051864A0516g00FP[[^05P4P;P8O2b4b69E89P7P4EFCGW2W3X15X;5W9o"). Qed.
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
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Notation mem := (word -> option byte).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).

Module DJR.
  Import Ltac2.
  Ltac2 is_hidden (t : constr) : constr option := lazy_match! t with sf_hide ?p => Some p | _ => None end.
  Ltac2 unhide_rel () : unit :=
    let gv := SF2.vars_of [] (Control.goal ()) in
    let rm := List.map_filter (fun h => let (id, body, ty) := h in
      match body with
      | Some _ => None
      | None =>
          match is_hidden ty with
          | Some p => if SF2.meets (SF2.vars_of [] p) gv
                      then (let c := Control.hyp id in ltac1:(c |- unfold sf_hide in c) (Ltac1.of_constr c); None)
                      else Some id
          | None => None
          end
      end) (Control.hyps ()) in
    match rm with [] => () | _ :: _ => Std.clear rm end.
  Ltac2 unhide_rel1 () : unit := Control.enter unhide_rel.
End DJR.
Local Ltac dj_unhide_rel := ltac2:(DJR.unhide_rel1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | dj_unhide_rel; Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].

Notation q_lockw := (792968%Z) (only parsing).
Notation QG := (792976%Z) (only parsing).

Definition q_lock (m : mem) (cmu rmu : Z) : Prop :=
  rw_cells asegs m q_lockw [C1 (Z_to_bv 8 cmu); C1 (Z_to_bv 8 rmu); C2 (Z_to_bv 64 0)].

Definition qdrain_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (W : list (Z * Z)) (Q : Z) (gl' : list batch) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ qcache_rep m' QG gl' /\ qcache_rep m' Q [] /\ q_lock m' 0 0
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma qdrain_ret_empty_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (Q SB cache stack lo : Z) (tl : list batch),
  tl <> [] -> qcache_rep m QG [] -> qcache_rep m Q tl -> qwf SB tl ->
  (qbytes tl <= 0x10000000)%Z ->
  q_lock m 0 0 -> rw_cells asegs m q_max [C8 (Z_to_bv 64 0x10000000)] ->
  (0 < Q)%Z -> (Q + 32 <= 0x10000 \/ 0x61a000 <= Q)%Z -> (Q + 32 <= r24 SB \/ r24 SB + 2^32 <= Q)%Z -> (0 < SB)%Z ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 48)%Z -> (Q + 32 <= lo)%Z -> (r24 SB + 2^32 <= lo)%Z ->
  (bv_unsigned sp <= 2^47)%Z ->
  mem_inv asegs m ->
  evt asegs (qdrain_ret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               [(q_lockw, q_lockw + 4); (QG, QG + 32); (Q, Q + 32); (bv_unsigned sp - 48, bv_unsigned sp)]%Z Q tl lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 QUAR) (Z_to_bv 64 Q) (Z_to_bv 64 cache) (Z_to_bv 64 stack) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 qdrain_entry) fc None m (seg_rom asegs)).
Proof.
  intros until tl. intros Hne QRG QRT WF HBY LK QM HQ0 HQ HQS HSB ST HLO HQl HRl HSP MI.
  pose proof (qbytes_ge _ _ WF) as QGE.
  apply (proj1 (qcache_rep_iff _ _ _)) in QRG. destruct QRG as (QHG & _). cbn [length qfirst qlast qbytes map last fold_right] in QHG.
  apply (proj1 (qcache_rep_iff _ _ _)) in QRT. destruct QRT as (QHT & QCT). apply box in QCT.
  unfold q_lock, qdrain_entry, kHighShadowEnd, r24 in *.
  assert (RNT1 : (1 <= Z.of_nat (length tl))%Z) by (destruct tl as [|x tl']; [congruence| cbn [length]; lia]).
  assert (RNT2 : (Z.of_nat (length tl) < 2^50)%Z) by lia.
  assert (RBT : (8192 <= qbytes tl)%Z) by lia. clear QGE.
  remember (Z.of_nat (length tl)) as NT eqn:ENT.
  remember (qfirst tl) as FT eqn:EFT. remember (qlast tl) as LT eqn:ELT. remember (qbytes tl) as BT eqn:EBT.
  move QHG at bottom. move LK at bottom. move QM at bottom.
  pose proof (munch_refl [(792968, 792968 + 4); (792976, 792976 + 32); (Q, Q + 32); (bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 48%nat ST.
  zhide.
  zidle_begin sp 48%Z MUz WMz.
  do 6 zstep.
  zidle_end MUz WMz.
  do 4 zstep.
  apply (hdr3_to_c4 _ _ 0 0 []) in LK; [| lia| lia]. change (0 + 256 * 0)%Z with 0%Z in LK.
  assert (AMO : amo_aligned AW (Z_to_bv 64 792968) = true) by (vm_compute; reflexivity).
  amo_step AMO. rewrite (sx32_small_A 0) by lia.
  do 4 zstep. fold_reg 6%Z.
  amo_step AMO; try fix_lit_store.
  zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. first [ifT| dIf_closed].
  do 6 zstep.
  zstep; fix_lit_store. zstep; fix_lit_store. zstep; fix_lit_store.
  do 4 zstep. zstep; fix_lit_store. zstep.
  lazymatch goal with H : rw_cells asegs _ 792968 [C4 _] |- _ =>
    change (Z_to_bv 64 1) with (Z_to_bv 64 (1 + 256 * 0)) in H; apply (c4_to_hdr3 _ _ 1 0 []) in H; [| lia| lia] end.
  zstep; fix_lit_store.
  zstep. zstep. zstep. ifT.
  do 6 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : stk asegs mm _ _ |- _ => release_frame FR H (bv_unsigned sp) end end.
  zstep.
  apply evt_done. unfold qdrain_ret_post, q_lock.
  do 16 eexists. split; [reflexivity|].
  split; [eapply munch_weaken; [| eassumption]; unfold sub_fp; cbn [outside]; intros; lia|].
  split; [eassumption|]. split; [eassumption|].
  split; [| split; [| split; [eassumption| eassumption]]].
  - apply (proj2 (qcache_rep_iff _ _ _)). rewrite <- ENT, <- EFT, <- ELT, <- EBT. split.
    + replace BT with (0 + BT)%Z at 4 by lia. eassumption.
    + apply (proj2 (qchain_to_0 _ _)).
      lazymatch goal with |- qchain_to ?mm _ _ =>
        apply (qchain_to_frame _ m mm _ _ (proj1 (qchain_to_0 _ _) (unbox _ QCT)) MU WM) end.
      pose proof (qwf_region _ _ WF) as RG. apply Forall_forall. intros e He.
      pose proof (proj1 (Forall_forall _ _) RG e He) as (E1 & E2). unfold r24 in E1, E2.
      cbn [disjoint_from]. repeat split; lia.
  - apply (proj2 (qcache_rep_iff _ _ _)). cbn [length qfirst qlast qbytes map last fold_right Z.of_nat]. split; [| exact I].
    eassumption.
Qed.

Lemma qwf_suffix : forall SB l1 l2, qwf SB (l1 ++ l2) -> qwf SB l2.
Proof.
ltac2:(KReplay.run1 (kr_t_R_qdrain ()) [] "h01eh12NDh22l1h32l2h41Ah51Hh62HFh71Ph82SBh91lh:1xp;2p;1p;3p;5p;6p;4g00Jdj2@Tg006<j1=Tg04eOj34Tg00MEj2ATg000Lj2Tj3JTg00H7j1>Tg00PJj1?Tg002>j2DTg002^j3CTg00TOj1<Tg005@j25Tg003Uj27Tg00V0j2STg04elj3BTg00h:j2RTg00jZj10Tg04fIj2HTg03]7j32Tg00]fR0j23Tg04fcj5GTg001Fj6KTg04g?j4FTg04gfj4ETg02lgj3NTg01L>j4OTg0000j4PTg04hEj2QTf2R1g00B5R2f1R3f0R4CPp=91Q24p=8%>4#>p=6%04#0#0#0p=M%04#0#0#0#0#0#0#0p=L%04#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=I%04#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=11513/34p=:1334,31p=;1@22R5#=R6,@2R7#=R8A4734,A1P01T26R9A4713R:597#8AJ264R;g00DD#>R<#6#6R=#6#6#6#6#?R>'Dg00BSR?5C2R@f4RA#<RB/5;17;>R>%?<%?='SR=,7BAB264R6,R5g04XI#0#M#L#I#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1'HAB224,5?X:5=256'3R63:3;X07=27:1AA1P4f3R:947A9979#8f7R5#<R?/5;17?==:>65;@X07f5R?=47A527A979?RB#8f8R<#<RC/5;17C==:>65;@X07=27?%=2RCf6RD=47?9979%84X9CP3A979DRC=42BRBP7P2P9PDP?DGEK%8BP2A9795PCP4CF%8CP4b1b1g04e2p4p710RCp-0\4R9%=3RB%=1REP0A4:3492:1A2A:1A2A:3'3[R0A2:13A2:14'3A4A1392A:RF[A2?A:A2?A1'3\FP:P1P3P4CEP3n2001000000120000000W3W2W7W4P0^3E^2B^79^4CP4P7f9#<RC/5;17C==:>65;@X07RCP5PDP3O5A27C5A27CD'3f:#<RC/5;17C==:>65;@X07R@=27<A27@5;N4b6b5COW6W1P3P4O2n2011000000121000000W5X38W2X82o"). Qed.

Lemma nodup_app_disj : forall {X} (l1 l2 : list X) a, List.NoDup (l1 ++ l2) -> In a l1 -> ~ In a l2.
Proof.
ltac2:(KReplay.run1 (kr_t_R_qdrain ()) [] "p'0h01Hh13HNIh22H0h32NDh43ND'h51ah62l2h73Hinh81eh91li001lh:2l1h;1xi011xh<2H1h=2IHh>1Xh?1yp;1p;3p;2p;6p;5p;8p200R0g03]XR1p4p710p8P0g001FR2p4p710p8P0g04haR3p4p710p8P0g049DR4p4p710p8P0P4p4p7210p8P0g00GYR5p4p710p8P0g04i?R6p4p710p8P0g04eOR7p4p710p8P0g04hER8p4p710p8g006<R9j11TP7j30TP8j26TP1j35Tg005\j17Tg00j:j32Tg002^j33TP2j6=Tg00i[j2<TP4j69Tg00KDj18Tg04iaj3;TP3j5ATP5j8@j6:Tg00<@j2?TP6j5>Tf2R6f1R5f0R335#8p=4%13P5%15R4%16R2f3R1f4R7A0765'6f5R:?551f6R;?461[[]5]6W:%71=015,61%779575g00FPR<A4;17P3n010000000W7W3X56X64%11A0:65,6:A5;51f7R4?461[[^57]6%17A2;71=0;5,6;A24:79545P8f8R8f:R=#1R>A0=4:92=8R?735f;R@?4:;RA[P5%18RB%78A08:1928;RC33f9RD#1RE%7DA0D;792D4RF33P>%7=P9P@p-0P3g04WmP<n10110000020020000000X8>g04WQP?P3E=P<1<A3b2W0P3O1W0f<RAf=R<#1f>R??453f?R>/65f@RG#1A2G16A0G<@92G?33fARH#1A2H71A0H?A92H>33fBRA#1RIPIP9fCRJfDRK#1P3P:P3n10110000020020101100X8IA2A:7A0A><R>92AGP3E9A3I7>%1JR>PJP9PKfER9P3P4P5n10110000020020101100X8>A2J;:A0JG?92JHP5E9A3J;HA3K4AP3A398JfFR4PKfGR;#1A0;KA73DRGfHR??45=fIR>/6@fJR@?4K9]4]1[X;4%14A04JH738P3PG%1?RGA0?9JRJA4>;316@5fKR8?494RH]4]1X9GA4?4JA0>4K,6>g02gDA3@?KA5@K;PHPAA38>9fLRAP4fMRHA0H@?RK92H3'6fNRJA0J8>745fORG?5>@RI#8]1]3X;AA0A>;92A4,6AA4H;KA5J?>RJP5PGPAP@P>A5G>A?;I3DAO1W0%8JeW1W3P@P3P9P1G@W0P3O1A589?P?P;P4P6P3O4W7P3O1n200100000021000010000W4W1P=P3E:b<W2PDP3E:b2W0P3O1b2P3O1b2W0P3P6P5O3W0W4W1W9W?P1P6P5P3O4n10210000000020041101100000000A3E3FA4=7:[X9BPCO1P31?EFO1b0W7W3X5:W6W=X:2X;5P3D>W:X>0o"). Qed.

Lemma qwf_app_disj : forall SB l1 l2 x y, qwf SB (l1 ++ l2) -> In x l1 -> In y l2 ->
  (fst x + 8192 <= fst y \/ fst y + 8192 <= fst x)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_qdrain ()) [] "h01eh11xh21Hh32NDh42_Hh52A1h62A2h71Eh82HFh92Hxh:2Hyh;2SBh<1lh=2l1h>2l2h?1yh@1zp;2p;1p;3p;5p;6p;7p;4g00Jdj2NTg006<j1HTg04eOj34Tg00MEj2RTg000Lj2^j3YTg04hEj2DTg00H7j1GTg00PJj1ETg002>j2CTg00TOj18Tg003Uj22Tg00V0j2WTg04elj3>Tg00h:j2ATg00jZj10Tg04fIj2?Tg005@j2<Tg03]7j36Tg00]fR0j29Tg03]Xj35Tg02gDj2FTg03]oj3KTg04j;j3QTg04haj5ITg00_mj6JTg04iaj3PTg002^j3LTg04fcj5OTg001Fj6STg04jUj6MTg00GYj6]Tg04k0j7\Tg00KDj1[Tg04lYj5ZTg0000j4XTf2R1g00B5R2f1R3f0R4CXp=;AY234p=3%G4#Gp==g00BSR59L24p=@%04#0#0#0p=V%04#0#0#0#0#0#0#0p=U%04#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=T%04#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=1f5R6f4R7f3R8'<1<13/94'9'9p=71213/<4p=B1<13/94p=:1N22R9#HR:,N2R;#HR<A4;81,R7P01^2:R=A4;78R>5;;,D213:4R?g00DD#GR@#=#=RA#=#=#=#=#ERB'C#@RCf6RD#8REP?12?BRF%E@%EA'WRA,2EA>2:4RE,A9g04XI#0#V#U#T#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1R@'?A>224,<5X19R5=69E'9REE7X0;=6;>A5;86R813:6R>13:7R77BBAB7B>'F\8[P4A4;D69;;=,D2PCf9R8#8R7P?PF127APEE7X0;f7R7=4;D56;f8R>95;DRGPCf<RH#8RIP?PF12IARJPEE7X0;RKf:RL=4;8RM56;f;RN94;H95;4PCf?RO#8RPP?PF12PARQPEE7X0;P3O1[^1;[A4;NLRR95;4PCf>RS#8RTP?PF12TAPEE7X0;P3O1[^1;PCf=RT#8RUP?PF12UAPEE7X0;=6;R[AK;KMP1P>P;PLP8P>A5;>LA5;>8;Q3DIEJPKP>O1P013:8R>/CB#@12>BRKA>2:8R8,A9/?@A6958'97:J9:I>13:LRL?BB>1<KL'FP413:N/CB#@13:HRN12NBA>2:HRN,A9/?@A695N'97:Q5:PPCfARP#8RQP?PF12QARNPEE7X0;RLA4;OSRK56;f@R>94;P95;4PCfDRI#8RJP?PF12JAR8PEE7X0;P3O1[^1;[A4;>OR195;4PCfCRM#8RRP?PF12RAPEE7X0;P3O1[^1;PCfBRC#8RRP?PF12RAPEE7X0;=6;1[AK;LKP7PHP;POPSPHA5;HOA5;HS;P6DIEJPLPHO1P013:TR0/CB#@120BA>2:TRL,A9/?@A695L'97:N9:Q013:ORO13:SR07BBAB0BO'FP41COB#@13:>RO12OBA>2:>R>,A9/?@A695>'97:85:J13:CRC13:PRPPDP3AL2CPRP%H2RCfERD=4;I9;;=1D24X<CPSA;;=DRSA;;=I542RCP;P2P=PDPIDOES1D2CP2fFRC9;;=RJPS13:IRSP4P;P2P=PCPIPTEMP213:MA524JX@2P;P2P=PDPMPHEMPSP3E]F\b3W7%[PeDZW4W6P3P4O2n2011000000121000000b2W4W5P3P4O2n2011000000121000000b2X:GW9W8W3P3P4O2n2011000000121000000W2X?;X1;X><W=X;2o"). Qed.

Lemma qdrain_ret_app_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (Q SB cache stack lo : Z) (pre tl : list batch) (bl : Z) (el : list (Z * Z)),
  tl <> [] -> qcache_rep m QG (pre ++ [(bl, el)]) -> qcache_rep m Q tl -> qwf SB ((pre ++ [(bl, el)]) ++ tl) ->
  (qbytes (pre ++ [(bl, el)]) + qbytes tl <= 0x10000000)%Z ->
  q_lock m 0 0 -> rw_cells asegs m q_max [C8 (Z_to_bv 64 0x10000000)] ->
  (0 < Q)%Z -> (Q + 32 <= 0x10000 \/ 0x61a000 <= Q)%Z -> (Q + 32 <= r24 SB \/ r24 SB + 2^32 <= Q)%Z -> (0 < SB)%Z ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 48)%Z -> (Q + 32 <= lo)%Z -> (r24 SB + 2^32 <= lo)%Z ->
  (bv_unsigned sp <= 2^47)%Z ->
  mem_inv asegs m ->
  evt asegs (qdrain_ret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               [(q_lockw, q_lockw + 4); (QG, QG + 32); (Q, Q + 32); (bl, bl + 8); (bv_unsigned sp - 48, bv_unsigned sp)]%Z
               Q ((pre ++ [(bl, el)]) ++ tl) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 QUAR) (Z_to_bv 64 Q) (Z_to_bv 64 cache) (Z_to_bv 64 stack) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 qdrain_entry) fc None m (seg_rom asegs)).
Proof.
  intros until el. intros Hne QRG QRT WF HBY LK QM HQ0 HQ HQS HSB ST HLO HQl HRl HSP MI.
  pose proof (qbytes_ge _ _ WF) as QGE. rewrite qbytes_app, app_length, Nat2Z.inj_add in QGE.
  pose proof (qbytes_ge _ _ (qwf_prefix _ _ _ WF)) as QGE1. pose proof (qbytes_ge _ _ (qwf_suffix _ _ _ WF)) as QGE2.
  pose proof (qbytes_nonneg _ _ (qwf_prefix _ _ _ (qwf_prefix _ _ _ WF))) as QPN.
  assert (RNT1 : (1 <= Z.of_nat (length tl))%Z) by (destruct tl as [|x tl']; [congruence| cbn [length]; lia]).
  assert (RNG1 : (1 <= Z.of_nat (length (pre ++ [(bl, el)])))%Z) by (rewrite app_length; cbn [length]; lia).
  assert (RNT2 : (Z.of_nat (length tl) + Z.of_nat (length (pre ++ [(bl, el)])) < 2^50)%Z) by lia.
  assert (RBT : (8192 <= qbytes tl)%Z) by lia. assert (RBG : (8192 <= qbytes (pre ++ [(bl, el)]))%Z) by lia. clear QGE QGE1 QGE2.
  pose proof (qwf_region _ _ WF) as RG. apply box in RG.
  pose proof WF as WFx. apply box in WFx.
  pose proof (qwf_last _ _ _ _ (qwf_prefix _ _ _ WF)) as (Hbl8 & Hbl1 & Hbl2 & _ & _).
  apply (proj1 (qcache_rep_iff _ _ _)) in QRG. destruct QRG as (QHG & QCG).
  apply (proj1 (qchain_to_0 _ _)) in QCG. apply (proj1 (qchain_to_snoc _ _ _ _ _)) in QCG. destruct QCG as (QPG & QBL).
  apply box in QPG. apply (proj1 (qbatch_iff _ _ _ _)) in QBL. destruct QBL as (QBLH & QBLA & QBLe). apply box in QBLA.
  apply (proj1 (qcache_rep_iff _ _ _)) in QRT. destruct QRT as (QHT & QCT). apply box in QCT.
  rewrite qlast_snoc in QHG.
  unfold q_lock, qdrain_entry, kHighShadowEnd, r24 in *.
  remember (Z.of_nat (length tl)) as NT eqn:ENT.
  remember (Z.of_nat (length (pre ++ [(bl, el)]))) as NG eqn:ENG.
  remember (qfirst tl) as FT eqn:EFT. remember (qlast tl) as LT eqn:ELT. remember (qbytes tl) as BT eqn:EBT.
  remember (qfirst (pre ++ [(bl, el)])) as FG eqn:EFG. remember (qbytes (pre ++ [(bl, el)])) as BG eqn:EBG.
  remember (bsum el) as BSL eqn:EBSL.
  move LK at bottom. move QM at bottom.
  pose proof (munch_refl [(792968, 792968 + 4); (792976, 792976 + 32); (Q, Q + 32); (bl, bl + 8); (bv_unsigned sp - 48, bv_unsigned sp)]%Z m)
    as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 48%nat ST.
  zhide.
  zidle_begin sp 48%Z MUz WMz.
  do 6 zstep.
  zidle_end MUz WMz.
  do 4 zstep.
  apply (hdr3_to_c4 _ _ 0 0 []) in LK; [| lia| lia]. change (0 + 256 * 0)%Z with 0%Z in LK.
  assert (AMO : amo_aligned AW (Z_to_bv 64 792968) = true) by (vm_compute; reflexivity).
  amo_step AMO. rewrite (sx32_small_A 0) by lia.
  do 4 zstep. fold_reg 6%Z.
  amo_step AMO; try fix_lit_store.
  zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  do 8 zstep.
  zstep; fix_lit_store. zstep; fix_lit_store. zstep; fix_lit_store.
  do 4 zstep. zstep; fix_lit_store. zstep.
  lazymatch goal with H : rw_cells asegs _ 792968 [C4 _] |- _ =>
    change (Z_to_bv 64 1) with (Z_to_bv 64 (1 + 256 * 0)) in H; apply (c4_to_hdr3 _ _ 1 0 []) in H; [| lia| lia] end.
  zstep; fix_lit_store.
  zstep. zstep. zstep. ifT.
  do 6 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : stk asegs mm _ _ |- _ => release_frame FR H (bv_unsigned sp) end end.
  zstep.
  pose proof (qwf_snoc_disj _ _ _ _ (qwf_prefix _ _ _ WF)) as DJP.
  apply evt_done. unfold qdrain_ret_post, q_lock.
  do 16 eexists. split; [reflexivity|].
  split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
  split; [eassumption|]. split; [eassumption|].
  split; [| split; [| split; [eassumption| eassumption]]].
  - apply (proj2 (qcache_rep_iff _ _ _)).
    rewrite app_length, Nat2Z.inj_add, <- ENT, <- ENG. rewrite (qfirst_app_ne _ _ (snoc_ne _ _)), <- EFG.
    rewrite (qlast_app_ne _ _ Hne), <- ELT, qbytes_app, <- EBT, <- EBG. split.
    + eassumption.
    + apply (proj2 (qchain_to_0 _ _)). apply (proj2 (qchain_to_app _ _ _ _ Hne)). split.
      * apply (proj2 (qchain_to_snoc _ _ _ _ _)). split.
        -- lazymatch goal with |- qchain_to ?mm _ _ =>
             apply (qchain_to_frame _ m mm _ _ (unbox _ QPG) MU WM) end.
           apply Forall_forall. intros e He.
           pose proof (proj1 (Forall_forall _ _) (unbox _ RG) e ltac:(apply in_or_app; left; apply in_or_app; left; exact He))
             as (E1 & E2).
           pose proof (proj1 (Forall_forall _ _) DJP e He) as E3.
           unfold r24 in E1, E2. cbv beta in E3. cbn [disjoint_from]. repeat split; lia.
        -- apply (proj2 (qbatch_iff _ _ _ _)). split; [| split; [| exact QBLe]].
           ++ rewrite <- EFT, <- EBSL. eassumption.
           ++ destruct (unbox _ QBLA) as (bws0 & BA0 & BL0 & BP0).
              exists bws0. split; [| split; [exact BL0| exact BP0]].
              lazymatch goal with |- u64arr asegs ?mm _ _ =>
                apply (u64arr_transport asegs _ m mm _ _ BA0 MU WM) end.
              rewrite BL0. cbn [disjoint_from]. lia.
      * lazymatch goal with |- qchain_to ?mm _ _ =>
          apply (qchain_to_frame _ m mm _ _ (proj1 (qchain_to_0 _ _) (unbox _ QCT)) MU WM) end.
        apply Forall_forall. intros e He.
        pose proof (proj1 (Forall_forall _ _) (unbox _ RG) e ltac:(apply in_or_app; right; exact He)) as (E1 & E2).
        pose proof (qwf_app_disj _ _ _ (bl, el) e (unbox _ WFx) ltac:(apply in_or_app; right; left; reflexivity) He) as E3.
        unfold r24 in E1, E2. cbn [fst] in E3. cbn [disjoint_from]. repeat split; lia.
  - apply (proj2 (qcache_rep_iff _ _ _)). cbn [length qfirst qlast qbytes map last fold_right Z.of_nat]. split; [| exact I].
    eassumption.
Qed.

Definition qrecycle_entry : Z := 0x37770.

Definition qdrain_rec_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (W : list (Z * Z)) (Q cache stack : Z) (gl' : list batch) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 QUAR) (Z_to_bv 64 0xE666661) (Z_to_bv 64 cache) (Z_to_bv 64 stack)
                  a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 qrecycle_entry) fc None m' (seg_rom asegs)
    /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ qcache_rep m' QG gl' /\ qcache_rep m' Q [] /\ q_lock m' 0 1
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma qdrain_rec_app_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (Q SB cache stack lo : Z) (pre tl : list batch) (bl : Z) (el : list (Z * Z)),
  tl <> [] -> qcache_rep m QG (pre ++ [(bl, el)]) -> qcache_rep m Q tl -> qwf SB ((pre ++ [(bl, el)]) ++ tl) ->
  (0x10000000 < qbytes (pre ++ [(bl, el)]) + qbytes tl < 2^56)%Z ->
  q_lock m 0 0 -> rw_cells asegs m q_max [C8 (Z_to_bv 64 0x10000000); C8 (Z_to_bv 64 0xE666661)] ->
  (0 < Q)%Z -> (Q + 32 <= 0x10000 \/ 0x61a000 <= Q)%Z -> (Q + 32 <= r24 SB \/ r24 SB + 2^32 <= Q)%Z -> (0 < SB)%Z ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 48)%Z -> (Q + 32 <= lo)%Z -> (r24 SB + 2^32 <= lo)%Z ->
  (bv_unsigned sp <= 2^47)%Z ->
  mem_inv asegs m ->
  evt asegs (qdrain_rec_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               [(q_lockw, q_lockw + 4); (QG, QG + 32); (Q, Q + 32); (bl, bl + 8); (bv_unsigned sp - 48, bv_unsigned sp)]%Z
               Q cache stack ((pre ++ [(bl, el)]) ++ tl) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 QUAR) (Z_to_bv 64 Q) (Z_to_bv 64 cache) (Z_to_bv 64 stack) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 qdrain_entry) fc None m (seg_rom asegs)).
Proof.
  intros until el. intros Hne QRG QRT WF HBY LK QM HQ0 HQ HQS HSB ST HLO HQl HRl HSP MI.
  pose proof (qbytes_ge _ _ WF) as QGE. rewrite qbytes_app, app_length, Nat2Z.inj_add in QGE.
  pose proof (qbytes_ge _ _ (qwf_prefix _ _ _ WF)) as QGE1. pose proof (qbytes_ge _ _ (qwf_suffix _ _ _ WF)) as QGE2.
  pose proof (qbytes_nonneg _ _ (qwf_prefix _ _ _ (qwf_prefix _ _ _ WF))) as QPN.
  assert (RNT1 : (1 <= Z.of_nat (length tl))%Z) by (destruct tl as [|x tl']; [congruence| cbn [length]; lia]).
  assert (RNG1 : (1 <= Z.of_nat (length (pre ++ [(bl, el)])))%Z) by (rewrite app_length; cbn [length]; lia).
  assert (RNT2 : (Z.of_nat (length tl) + Z.of_nat (length (pre ++ [(bl, el)])) < 2^50)%Z) by lia.
  assert (RBT : (8192 <= qbytes tl)%Z) by lia. assert (RBG : (8192 <= qbytes (pre ++ [(bl, el)]))%Z) by lia. clear QGE QGE1 QGE2.
  pose proof (qwf_region _ _ WF) as RG. apply box in RG.
  pose proof WF as WFx. apply box in WFx.
  pose proof (qwf_last _ _ _ _ (qwf_prefix _ _ _ WF)) as (Hbl8 & Hbl1 & Hbl2 & _ & _).
  apply (proj1 (qcache_rep_iff _ _ _)) in QRG. destruct QRG as (QHG & QCG).
  apply (proj1 (qchain_to_0 _ _)) in QCG. apply (proj1 (qchain_to_snoc _ _ _ _ _)) in QCG. destruct QCG as (QPG & QBL).
  apply box in QPG. apply (proj1 (qbatch_iff _ _ _ _)) in QBL. destruct QBL as (QBLH & QBLA & QBLe). apply box in QBLA.
  apply (proj1 (qcache_rep_iff _ _ _)) in QRT. destruct QRT as (QHT & QCT). apply box in QCT.
  rewrite qlast_snoc in QHG.
  unfold q_lock, qdrain_entry, kHighShadowEnd, r24 in *.
  remember (Z.of_nat (length tl)) as NT eqn:ENT.
  remember (Z.of_nat (length (pre ++ [(bl, el)]))) as NG eqn:ENG.
  remember (qfirst tl) as FT eqn:EFT. remember (qlast tl) as LT eqn:ELT. remember (qbytes tl) as BT eqn:EBT.
  remember (qfirst (pre ++ [(bl, el)])) as FG eqn:EFG. remember (qbytes (pre ++ [(bl, el)])) as BG eqn:EBG.
  remember (bsum el) as BSL eqn:EBSL.
  move LK at bottom. move QM at bottom.
  pose proof (munch_refl [(792968, 792968 + 4); (792976, 792976 + 32); (Q, Q + 32); (bl, bl + 8); (bv_unsigned sp - 48, bv_unsigned sp)]%Z m)
    as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 48%nat ST.
  zhide.
  zidle_begin sp 48%Z MUz WMz.
  do 6 zstep.
  zidle_end MUz WMz.
  do 4 zstep.
  apply (hdr3_to_c4 _ _ 0 0 []) in LK; [| lia| lia]. change (0 + 256 * 0)%Z with 0%Z in LK.
  assert (AMO : amo_aligned AW (Z_to_bv 64 792968) = true) by (vm_compute; reflexivity).
  amo_step AMO. rewrite (sx32_small_A 0) by lia.
  do 4 zstep. fold_reg 6%Z.
  amo_step AMO; try fix_lit_store.
  zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  do 8 zstep.
  zstep; fix_lit_store. zstep; fix_lit_store. zstep; fix_lit_store.
  do 4 zstep. zstep; fix_lit_store. zstep.
  lazymatch goal with H : rw_cells asegs _ 792968 [C4 _] |- _ =>
    change (Z_to_bv 64 1) with (Z_to_bv 64 (1 + 256 * 0)) in H; apply (c4_to_hdr3 _ _ 1 0 []) in H; [| lia| lia] end.
  zstep; fix_lit_store.
  zstep. zstep. zstep. ifF.
  do 8 zstep.
  lazymatch goal with H : rw_cells asegs _ 792968 [C1 _; C1 _; C2 _] |- _ =>
    apply (hdr3_to_c4 _ _ 0 0 []) in H; [change (0 + 256 * 0)%Z with 0%Z in H| lia| lia] end.
  amo_step AMO. rewrite (sx32_small_A 0) by lia.
  do 4 zstep. fold_reg 5%Z.
  amo_step AMO; try fix_lit_store.
  zstep. ifF.
  do 2 zstep. fold_reg 11%Z. zstep. first [ifT| dIf_closed].
  lazymatch goal with H : rw_cells asegs _ 792968 [C4 _] |- _ =>
    change (Z_to_bv 64 256) with (Z_to_bv 64 (0 + 256 * 1)) in H; apply (c4_to_hdr3 _ _ 0 1 []) in H; [| lia| lia] end.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : stk asegs mm _ _ |- _ => release_frame FR H (bv_unsigned sp) end end.
  zstep.
  pose proof (qwf_snoc_disj _ _ _ _ (qwf_prefix _ _ _ WF)) as DJP.
  apply evt_done. unfold qdrain_rec_post, q_lock, qrecycle_entry.
  do 12 eexists. split; [reflexivity|].
  split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
  split; [eassumption|]. split; [eassumption|].
  split; [| split; [| split; [eassumption| eassumption]]].
  - apply (proj2 (qcache_rep_iff _ _ _)).
    rewrite app_length, Nat2Z.inj_add, <- ENT, <- ENG. rewrite (qfirst_app_ne _ _ (snoc_ne _ _)), <- EFG.
    rewrite (qlast_app_ne _ _ Hne), <- ELT, qbytes_app, <- EBT, <- EBG. split.
    + eassumption.
    + apply (proj2 (qchain_to_0 _ _)). apply (proj2 (qchain_to_app _ _ _ _ Hne)). split.
      * apply (proj2 (qchain_to_snoc _ _ _ _ _)). split.
        -- lazymatch goal with |- qchain_to ?mm _ _ =>
             apply (qchain_to_frame _ m mm _ _ (unbox _ QPG) MU WM) end.
           apply Forall_forall. intros e He.
           pose proof (proj1 (Forall_forall _ _) (unbox _ RG) e ltac:(apply in_or_app; left; apply in_or_app; left; exact He))
             as (E1 & E2).
           pose proof (proj1 (Forall_forall _ _) DJP e He) as E3.
           unfold r24 in E1, E2. cbv beta in E3. cbn [disjoint_from]. repeat split; lia.
        -- apply (proj2 (qbatch_iff _ _ _ _)). split; [| split; [| exact QBLe]].
           ++ rewrite <- EFT, <- EBSL. eassumption.
           ++ destruct (unbox _ QBLA) as (bws0 & BA0 & BL0 & BP0).
              exists bws0. split; [| split; [exact BL0| exact BP0]].
              lazymatch goal with |- u64arr asegs ?mm _ _ =>
                apply (u64arr_transport asegs _ m mm _ _ BA0 MU WM) end.
              rewrite BL0. cbn [disjoint_from]. lia.
      * lazymatch goal with |- qchain_to ?mm _ _ =>
          apply (qchain_to_frame _ m mm _ _ (proj1 (qchain_to_0 _ _) (unbox _ QCT)) MU WM) end.
        apply Forall_forall. intros e He.
        pose proof (proj1 (Forall_forall _ _) (unbox _ RG) e ltac:(apply in_or_app; right; exact He)) as (E1 & E2).
        pose proof (qwf_app_disj _ _ _ (bl, el) e (unbox _ WFx) ltac:(apply in_or_app; right; left; reflexivity) He) as E3.
        unfold r24 in E1, E2. cbn [fst] in E3. cbn [disjoint_from]. repeat split; lia.
  - apply (proj2 (qcache_rep_iff _ _ _)). cbn [length qfirst qlast qbytes map last fold_right Z.of_nat]. split; [| exact I].
    eassumption.
Qed.
