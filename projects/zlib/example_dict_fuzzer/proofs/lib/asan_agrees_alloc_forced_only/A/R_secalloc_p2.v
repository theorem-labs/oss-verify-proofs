(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_small R_m2s R_thread R_cache_defs R_prim_defs R_glue_defs
  R_sec_defs F_memset R_setshadow R_poison R_secalloc_ps0 R_mmapordie R_secalloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_R_secalloc_p2 () := "C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z4onesC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z9land_onesC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z9land_commI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K46Stdlib9micromega=RingMicromega3Op203C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05C56Stdlib6ZArith6BinInt1Z9mod_smallI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z4lnotC56Stdlib6ZArith6BinInt1Z5ldiffC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith6BinInt1Z<ldiff_ones_rC56Stdlib6ZArith6BinInt1Z:ldiff_landC56Stdlib6ZArith6BinInt1Z:land_assocC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs6sa_mszC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs4gobjC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_secalloc<sa_msz_factsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init5Logic2or00C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02C56Stdlib6ZArith6BinInt1Z7div_mulK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<R_cache_defs;img_hull_loC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<R_cache_defs;img_hull_hiK46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes3nat01I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC45stdpp9bitvector;definitions;bv_unsignedc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=R_secalloc_p2=sa_shad_factsC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_prim_defs3boxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_prim_defs5boxedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs6sapartC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5R_m2s9m2s_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_setshadow?setshadow_cellsK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_thread9tsd_cellsK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=R_secalloc_p25sa_W2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:wmono_reflC56Stdlib6ZArith6BinInt1Z7comparec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=R_secalloc_p26zal_exI47Corelib4Init5Logic2ex00C47Corelib4Init5Logic5proj2C47Corelib4Init5Logic5proj1K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z7eqb_neqc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=R_secalloc_p23zalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC45stdpp9bitvector;definitions9bv_signedC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_andC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool>negb_false_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poison8land7_psC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7v_sltiuC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3b2zC45stdpp9bitvector;definitions7bv_wrapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge;v_sltiu_b2zC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9alu_sltiuK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_subC56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_subK46Stdlib9micromega7EnvRing5PExpr06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridgeAunsigned_lit_landC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_andiC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_andiC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poisonApoison_small_postC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poison:ps_args_okK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_prim_defs5unboxK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poison8ps_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poisonApoison_small_specC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC47Corelib5Lists7ListDef6repeatC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step7zhandleC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step5zsizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zdisC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3maxC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses8or_morphC56Stdlib6ZArith6BinInt1Z8max_specC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5FrameBrw_cells_transportK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transC45stdpp9bitvector;definitions5bv_eqC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>R_secalloc_ps06ps0_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs?roundup4k_factsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs9roundup4kK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>R_secalloc_ps0>poison_fa_specC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_thread:frame_postC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_thread<thread_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_prim_defs9gcts_specC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_load8_directK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5dfactC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells5csizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step4ztgtC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacAstore_ub_of_boundC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zsepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6insideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zinsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast=munch_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac:zsep_storeC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z6ltb_geC47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepArw_cells_cb_splitC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cb_split_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cb_splitK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac9store_ctxK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5wdesc01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac6wds_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac>munch_write_wdC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs8lockw_ofC4ELinuxProcessSemantics5Riscv3Sem;amo_alignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem4sx32C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics5Riscv5Instr5instr0DK4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState:interp_effC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;lift_resultK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okK4ELinuxProcessSemantics5Riscv3Sem3eff06C4ELinuxProcessSemantics5Riscv3Sem5is_x0K4ELinuxProcessSemantics5Riscv3Sem3eff01K4ELinuxProcessSemantics5Riscv3Sem3eff07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState8step_genC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_xorC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_xorK4ELinuxProcessSemantics5Riscv5Instr5instr0EC4ELinuxProcessSemantics5Riscv3Sem5low32K4ELinuxProcessSemantics5Riscv3Sem3eff08C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>store_bytes_4'C56Stdlib6ZArith6BinInt1Z8eqb_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_srliC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C56Stdlib6ZArith6BinInt1Z9div_smallC47Corelib4Init5Logic6eq_symC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs;sec_rw_app2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cells_bytesC47Corelib5Lists7ListDef3mapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs;sec_relistZC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_stepc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=R_secalloc_p2;land4095_alC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec7evt_cutc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=R_secalloc_p27land_m8c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=R_secalloc_p2;land_ones64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallK47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiK4ELinuxProcessSemantics5Riscv5Instr5instr06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridgeBinr64_unsigned_litK4ELinuxProcessSemantics5Riscv5Instr5instr0:C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacDrw_cells_transport_sC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDmem_inv_store_cbytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast@rw_cells_frame_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast;stk_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C4ELinuxProcessSemantics5Riscv3Sem2w0I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5wdesc00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_thread3tpAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs5GSTATC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:R_sec_defs3SECC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poisonBg_got_common_flagsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poison<g_can_poisonC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_poisonPg_cf_clear_shadow_mmap_thresholdC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5R_m2s;kHighMemEndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_setshadowAg_got_real_memsetC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_setshadow=g_real_memsetC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_setshadowAmusl_memset_entryC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_thread@g_tsd_key_initedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_thread9g_tsd_keyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_thread7pth_tsdC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8R_threadBg_pthread_tsd_mainK4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr5aluop05K4ELinuxProcessSemantics5Riscv5Instr5aluop02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5R_m2s>kHighShadowEndC46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib7Numbers7BinNums1N00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;R_glue_defs;i_sec_mutexK4ELinuxProcessSemantics5Riscv5Instr6awidth01I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics5Riscv3Sem3eff00I47Corelib7Numbers7BinNums8positive00K4ELinuxProcessSemantics5Riscv5Instr5aluop06C4ELinuxProcessSemantics5Riscv3Sem2w1K4ELinuxProcessSemantics5Riscv5Instr5aluop07".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_secalloc_p2 ()) [] "h04__x1h11rh21Hh32Hkh47__arithh54__ffh66__sat0h78__varmaph85__with91kh:1qh;1xp;2p;3p;1p;4p;6p;8p;7g0000j28Tg000Lj22Tg000lj30Tg001Fj23Tg001cj27Tg002@j25Tg002]j2CTg003Nj21Tg003jj1=Tg004Jj1<Tg004jj2;Tg005Hj1:Tg005fj19Tg006Qj2LTg0074j2KTg007Wj44Tg008Bj1JTg008dj6ITg009Hj8BTg009lj2@Tg00:Nj2ATg00:hj2?Tg00;Tj3>Tg00<3j4DTg00<ej3ETg00=Fj6FTg00=bj4GTg00><j7HTf1R0g00>`R1g00??R2P2g00?_R3f0R4g00@?FHp=6g00@_R5g00A=R6f2R7'8f3R8,27=050P5f4R9f5R:/34/78505X:51589P51289159:,3:/749059X151C891168116:f6R;,2:,16[[g00A[R:#=%<:1;50%:5%95R:P1P2P2P3P51L56R<g00BGg00Bn,K5R=C4,6:%J2P:P1P2P2P3P5P=g00CSP<C4,6:EIGB1@:3P4P7g00D:R:g00DZR3'A1?47=0:3dA>560CDb5b7b8X051864A0506g00E:[[^05P4P;P8O2b4b69E89P7P4EFCGW2W3X15X;5W9o"). Qed.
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
Local Ltac zidle_end m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call_fast asegs m mm MU WM end end.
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
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Local Ltac lia ::= lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition sa_W2 (sp P SZ T : Z) : list (Z * Z) :=
  [(shad P, shad P + 512); (shad (P + 4096 + SZ), shad (P + sa_msz SZ)); (T + 2872, T + 2888); (P, P + 24);
   (i_sec_mutex, i_sec_mutex + 4); (sp - 64, sp)]%Z.

Lemma land4095_al : forall x, (0 <= x)%Z -> (x mod 4096 = 0)%Z -> Z.land 4095 x = 0%Z.
Proof.
  intros x Hx Hm. rewrite Z.land_comm. change 4095%Z with (Z.ones 12). rewrite Z.land_ones by lia.
  change (2 ^ 12)%Z with 4096%Z. exact Hm.
Qed.

Lemma land_ones64 : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land_m8 : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709551608 = (x / 8 * 8)%Z.
Proof.
  intros x Hx. change 18446744073709551608%Z with (Z.land (Z.ones 64) (Z.lnot (Z.ones 3))).
  rewrite Z.land_assoc, (Z.land_ones x 64) by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma sa_shad_facts : forall P SZ lo, (P mod 4096 = 0)%Z -> (0 < SZ /\ SZ mod 8 = 0)%Z -> (SZ + 16384 <= 2^47)%Z ->
  gobj P (sa_msz SZ) lo -> (lo <= 2^47)%Z ->
  (0x7fff8000 <= shad P /\ shad (P + 4096) = shad P + 512 /\ shad (P + 4096 + SZ) = shad P + 512 + SZ / 8
   /\ shad (P + sa_msz SZ) = shad P + sa_msz SZ / 8 /\ 8 * (SZ / 8) = SZ /\ 8 * (sa_msz SZ / 8) = sa_msz SZ
   /\ (sa_msz SZ - 4096 - SZ) / 8 = sa_msz SZ / 8 - 512 - SZ / 8
   /\ shad P + sa_msz SZ / 8 <= 0x10007fff8000
   /\ (P + sa_msz SZ <= 0x7fff7000 \/ 0x10007fff8000 <= P))%Z.
Proof.
  intros P SZ lo HP HSZ HSZ2 GP HLO.
  pose proof (sa_msz_facts SZ ltac:(lia)) as [MS1 MS2].
  destruct GP as (GP1 & GP2 & GP3 & GP4).
  assert (P8 : (P = 8 * (512 * (P / 4096)))%Z) by (pose proof (Z.div_mod P 4096 ltac:(lia)); lia).
  assert (S8 : (SZ = 8 * (SZ / 8))%Z) by (pose proof (Z.div_mod SZ 8 ltac:(lia)); lia).
  assert (M8 : (sa_msz SZ = 8 * (512 * (sa_msz SZ / 4096)))%Z) by (pose proof (Z.div_mod (sa_msz SZ) 4096 ltac:(lia)); lia).
  set (p := (P / 4096)%Z) in *. set (z := (SZ / 8)%Z) in *. set (ms := (sa_msz SZ / 4096)%Z) in *.
  assert (D1 : (P / 8 = 512 * p)%Z) by (rewrite P8; replace (8 * (512 * p))%Z with ((512 * p) * 8)%Z by lia; apply Z.div_mul; lia).
  assert (D2 : ((P + 4096) / 8 = 512 * p + 512)%Z)
    by (rewrite P8; replace (8 * (512 * p) + 4096)%Z with ((512 * p + 512) * 8)%Z by lia; apply Z.div_mul; lia).
  assert (D3 : ((P + 4096 + SZ) / 8 = 512 * p + 512 + z)%Z)
    by (rewrite P8, S8; replace (8 * (512 * p) + 4096 + 8 * z)%Z with ((512 * p + 512 + z) * 8)%Z by lia; apply Z.div_mul; lia).
  assert (D4 : ((P + sa_msz SZ) / 8 = 512 * p + 512 * ms)%Z)
    by (rewrite P8, M8; replace (8 * (512 * p) + 8 * (512 * ms))%Z with ((512 * p + 512 * ms) * 8)%Z by lia; apply Z.div_mul; lia).
  assert (D5 : (sa_msz SZ / 8 = 512 * ms)%Z)
    by (rewrite M8; replace (8 * (512 * ms))%Z with ((512 * ms) * 8)%Z by lia; apply Z.div_mul; lia).
  assert (D6 : ((sa_msz SZ - 4096 - SZ) / 8 = 512 * ms - 512 - z)%Z)
    by (rewrite M8, S8; replace (8 * (512 * ms) - 4096 - 8 * z)%Z with ((512 * ms - 512 - z) * 8)%Z by lia; apply Z.div_mul; lia).
  unfold shad, SHB. rewrite D1, D2, D3, D4, D5, D6. unfold kHighShadowEnd, img_hull_lo, img_hull_hi in *.
  clear D1 D2 D3 D4 D5 D6. clearbody p z ms. Lia.lia.
Qed.

Ltac hide_disj := repeat match goal with
  | H : (?A \/ ?B) |- _ => change (hide (A \/ B)) in H
  end.
Ltac unhide := unfold hide in *.

Lemma zl14_Hn_wide : forall n : Z, (0 <= n < 2^20)%Z -> (0 <= n < 1051200)%Z.
Proof. intros n [H1 H2]. split. exact H1. lia. Qed.

Module ZFix.
From Ltac2 Require Import Ltac2 Constr.
Import Constr.Unsafe.
Ltac2 is_arith_head (names : ident option list) (f : constr) : bool :=
  match kind f with
  | Rel k => match List.nth names (Int.sub k 1) with Some id => Ident.equal id @__arith | None => false end
  | _ => false
  end.
Ltac2 is_hn (a : constr) : bool :=
  match kind a with Var id => Ident.equal id @Hn | _ => false end.
Ltac2 rec zfix_t (names : ident option list) (c : constr) : constr :=
  if Constr.equal c constr:(1051200%Z) then constr:((2^20)%Z) else
  match kind c with
  | App f args =>
    let f' := zfix_t names f in
    let args' := Array.map (zfix_t names) args in
    if (if false then (if Int.equal (Array.length args) 2 then is_hn (Array.get args 1) else false) else false)
    then
      let hw := constr:(zl14_Hn_wide) in
      make (App f' [| Array.get args' 0; make (App hw [| Array.get args' 0; Array.get args 1 |]) |])
    else make (App f' args')
  | Lambda b bd => make (Lambda (zfix_b names b) (zfix_t (Binder.name b :: names) bd))
  | Prod b bd => make (Prod (zfix_b names b) (zfix_t (Binder.name b :: names) bd))
  | LetIn b v bd => make (LetIn (zfix_b names b) (zfix_t names v) (zfix_t (Binder.name b :: names) bd))
  | Cast x k t => make (Cast (zfix_t names x) k (zfix_t names t))
  | _ => c
  end
with zfix_b (names : ident option list) (b : binder) : binder :=
  Binder.unsafe_make (Binder.name b) (Binder.relevance b) (zfix_t names (Binder.type b)).
Ltac2 zfix_run1 (tab : string) (secs : string list) (s : string) : unit :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  Std.exact_no_check (zfix_t [] c);
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (zfix_t [] b))) (ph.(contents)).
End ZFix.
Section P2.
Variables (sp gp s4 s6 s7 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (P SZ TCX T nres n lo : Z) (mm md : word) (shj1 shj2 : list byte) (Q : machine_state -> Prop).
Hypothesis HSZ : (0 < SZ /\ SZ mod 8 = 0 /\ SZ + 16384 <= 2^47)%Z.
Hypothesis HP : (P mod 4096 = 0)%Z.
Hypothesis GP : gobj P (sa_msz SZ) lo.
Hypothesis GT : gobj T 4096 lo.
Hypothesis GX : gobj TCX 0xa0 lo.
Hypothesis APT : sapart P (sa_msz SZ) T 4096.
Hypothesis APX : sapart P (sa_msz SZ) TCX 0xa0.
Hypothesis ATX : sapart T 4096 TCX 0xa0.
Hypothesis Hn : (0 <= n < 2^20)%Z.
Hypothesis PG : sec_page m.
Hypothesis PS : ps_cells m.
Hypothesis TH : thread_cells TCX T m.
Hypothesis TS : rw_cells asegs m (T + 2872) [C8 mm; C8 md].
Hypothesis HD : rw_cells asegs m P [CB 32 (repeat (Z_to_bv 8 0) 32)].
Hypothesis SH1 : rw_cells asegs m (shad P) [CB 512 shj1].
Hypothesis SH2 : rw_cells asegs m (shad (P + 4096 + SZ)) [CB (Z.to_nat ((sa_msz SZ - 4096 - SZ) / 8)) shj2].
Hypothesis MX : rw_cells asegs m i_sec_mutex [C1 (Z_to_bv 8 0)].
Hypothesis PAD : sec_pad m.
Hypothesis NR : rw_cells asegs m i_sec_nres [C8 (Z_to_bv 64 nres); C8 (Z_to_bv 64 n)].
Hypothesis ST : stk asegs m lo (bv_unsigned sp).
Hypothesis HLOH : (kHighShadowEnd + 8 <= lo)%Z.
Hypothesis HLO : (lo <= bv_unsigned sp - 64)%Z.
Hypothesis HSP : (bv_unsigned sp <= 2^47)%Z.
Hypothesis MI : mem_inv asegs m.
Hypothesis K : forall (m' : mem) (ra t0 t1 t2 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  munch (sa_W2 (bv_unsigned sp) P SZ T) m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' P [C8 (Z_to_bv 64 P); C8 (Z_to_bv 64 (sa_msz SZ)); C8 (Z_to_bv 64 SZ); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m' (shad P) [CB 512 (repeat (Z_to_bv 8 250) 512)] ->
  rw_cells asegs m' (shad (P + 4096 + SZ))
    [CB (Z.to_nat ((sa_msz SZ - 4096 - SZ) / 8)) (repeat (Z_to_bv 8 250) (Z.to_nat ((sa_msz SZ - 4096 - SZ) / 8)))] ->
  rw_cells asegs m' (T + 2872) [C8 (Z_to_bv 64 (bv_unsigned mm + 1)); C8 (Z_to_bv 64 (bv_unsigned md + sa_msz SZ))] ->
  rw_cells asegs m' i_sec_mutex [C4 (Z_to_bv 64 1)] ->
  stk asegs m' lo (bv_unsigned sp) ->
  evt asegs Q
    (MS (mkR ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 GSTAT) (Z_to_bv 64 SEC) (Z_to_bv 64 (P + 4096)) a1 a2 (Z_to_bv 64 n)
             a4 a5 a6 a7
             (Z_to_bv 64 (sa_msz SZ)) (Z_to_bv 64 SZ) (Z_to_bv 64 P) (Z_to_bv 64 P) (Z_to_bv 64 (P + sa_msz SZ))
             (Z_to_bv 64 (P + 4096 + SZ)) (Z_to_bv 64 7) (Z_to_bv 64 (P + 4096)) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3a5c0) fc None m' (seg_rom asegs)).

Lemma sa_p2 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  evt asegs Q
    (MS (mkR ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 GSTAT) (Z_to_bv 64 SEC) (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (sa_msz SZ)) (Z_to_bv 64 SZ) s4 (Z_to_bv 64 8) s6 s7 (Z_to_bv 64 7) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3a4c4) fc None m (seg_rom asegs)).
Proof using HSZ HP GP GT GX APT APX ATX Hn PG PS TH TS HD SH1 SH2 MX PAD NR ST HLOH HLO HSP MI K.
  intros.
  pose proof (sa_msz_facts SZ ltac:(lia)) as [MS1 MS2].
  pose proof (sa_shad_facts P SZ lo HP ltac:(lia) ltac:(lia) GP ltac:(lia)) as (SR1 & SR2 & SR3 & SR4 & SR5 & SR6 & SR7 & SR8 & SRc).
  rewrite SR7 in SH2. apply (box ((sa_msz SZ - 4096 - SZ) / 8 = sa_msz SZ / 8 - 512 - SZ / 8)%Z) in SR7.
  set (z8 := (SZ / 8)%Z) in *. set (ms8 := (sa_msz SZ / 8)%Z) in *. clearbody z8 ms8.
  pose proof GP as (GP1 & GP2 & GP3 & GP4). pose proof GT as (GT1 & GT2 & GT3 & GT4). pose proof GX as (GX1 & GX2 & GX3 & GX4).
  pose proof APT as APT'. pose proof APX as APX'. pose proof ATX as ATX'.
  clear GP GT GX APT APX ATX.
  unfold sapart, img_hull_lo, img_hull_hi in *.
  unfold sec_page, i_sec_page in PG. change (INST + 0x40)%Z with 795416%Z in PG.
  change i_sec_mutex with 796032%Z in *. change i_sec_nres with 795464%Z in NR.
  change SEC with 795416%Z. change GSTAT with 796040%Z.
  unfold kHighShadowEnd in *.
  ps_cells_destr PS.
  destruct TH as ((KI & KK & TSD & T0) & TT).
  unfold g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main, tpA in KI, KK, TSD, T0.
  unfold sec_pad in PAD. change (i_sec_mutex + 1)%Z with 796033%Z in PAD.
  pose proof (munch_refl (sa_W2 (bv_unsigned sp) P SZ T) m) as MU. unfold sa_W2 in MU. change i_sec_mutex with 796032%Z in MU.
  pose proof (wmono_refl asegs m) as WM.
  hide_disj.
  zhide.
  zstep. ifF.
  do 4 zstep.
  rewrite land4095_al by lia.
  zstep. ifF.
  do 3 zstep.
  replace (Z.land (4096 + P) 7) with 0%Z by (rewrite land7_ps by lia; lia).
  do 12 zstep.
  change (Z.land (Z.land (Z.b2z (0 <? 1) + -1) 18446744073709551615) (8 + - 0)) with 0%Z.
  rewrite !(land_ones64 (0 + (4096 + P) + 7)) by lia. rewrite !(land_ones64 (0 + (4096 + P) + SZ)) by lia.
  rewrite !land_m8 by lia.
  replace ((0 + (4096 + P) + 7) / 8 * 8)%Z with (P + 4096)%Z by (Z.div_mod_to_equations; lia).
  replace ((0 + (4096 + P) + SZ) / 8 * 8)%Z with (P + 4096 + SZ)%Z by (Z.div_mod_to_equations; lia).
  replace (0 + (4096 + P) + SZ)%Z with (P + 4096 + SZ)%Z by lia.
  replace (0 + (4096 + P))%Z with (P + 4096)%Z by lia.
  replace (sa_msz SZ + P)%Z with (P + sa_msz SZ)%Z by lia.
  replace (P + 4096 + - P)%Z with 4096%Z by lia.
  zstep.
  unfold hide in GP3, GT3, GX3, SRc.
  apply box in SH1.
  call (poison_small_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ P 4096 250 lo shj1).
  1:{ unfold ps_args_ok, kLowMemEnd, kHighMemEnd, kHighShadowEnd. lia. }
  1:{ lia. }
  1:{ left. lia. }
  1:{ exact (unbox _ SH1). }
  1:{ unfold ps_cells, m2s_cells, setshadow_cells, g_got_common_flags, g_can_poison, g_cf_clear_shadow_mmap_threshold,
        g_got_real_memset, g_real_memset, musl_memset_entry, SHB, kHighMemEnd.
      refine (conj _ (conj (conj _ (conj _ _)) (conj (conj _ _) (conj _ _)))); assumption. }
  1:{ exact ST. }
  1:{ lia. }
  1:{ unfold kHighShadowEnd. lia. }
  1:{ exact MI. }
  hide_disj.
  do 3 zstep.
  replace (P + sa_msz SZ + - (P + 4096 + SZ))%Z with (sa_msz SZ - 4096 - SZ)%Z by lia.
  zstep.
  apply unbox in SR7.
  unfold hide in GP3, GT3, GX3, SRc.
  apply box in SH2.
  call (poison_fa_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (P + 4096 + SZ) (sa_msz SZ - 4096 - SZ) lo shj2).
  1:{ destruct (Z.eq_dec (sa_msz SZ - 4096 - SZ) 0) as [E0|E0].
      - left. split; [exact E0|].
        assert (EZ : (SZ mod 4096 = 0)%Z).
        { pose proof (roundup4k_facts SZ ltac:(lia)) as [R1 R2]. unfold sa_msz in E0. replace SZ with (roundup4k SZ) by lia. exact R2. }
        unfold ps0_ok, kLowMemEnd, kHighMemEnd, kHighShadowEnd. split; [Z.div_mod_to_equations; lia|].
        assert (HME : ((P + sa_msz SZ) mod 4096 = 0)%Z) by (Z.div_mod_to_equations; lia).
        destruct GP3 as [L|H]; [left; Z.div_mod_to_equations; lia| right; lia].
      - right. unfold ps_args_ok, kLowMemEnd, kHighMemEnd, kHighShadowEnd. split; [Z.div_mod_to_equations; lia| lia]. }
  1:{ rewrite SR7. exact (unbox _ SH2). }
  1:{ unfold ps_cells, m2s_cells, setshadow_cells, g_got_common_flags, g_can_poison, g_cf_clear_shadow_mmap_threshold,
        g_got_real_memset, g_real_memset, musl_memset_entry, SHB, kHighMemEnd.
      refine (conj _ (conj (conj _ (conj _ _)) (conj (conj _ _) (conj _ _)))); assumption. }
  1:{ assumption. }
  1:{ lia. }
  1:{ unfold kHighShadowEnd. lia. }
  1:{ assumption. }
  hide_disj.
  zstep.
  call (gcts_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ TCX T lo).
  1:{ unfold thread_cells, tsd_cells, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main.
      split; [split; [exact KI|split; [exact KK|split; [exact TSD|exact T0]]]|exact TT]. }
  all: try (unfold kHighShadowEnd in *; lia).
  all: try assumption.
  do 3 zstep.
  replace (Z.land (P + 4096) 7) with 0%Z by (rewrite land7_ps by lia; lia).
  do 2 zstep.
  unfold hide in APT', GT3, GT4, ATX'.
  zstep. zstep.
  hide_disj.
  zstep. ifF.
  do 4 zstep.
  rewrite (land4095_al (P + 4096)) by lia.
  zstep. ifF.
  zstep. ifF.
  zstep. ifF.
  zstep.
  replace (P + 4096 + - 4096)%Z with P by lia.
  unfold hide in APT', GP3, GP4, APX'.
  do 3 zstep.
  hide_disj.
  zstep. ifF.
  do 4 zstep.
  pose proof (lockw_of _ MX PAD) as LW. clear MX PAD. change i_sec_mutex with 796032%Z in LW.
  assert (AMO : amo_aligned AW (Z_to_bv 64 796032) = true) by (vm_compute; reflexivity).
  unfold hide in GP4, GT4, GX4.
  amo_step AMO.
  replace (sx32 (Z_to_bv 64 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  do 4 zstep.
  amo_step AMO; try fix_lit_store.
  hide_disj.
  zstep. ifF.
  zstep. zstep. ifF.
  do 2 zstep.
  replace (n ≫ 20)%Z with 0%Z by (rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia).
  zstep. ifF.
  apply (sec_rw_app2 _ P [C8 (Z_to_bv 64 P); C8 (Z_to_bv 64 (sa_msz SZ)); C8 (Z_to_bv 64 SZ)] [CB 8 _]) in HD.
  destruct HD as [HD1 HD2].
  apply (sec_relistZ _ _ _ [C8 (Z_to_bv 64 0)]) in HD2; [| vm_compute; repeat split; reflexivity | vm_compute; reflexivity].
  assert (HDF : rw_cells asegs m1 P [C8 (Z_to_bv 64 P); C8 (Z_to_bv 64 (sa_msz SZ)); C8 (Z_to_bv 64 SZ); C8 (Z_to_bv 64 0)]).
  { apply (sec_rw_app2 _ P [C8 (Z_to_bv 64 P); C8 (Z_to_bv 64 (sa_msz SZ)); C8 (Z_to_bv 64 SZ)] [C8 (Z_to_bv 64 0)]).
    split; [exact HD1| exact HD2]. }
  clear HD1 HD2.
  unfold hide in *.
  apply (K m1); [exact MU| exact WM| exact MI0| exact HDF| exact PC| exact PC0| exact TS| exact LW| exact POST].
Qed.
End P2.
