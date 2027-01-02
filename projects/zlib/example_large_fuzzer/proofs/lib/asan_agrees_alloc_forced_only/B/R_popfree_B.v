(* reloc-zl14c c0813f2e66a03fbec9569d76109eed54 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk SysStep ITree.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow R_sizeclass.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_small R_m2s R_thread R_cache_defs R_classid R_prim_defs R_mmapfixed R_ensurefa R_ensurefa_B R_popfree.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_R_popfree_B () := "C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums1Z03C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions7bv_divuC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC47Corelib4Init5Logic6eq_symC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z7div_posK46Stdlib9micromega=RingMicromega5Psatz07K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z9mod_smallC45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC45stdpp9bitvector;definitions@bv_divu_unsignedC4ELinuxProcessSemantics5Riscv3Sem7mul_divK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic4True00I47Corelib7Numbers7BinNums1N00K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K4ELinuxProcessSemantics5Riscv5Instr5mulop06K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<R_cache_defs5SB_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs6RIS_ofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs5rinfoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_sizeclass9ClassSizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9R_popfree9umap_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs4tsepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<R_cache_defs6cstatsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs2rbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9R_popfree:pfa_cells1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs7ri_coreC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8R_thread<thread_cellsK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z6to_natK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<R_cache_defs4T_okc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_popfree_B<pfa_mid_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_mmapfixed9rmap_regsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState5MSsvcI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_mmapfixed:rmap_frameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9R_popfree9pfa_frameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs9mm_gcellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;R_sizeclass?ClassSize_rangeC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1ZBmul_le_mono_nonnegC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs;round_fa_geC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs8round_faC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs@round_fa_alignedC56Stdlib6ZArith6BinInt1Z3subC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega:ZMicromega;ZArithProof03C47Corelib4Init5Logic5proj1C47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs:shad_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_popfree_B6pfa_W1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs3boxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs5boxedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs5unboxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_mmapfixed;rmap_B_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_mmapfixed;rmap_B_specC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSI47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes6option01K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd01C56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac6ibs_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac>call_ctx_introC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac8call_ctxC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init5Logic2or00C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4zdisC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5FrameFstk_transport_disjointC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenC56Stdlib6ZArith6BinInt1Z7comparec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_popfree_B6zal_exK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_cong1C45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast:sf_transMRc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_popfree_B3zalC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs;poison_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8R_thread9tsd_cellsK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8R_thread:frame_postC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_prim_defs9gcts_specC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step7zhandleC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:K4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_store8_directC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cell_updC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac9store_ctxC46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5wdesc01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac>munch_write_wdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>rw_cells_writeC56Stdlib6ZArith6BinInt1Z9add_assocC4ELinuxProcessSemantics5Riscv3Sem;amo_alignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics5Riscv5Instr5instr0FK4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState:interp_effC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;lift_resultK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okK4ELinuxProcessSemantics5Riscv3Sem3eff06C4ELinuxProcessSemantics5Riscv3Sem5is_x0K4ELinuxProcessSemantics5Riscv3Sem3eff01K4ELinuxProcessSemantics5Riscv3Sem3eff08K4ELinuxProcessSemantics5Riscv3Sem3eff07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step=wa_of_Z_to_bvC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDrw_cells_store_ok_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>store_bytes_8'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8load_u64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState8step_genC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_subC56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_subK4ELinuxProcessSemantics5Riscv5Instr5instr0BK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_popfree_B8pfa_newcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_doneK46Stdlib9micromega7EnvRing5PExpr06c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_popfree_B8divu_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree4nretC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC47Corelib5Lists7ListDef6repeatC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3TacDrw_cells_transport_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv5Instr5instr06C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDmem_inv_store_cbytesC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem:length_le8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac6wds_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac;stk_write_hC4ELinuxProcessSemantics5Riscv3Sem7amo_valC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<R_cache_defs;img_hull_loC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<R_cache_defs;img_hull_hiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5R_m2s>kHighShadowEndI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init5Logic4True01I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addI4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8R_thread@g_tsd_key_initedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8R_thread9g_tsd_keyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8R_thread7pth_tsdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8R_threadBg_pthread_tsd_mainK4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5wdesc00K4ELinuxProcessSemantics5Riscv5Instr5amoop02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8R_thread3tpAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9R_popfree9pfa_retB1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9R_popfree>str_regiondataC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<R_cache_defs4INSTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_mmapfixed=mmap_ecall_pcI4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd00C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K47Corelib7Numbers7BinNums1N01K4ELinuxProcessSemantics5Riscv5Instr6awidth02I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics5Riscv3Sem3eff00I47Corelib7Numbers7BinNums8positive00K4ELinuxProcessSemantics5Riscv5Instr5aluop02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;R_popfree_B8pfa_retEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:R_ensurefa9efs_entry".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_R_popfree_B ()) [] "h04__x1h11rh21Hh32Hkh47__arithh54__ffh66__sat0h78__varmaph85__with91kh:1qh;1xp;2p;3p;1p;4p;6p;8p;7g0000j28Tg000Lj22Tg000lj30Tg001Fj23Tg001cj27Tg002@j25Tg002]j2CTg003Nj21Tg003jj1=Tg004Jj1<Tg004jj2;Tg005Hj1:Tg005fj19Tg006Qj2LTg0074j2KTg007Wj44Tg008Bj1JTg008dj6ITg009Hj8BTg009lj2@Tg00:Nj2ATg00:hj2?Tg00;Tj3>Tg00<3j4DTg00<ej3ETg00=Fj6FTg00=bj4GTg00><j7HTf1R0g00>`R1g00??R2P2g00?_R3f0R4g00@?FHp=6g00@_R5g00A=R6f2R7'8f3R8,27=050P5f4R9f5R:/34/78505X:51589P51289159:,3:/749059X151C891168116:f6R;,2:,16[[g00A[R:#=%<:1;50%:5%95R:P1P2P2P3P51L56R<g00BGg00Bn,K5R=C4,6:%J2P:P1P2P2P3P5P=g00CSP<C4,6:EIGB1@:3P4P7g00D:R:g00DZR3'A1?47=0:3dA>560CDb5b7b8X051864A0506g00E:[[^05P4P;P8O2b4b69E89P7P4EFCGW2W3X15X;5W9o"). Qed.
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
Notation mem := (word -> option byte).

Definition pfa_retE : Z := 0x3aedc.

Definition pfa_newc (auser muser msz size : Z) : Z := ((muser + msz - auser) / size)%Z.

Lemma divu_lit : forall a b, (0 <= a < 2^64)%Z -> (0 < b < 2^64)%Z ->
  mul_div M_DIVU (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a / b).
Proof.
ltac2:(KReplay.run1 (kr_t_R_popfree_B ()) [] "p'0h04__x1h14__p1h27__arithh36__sat0h46__sat1h54__ffh68__varmaph75__with81zh91Hh:2Hah;4__p2h<4__x2h=1bh>2b1h?2b2h@1nhA1xhB1yhC2HbhD1ai004div0p;1p;2p;3p;4p;6p;5p;7p;8p100EWp4p7210g00FCR0p4p710p8g00Faj10Tg00GFj1FTg00Gdj2zTg0000j22Tg00HAR1j26Tg00H\j1\Tg00I:j1=Tg00I]j2>Tg00J:j1UTg00JXj24Tg00K>j3GTg002@j2:Tg000lj33Tg00Kdj1KTg00L=j2aTg00L^j2`Tg00MFj3^Tg003jj1]Tg004Jj1[Tg004jj2MTg005Hj1XTg005fj1WTg006Qj2ITg0074j2HTg008Bj1TTg007Wj4ATg008dj6PTg009lj2QTg00:Nj2OTg00:hj2RTg00;Tj3STg00<3j4yTg00Mjj4NTg00NFj21Tg00O0j3xTg00OTj2wTg000Lj2vTg00P:j4oTg00P[j2gTg00QDj1LTg00Qcj2DTg00RLj3fTg00S5j3JTg00S^j2eTg00TJj3bTg00Tjj1cTg00UHj4dTg00Ufj3_Tg00VIj3hTg001Fj2iTg00Vlj5jTg00WXj4kTg00X3j3lTg00XVj2mTP0j6?Tg00YEj2CTg00Zlj3ZTg00=Fj6pTg00[[j4qTg003Nj2YTg00><j7rTg00\Ej6sTg00\ij7tTg009Hj8uTg00A=R0f0R2'Yp=9%02#0#0#0p=Vg00D:R3g00]MR4732p=Eg00@_R5f1R6;32p=5P5P6g00BGP2CAp=@P6g00>`R7g00??R8P8g00?_R9P2g00@?Frp=;P6P7P8P8P9P2Esp=Bf2R:P7P8P8P9P6P2Ftp=<f3R;P7P8P8P9P:P6P2Gup=7%02#0p=n%02#0#0#0#0#0#0#0p=8%96R<g00BnR=#0R>#FR?%0>#VR@#FRA'zRB,26RC'6RD1206RE/6CP5P:%\@RF#=RGP3PG1>20%U=,4FRHf4RI,4FRJ14F;RK5GFn01100000200001:I;,4F33X85P31>:0RLP4P11>62#E15:6#KRM[1562#K1>:6#E[RN1>;:#E\M1a62P2n2001000000120000000XB5XA5PN^B5^A5P2P;P01`?ARN120?%9A120B[[RM%9?ROg00]mRPA^?A6UW:RA%9B\P^:OROp-0RPg00A[RQ#]RR%[QRS1M56RT%X5RU%W5RV1I50RW1H5=R='@,;VRX1BV;RY5<VRZ%T8R[PVP7P8P8P9P5P=g00CSPWCA,;VEPC71QV9R9P2P:g00DZR8,O31R2:=338dAS506CyR8b5b6b7X05W11202R7/66R\A3560g00E:[[^05^1PP2f6R]/2BP]PIO3b2b3b4O3b9CNA334LP3P4P3PGP2PHf5RH,4FR4=GFJRLn01100000200001:HIR^,4FR_53GX=3g00^IR3%=2R`%=6RaP1%=:?36211;:11;6'5R1[11:611:2'5%=;?3:6[Rb%=I?3;:\1Ax:62P2n2001000000120000000W?W>W@Pb^?a^>`^@3P2PFPLP_P511F4R311FJR`':1:]HRa,4F,1FRb,52X85P5PI14F],1F/:2/5bX85P5PH1:2H/5bX85P51wF^Rb15a2X85P51v^BP^%9^12^BPHPIPNPMPAPOPRPSPTPUPVP5PWg00^gP=CA,;VRa=<VYP[PaC7P9P8b5b6b7X05X1P%92RY/66P<[^05^1PP2f8R</2BP<P]O3b2b3b4PNPMPAPOPRPSPTPUPVPZP[PXC7P9P8b5b6b7X05X1PPE\\^05^1PP2f7R\/2BRZP\PHO3b2b3b4R1CoPHPIPBP1PNPMPAPO%n@#8#8#8#8#8#8#8#F,g5g00_NR@#LR1#L,D55f51D511D5@5J55J5g00_m'e=bQRPSP51M5:P6%c5CdPUPV1H5>R>,@W,;V1BVI5<VP[PV1BVH1I5?=_5FR?,@=,;VRW5<VP[Ah5>?,@=,;VC7C7P9P8b5b6b7X05X<5X1PX;P16E:16IC1i;B,2:[[^05^<5^1P^;PP2%9<PZP\P<PHP]O6b2b3b4DjCk9l^BCN15^be11F_1mF^E?P3PNPMPAPOPRPSPTPUPVA<VaWRaP[PaC7P9P8b5b6b7X05122BRB,6YPD[^05P2P<P]O2b2b3b4,CHE?P`PNPMPAPOPRPSPTPUPVA<VXWP[PaC7P9P8b5b6b7X05R8167BPD[^05RDP2P\PHO2b2b3b4,CIE?11FLAZF4JE?O4b91>;0P2Epb914F:R0,1FPNPMPAPOP8PDP2PHP;O2b2b3b4,C:E?PFg00`YPKP0Cq1:;:,4F53GeWCW:X=5XD5o"). Qed.

Section PFAB.
Variable PC : mem -> Prop.
Hypothesis HPS : poison_stmt PC.
Hypothesis HPF : PC_framed PC.

Definition pfa_W1 (sp : word) (SB c R muser msz sa sn T : Z) : list (Z * Z) :=
  [(rb SB c + muser, rb SB c + muser + msz); (sa, sa + sn); (T + 2792, T + 2800); (T + 2872, T + 2888); (R + 48, R + 56);
   (bv_unsigned sp - 464, bv_unsigned sp)]%Z.

Definition pfa_mid_post (ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (SB c R nfree mfa auser muser msz sa sn T TCX : Z) (mm0 md0 : word) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 pfa_retE) (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp t0' t1' t2' (Z_to_bv 64 R)
                  (Z_to_bv 64 (nfree + pfa_newc auser muser msz (ClassSize c))) (Z_to_bv 64 INST) (Z_to_bv 64 R)
                  (Z_to_bv 64 (rb SB c)) (Z_to_bv 64 (nfree + pfa_newc auser muser msz (ClassSize c))) a4' a5' a6' a7'
                  (Z_to_bv 64 (rb SB c)) (Z_to_bv 64 (pfa_newc auser muser msz (ClassSize c))) (Z_to_bv 64 (muser + msz - auser))
                  (Z_to_bv 64 (ClassSize c)) (Z_to_bv 64 INST) s7 s8 s9 s10 s11 t3' t4' t5' t6') F
             (Z_to_bv 64 efs_entry) fc None m' (seg_rom bsegs)
    /\ munch (pfa_W1 sp SB c R muser msz sa sn T) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ pfa_frame m' sp ra s0o s1o s2o s3o s4o s5o s6o
    /\ rw_cells bsegs m' (rb SB c + muser) [CB (Z.to_nat msz) (repeat (Z_to_bv 8 0) (Z.to_nat msz))]
    /\ rw_cells bsegs m' sa [CB (Z.to_nat sn) (repeat (Z_to_bv 8 250) (Z.to_nat sn))]
    /\ ri_core m' R nfree mfa auser (muser + msz)
    /\ rw_cells bsegs m' (T + 2872) [C8 (Z_to_bv 64 (bv_unsigned mm0 + 1)); C8 (Z_to_bv 64 (bv_unsigned md0 + msz))]
    /\ (exists w, rw_cells bsegs m' (T + 2792) [C8 w])
    /\ mm_gcells m' /\ thread_cells TCX T m' /\ PC m'
    /\ stk bsegs m' lo (bv_unsigned sp - 64).

Lemma pfa_mid_spec : forall ra sp gp t0 t1 t2 a6 s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (ACEIL SB c R k nfree mfa auser muser msz sa sn T TCX : Z)
    (mm0 md0 w0 : word) (shj : list byte) (lo : Z),
  SB_ok ACEIL SB -> (1 <= c <= 31)%Z -> R = rinfo (RIS_of SB) c ->
  (0 <= auser <= muser)%Z -> (muser < auser + k * ClassSize c)%Z -> (1 <= k <= 64)%Z -> (muser mod 2^18 = 0)%Z ->
  msz = umap_size auser muser k (ClassSize c) -> (muser + msz <= 0xE0000000)%Z ->
  (0 <= nfree < 2^32)%Z -> (0 <= mfa <= 2^29)%Z ->
  sa = shad (rb SB c + muser) -> sn = (msz / 8)%Z ->
  tsep ACEIL SB T TCX ->
  pfa_cells1 m sp ra s0o s1o s2o s3o s4o s5o s6o R (cstats T) (rb SB c) muser msz lo ->
  ri_core m R nfree mfa auser muser ->
  thread_cells TCX T m ->
  rw_cells bsegs m (T + 2792) [C8 w0] ->
  rw_cells bsegs m (T + 2872) [C8 mm0; C8 md0] ->
  rw_cells bsegs m sa [CB (Z.to_nat sn) shj] ->
  PC m ->
  (ACEIL <= lo)%Z -> (kHighShadowEnd + 8 <= lo)%Z -> (lo <= bv_unsigned sp - 464)%Z -> (bv_unsigned sp <= 2^47)%Z ->
  mem_inv bsegs m ->
  evt bsegs (pfa_mid_post ra sp gp (Z_to_bv 64 tpA) s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 F fc SB c R nfree mfa
               auser muser msz sa sn T TCX mm0 md0 lo m)
    (nret (MSsvc (rmap_regs (Z_to_bv 64 pfa_retB1) (Z_to_bv 64 (bv_unsigned sp - 64)) gp (Z_to_bv 64 tpA) t0 t1 t2 a6
                           (rb SB c + muser) msz (Z_to_bv 64 str_regiondata) (Z_to_bv 64 (ClassSize c)) (Z_to_bv 64 INST)
                           s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m (seg_rom bsegs))
          (mkEffect (Z_to_bv 64 (rb SB c + muser)) [] [(Z_to_bv 64 (rb SB c + muser), Z_to_bv 64 msz)])).
Proof.
  intros until lo. intros HSB Hc ER Hau Htot Hk Hmual Emsz Hcap Hnf Hmfa Esa Esn HTS
    AC RC TC SAM ST8 SH PCm HLO HLOH HLO2 HSP MI.
  destruct HTS as (HT & HTCX0 & HTCX1 & HTCXI & SEPT & SEPTCX & SEPTT & OUTT & OUTTCX).
  destruct HSB as (HSB1 & HSB2 & HSB3 & HSB4). destruct HT as (HT1 & HT2 & HT3 & HT4 & HT5).
  destruct AC as (FM & FR & ST & GC). unfold pfa_frame in FR.
  unfold ri_core in RC. unfold kHighShadowEnd, img_hull_lo, img_hull_hi, cstats in *. unfold rinfo, RIS_of in ER.
  pose proof (ClassSize_range c Hc) as HCS.
  assert (Hks : (k * ClassSize c <= 2^22)%Z).
  { assert (H1 : (k * ClassSize c <= 64 * 65536)%Z) by (apply Z.mul_le_mono_nonneg; lia). lia. }
  pose proof (round_fa_ge (auser + k * ClassSize c - muser) ltac:(lia)) as RG.
  pose proof (round_fa_aligned (auser + k * ClassSize c - muser)) as RA.
  unfold umap_size in Emsz. rewrite <- Emsz in RG, RA.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = (bv_unsigned sp - 64)%Z).
  { apply unsigned_lit. pose proof (bv_unsigned_in_range 64 sp) as Hr. unfold bv_modulus in Hr. cbn [Z.of_N] in Hr. lia. }
  rewrite Esp in ST.
  assert (UM : (SB + 2^32 <= rb SB c + muser /\ rb SB c + muser + msz <= SB + 2^37)%Z) by (unfold rb; lia).
  assert (Hn8 : ((rb SB c + muser) mod 8 = 0 /\ msz mod 8 = 0)%Z).
  { unfold rb. split; Z.div_mod_to_equations; lia. }
  destruct (shad_range (rb SB c + muser) msz ltac:(lia) ltac:(lia) (proj1 Hn8) (proj2 Hn8) ltac:(lia)) as (SH1 & SH2 & SH3).
  rewrite <- Esa in SH1, SH2. rewrite <- Esn in SH2, SH3. unfold kHighShadowEnd in SH2.
  assert (Hmsz0 : (0 < msz)%Z) by lia. assert (Hsn : (0 < sn)%Z) by lia.
  pose proof (munch_refl (pfa_W1 sp SB c R muser msz sa sn T) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold pfa_W1 in MU.
  pose proof GC as GC0. apply box in TC, GC0, PCm.
  apply box in Emsz, Esa, Esn, Hmual, HSB2, HT2, Hn8, HT5, HTCXI, SEPTT, OUTT, OUTTCX, SEPTCX, SEPT, SH3, RA, RG, Hks, Htot, Hk.

  pose proof (unbox _ SEPT) as SEPT'.
  eapply evt_cut; [eapply (rmap_B_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m _ _ _ _ _ (rb SB c + muser) msz _ lo) |
                   post_call bsegs m].
  1:{ unfold img_hull_hi. lia. }
  1:{ lia. }
  1:{ lia. }
  1:{ exact FM. }
  1:{ exact GC. }
  all: rewrite ?Esp; try lia; try assumption.
  clear POST SEPT'.
  lazymatch type of MU with munch _ _ ?mc =>
    pose proof (munch_refl [(sa, sa + sn); (T + 2792, T + 2800); (T + 2872, T + 2888); (R + 48, R + 56);
                            (bv_unsigned sp - 464, bv_unsigned sp)]%Z mc) as MU2;
    pose proof (wmono_refl bsegs mc) as WM2; rename mc into m1 end.
  apply box in PC0.
  unfold pfa_retB1.
  replace (ret_pc (Z_to_bv 64 241256)) with (Z_to_bv 64 241256) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  zhide.
  zstep. ifF.
  zstep.
  zstep. ifF.
  do 3 zstep.
  zstep.

  pose proof (unbox _ Esa) as Esa'. pose proof (unbox _ Esn) as Esn'. pose proof (unbox _ Hn8) as Hn8'.
  rewrite Esa', Esn' in SH.
  assert (PCm1 : PC m1).
  { pose proof (unbox _ HT5). apply (HPF m m1 _ (unbox _ PCm) MU WM). unfold img_hull_lo, img_hull_hi. cbn [disjoint_from]. lia. }
  pose proof (unbox _ OUTT) as OUTT'.
  eapply evt_cut; [eapply (HPS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (rb SB c + muser)%Z msz lo shj) | ].
  1-3: try unfold zal in *; lia. 1: unfold kHighShadowEnd; lia. 1: lia. 1: exact SH. 1: exact PCm1. 1: exact PC1.
  1-3: unfold kHighShadowEnd; rewrite ?Esp; lia. 1: assumption.
  intros ms' PO. destruct_exs PO. destruct PO as [E [MUc [WMc [MIc PO]]]]. subst ms'.
  rewrite <- Esa', <- Esn' in MUc, PO. clear Esa' Esn' Hn8' SH PCm1.
  lazymatch type of MUc with munch _ _ ?mc => transport_after_call bsegs m1 mc MUc WMc; rename mc into m2 end.
  clear MUc WMc MI0 OUTT'.
  destruct PO as (SHN & ST1 & PCm2). clear PCm2.
  pose proof (munch_refl [(T + 2792, T + 2800); (T + 2872, T + 2888); (R + 48, R + 56);
                          (bv_unsigned sp - 464, bv_unsigned sp)]%Z m2) as MU3.
  pose proof (wmono_refl bsegs m2) as WM3.
  apply box in SHN.
  replace (ret_pc (Z_to_bv 64 241284)) with (Z_to_bv 64 241284) by (symmetry; apply ret_pc_even; [lia|reflexivity]).

  zstep.
  destruct (unbox _ TC) as [(KI & K & TS & T0) TT].
  unfold g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main in KI, K, TS, T0.
  pose proof (unbox _ HT5) as HT5'.
  tr_from m MU WM KI. tr_from m MU WM K. tr_from m MU WM TS. tr_from m MU WM T0.
  clear HT5'.
  pose proof (unbox _ SEPTCX) as SEPTCX'. pose proof (unbox _ OUTTCX) as OUTTCX'. pose proof (unbox _ SEPTT) as SEPTT'.
  tr_from m MU WM TT.
  clear SEPTCX' OUTTCX' SEPTT'.
  call (gcts_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ TCX T lo).
  1:{ unfold thread_cells, tsd_cells, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main.
      split; [split; [exact KI|split; [exact K|split; [exact TS|exact T0]]]|exact TT]. }
  all: rewrite ?Esp in *; try lia; try assumption.
  clear KI K TS T0 TT.

  pose proof (unbox _ SEPT) as SEPT'.
  do 6 zstep.
  do 2 zstep.
  assert (AMO : amo_aligned AD (Z_to_bv 64 (T + 2792)) = true).
  { try unfold zal in *. unfold amo_aligned, amo_bytes. rewrite unsigned_lit by lia. apply Z.eqb_eq. pose proof (unbox _ HT2). lia. }
  amo_step AMO.
  do 4 zstep.
  do 8 zstep.
  rewrite divu_lit by lia. rewrite unsigned_lit by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  replace ((muser + msz + - auser) / ClassSize c)%Z with (pfa_newc auser muser msz (ClassSize c)) by (unfold pfa_newc; f_equal; lia).

  pose proof (unbox _ OUTT) as OUTT'.
  apply unbox in PC0, SHN.
  tr_from m1 MU2 WM2 PC0. tr_from m2 MU3 WM3 SHN.
  clear OUTT'.
  destruct (unbox _ TC) as [(KI & K & TS & T0) TT].
  unfold g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main in KI, K, TS, T0.
  destruct (unbox _ GC0) as (G1 & G2 & G3 & G4 & G5).
  pose proof (unbox _ HT5) as HT5'.
  tr_from m MU WM KI. tr_from m MU WM K. tr_from m MU WM TS. tr_from m MU WM T0.
  tr_from m MU WM G1. tr_from m MU WM G2. tr_from m MU WM G3. tr_from m MU WM G4. tr_from m MU WM G5.
  lazymatch type of MU with munch _ _ ?mc =>
    assert (PCf : PC mc) by (apply (HPF m mc _ (unbox _ PCm) MU WM); unfold img_hull_lo, img_hull_hi; cbn [disjoint_from]; lia) end.
  clear HT5'.
  pose proof (unbox _ SEPTCX) as SEPTCX'. pose proof (unbox _ OUTTCX) as OUTTCX'. pose proof (unbox _ SEPTT) as SEPTT'.
  tr_from m MU WM TT.
  unfold efs_entry, pfa_retE.
  finish.
  1:{ eexists. eassumption. }
  1:{ unfold mm_gcells. repeat (split; [assumption|]). assumption. }
  1:{ unfold thread_cells, tsd_cells, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main.
      split; [split; [exact KI|split; [exact K|split; [exact TS|exact T0]]]|exact TT]. }
Qed.
End PFAB.
