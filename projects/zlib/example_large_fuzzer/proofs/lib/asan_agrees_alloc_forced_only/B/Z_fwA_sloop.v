(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model Z_fw_slide Z_fw_read.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_fwA_defs Z_bkit Z_fwA_w0.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_fwA_sloop () := "C46Stdlib5Lists4List2hdC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface;arr_get_setK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3b2zK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z8leb_specC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z6ltb_geK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic6eq_symI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z3powK46Stdlib9micromega7EnvRing5PExpr06K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z9mod_smallK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z9land_commC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula07K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z8land_0_lC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<FillWinModel3shmC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<FillWinModel9shm_smallK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega5Psatz06K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwC46Stdlib5Lists4List2InK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K47Corelib4Init9Datatypes4prod01I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_defl_iface4fw_WC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview4av16C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Z_fwA_w03fwRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSI47Corelib4Init5Logic2ex00C47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep<dlayA_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep4dl_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_drep6di_topC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview<av16_zlengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:wmono_reflC56Stdlib6ZArith6BinInt1Z6to_natK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState:interp_effC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;lift_resultC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState8step_genK47Corelib4Init5Logic3and01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_srliC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv7Prelude4zextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib2FP9bv_lit_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit6shz_rdC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast?sf_install_loadC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview8av16_nthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit;u16arr_readC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem4zx16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem@zext_extract_le2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7v_addiwC45stdpp9bitvector;definitions8bv_swrapC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_sltuC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7ZBridge:v_sltu_b2zC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec8alu_sltuC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec5v_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MStateAunsigned_lit_wrapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7alu_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<FillWinModel9shm_rangeC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith6BinInt1Z8max_specC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview;av16_lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit?u16arr_store_okC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step>store_bytes_2'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview:av16_writeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit6u16arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem=mem_inv_storeC46Stdlib9micromega;ZifyClasses3injC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem:length_le2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5dfactK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac4ibnd01C47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Tac9store_ctxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9StoreFast=munch_write_nC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface4parrC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init3Nat3subC46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_inbC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_monoC56Stdlib6ZArith6BinInt1Z6eqb_eqK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<FillWinModelDslide_hash_loop_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast:sf_evt_memc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_fwA_sloop9shm_machAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_dkit=bv_swrap32_idC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit:zx16_smallC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec8evt_stepC46Stdlib5Arith6Wf_nat9lt_wf_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P5Z_kit4u16sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z9DeflateLz?slide_hash_loopC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses5mkappC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC56Stdlib6ZArith6BinInt1Z3maxI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_setC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z8inj_succI4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib7Numbers7BinNums1N01C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Z_fwA_defs7FW_SH1XC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Z_fwA_defs6FW_SH1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_dimgA3haIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_fwA_sloop5S_INhK4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K4ELinuxProcessSemantics5Riscv5Instr5aluop07I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K4ELinuxProcessSemantics5Riscv5Instr5msize01I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5msize02K4ELinuxProcessSemantics5Riscv5Instr5aluop05K4ELinuxProcessSemantics5Riscv5Instr5aluop02K4ELinuxProcessSemantics5Riscv5Instr5aluop0:C46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Z_fwA_defs7FW_SH2XC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Z_fwA_defs6FW_SH2c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_fwA_sloop5S_INp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bsegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

Ltac dsred_in H :=
  cbn [set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead
       set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size
       set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start
       set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead
       set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match
       set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc
       set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
       set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len
       set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk
       set_prev_blk set_head_blk set_pending_buf_blk set_strm
       ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead
       ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size
       ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start
       ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
       ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
       ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
       ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len
       ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len
       ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
       ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
       cset_msg cset_data_type cset_adler
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg
       cs_data_type cs_adler
       fst snd] in H.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Lemma shm_machA : forall v, 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? 32768) + -1) mod 18446744073709551616) ((v + Z.opp 32768) mod 18446744073709551616) = shm 32768 v.
Proof.
  intros v Hv. rewrite shm_small by lia. destruct (Z.leb_spec 32768 v) as [C|C].
  - rewrite (Z.mod_small (v + Z.opp 32768)) by lia. replace (v <? 32768) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
  - replace ((v + Z.opp 32768) mod 18446744073709551616) with (v - 32768 + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    replace (v <? 32768) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
Qed.

Section SL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z) (gp tp : word) (me : mem).
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LO : lo + 512 <= sp.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis AM : forall m', munch (fw_W L lo sp) me m' -> wmono bsegs me m' -> ART RT Σ m'.
Lemma S_INs : In (dl_As L, 5968) (rt_live RT Σ).
Proof.
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs ["SL"]) "p% p,2LVp/K47Corelib4Init9Datatypes4prod01S  p/I47Corelib7Numbers7BinNums1Z00S !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_Asp,1LS #O1p/K47Corelib7Numbers7BinNums1Z02S $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O4S %p/K47Corelib4Init5Logic2or02S &p/I47Corelib4Init5Logic2eq00S 'p/I47Corelib4Init9Datatypes4prod00Q !Q !O2S (Q  Q !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbQ #O1Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S $O4Q %O3p/C46Stdlib5Lists4List2InS )Q (Q %p/K47Corelib4Init9Datatypes4list02S *Q (Q  Q !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhQ #O1Q $O4S +Q *Q (Q  Q !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApQ #O1Q $O4S ,Q *Q (Q  Q !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AwQ #O1Q $O4S $Q *Q (Q %p/K47Corelib4Init9Datatypes4list01Q (O1S *O3S #O3S !O3S  O3O3Q &Q 'Q (Q +Q %O3Q )Q (Q %Q  O3Q &Q 'Q (Q ,Q %O3Q )Q (Q %Q !O3Q &Q 'Q (Q $Q %O3Q )Q (Q %Q #O3p/K47Corelib4Init5Logic2or01Q 'Q (Q %Q %O3Q )Q (Q %Q *O3p/K47Corelib4Init5Logic2eq01Q (Q %O2O3O3O3O3O3O2o")).
 Qed.
Lemma S_INw : In (dl_Aw L, 65536) (rt_live RT Σ).
Proof.
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs ["SL"]) "p% p,2LVp/K47Corelib4Init9Datatypes4prod01S  p/I47Corelib7Numbers7BinNums1Z00S !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_Awp,1LS #O1p/K47Corelib7Numbers7BinNums1Z02S $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S %O4S &p/K47Corelib4Init5Logic2or02S 'p/I47Corelib4Init5Logic2eq00S (p/I47Corelib4Init9Datatypes4prod00Q !Q !O2S )Q  Q !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AbQ #O1Q %O4Q &O3p/C46Stdlib5Lists4List2InS *Q )Q &p/K47Corelib4Init9Datatypes4list02S +Q )Q  Q !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AhQ #O1Q %O4S ,Q +Q )Q  Q !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_ApQ #O1Q %O4S %Q +Q )Q &Q +Q )Q  Q !Q !p/C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_drep5dl_AsQ #O1Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O4p/K47Corelib4Init9Datatypes4list01Q )O1O3S $O3S #O3S !O3O3Q 'Q (Q )Q ,Q &O3Q *Q )Q &Q !O3Q 'Q (Q )Q %Q &O3Q *Q )Q &Q #O3p/K47Corelib4Init5Logic2or01Q (Q )Q &Q &O3Q *Q )Q &Q $O3p/K47Corelib4Init5Logic2eq01Q )Q &O2O3O3O3O3O2o")).
 Qed.
Lemma S_INp : In (dl_Ap L, 65536) (rt_live RT Σ).
Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma S_INh : In (dl_Ah L, 65536) (rt_live RT Σ).
Proof. apply LV. right. left. reflexivity. Qed.

Lemma fwA_shloop1 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 -> munch (fw_W L lo sp) me m -> wmono bsegs me m ->
  u8arr bsegs m (dl_Ah L) (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x14' x15' m',
      ms' = MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ah L - 2)) (wz 32768) (wz 0) (wz (dl_Ah L)) x14' x15' x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
               F (wz FW_SH1X) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ah L, dl_Ah L + 65536)] m m' /\ wmono bsegs m m'
      /\ munch (fw_W L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ u8arr bsegs m' (dl_Ah L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k 32768) 32768)))
    (MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ah L + 2 * (k - 1))) (wz 32768) (wz k) (wz (dl_Ah L + 2 * k)) x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_SH1) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO SPH AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold fwR, FW_SH1. unfold fw_W in MU, AM |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof S_INh as INh.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ah L, dl_Ah L + 65536)] m) as MU0. pose proof (wmono_refl bsegs m) as WM0.
  gF. zstep. zstep. zstep. zstep. if_false.
  zstep. replace (wz (dl_Ah L + 2 * k + -2)) with (wz (dl_Ah L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a 32768 (dl_Ah L) (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machA (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rsh.
  st16 ARR a 32768 (dl_Ah L) (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (dl_Ah L + 2 * (k - 1) + -2)) with (wz (dl_Ah L + 2 * (k - 1 - 1))) by (f_equal; lia).
    replace (wz (dl_Ah L + 2 * (k - 1))) with (wz (dl_Ah L + 2 * (k - 1))) by reflexivity.
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono; [eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _); [lia| lia| exact MU| exact WM| exact ARR| rewrite arr_len_set; exact LEN| | assumption]|].
    { intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rsh| apply RNG; exact Hi]. }
    cbv beta. intros ms' (y14 & y15 & m2 & -> & MU2 & WM2 & REST). exists y14, y15, m2.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]| exact REST].
  -
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (dl_Ah L + 2 * (k - 1) + -2)) with (wz (dl_Ah L - 2)) by (f_equal; lia). replace (wz (dl_Ah L + 2 * (k - 1))) with (wz (dl_Ah L)) by (f_equal; lia).
    replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    zstep. apply evt_done. unfold FW_SH1X. do 3 eexists.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.

Lemma fwA_shloop2 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 -> munch (fw_W L lo sp) me m -> wmono bsegs me m ->
  u8arr bsegs m (dl_Ap L) (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x14' x15' m',
      ms' = MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ap L - 2)) (wz 32768) (wz (dl_Ap L)) (wz 0) x14' x15' x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
               F (wz FW_SH2X) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ap L, dl_Ap L + 65536)] m m' /\ wmono bsegs m m'
      /\ munch (fw_W L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ u8arr bsegs m' (dl_Ap L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k 32768) 32768)))
    (MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ap L + 2 * (k - 1))) (wz 32768) (wz (dl_Ap L + 2 * k)) (wz k) x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_SH2) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO SPH AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold fwR, FW_SH2. unfold fw_W in MU, AM |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof S_INp as INp.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 65536)] m) as MU0. pose proof (wmono_refl bsegs m) as WM0.
  gF. zstep. zstep. zstep. zstep. if_false.
  zstep. replace (wz (dl_Ap L + 2 * k + -2)) with (wz (dl_Ap L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a 32768 (dl_Ap L) (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machA (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rsh.
  st16 ARR a 32768 (dl_Ap L) (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (dl_Ap L + 2 * (k - 1) + -2)) with (wz (dl_Ap L + 2 * (k - 1 - 1))) by (f_equal; lia).
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono; [eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _); [lia| lia| exact MU| exact WM| exact ARR| rewrite arr_len_set; exact LEN| | assumption]|].
    { intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rsh| apply RNG; exact Hi]. }
    cbv beta. intros ms' (y14 & y15 & m2 & -> & MU2 & WM2 & REST). exists y14, y15, m2.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]| exact REST].
  - replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (dl_Ap L + 2 * (k - 1) + -2)) with (wz (dl_Ap L - 2)) by (f_equal; lia). replace (wz (dl_Ap L + 2 * (k - 1))) with (wz (dl_Ap L)) by (f_equal; lia).
    replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    zstep. apply evt_done. unfold FW_SH2X. do 3 eexists.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.
End SL.
