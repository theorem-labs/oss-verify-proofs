(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zp_fw_model Zp_fw_slide Z_fw_read.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_env Zp_defl_iface Zp_fwA_defs Zp_bkit Zp_fwA_w0.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KRzUD.
Ltac2 kr_t_Zp_fwA_sloop () := "C46Stdlib5Lists4List2hdC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface;arr_get_setK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3b2zK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z8leb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z6ltb_geK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic6eq_symI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z3powK46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z9land_commC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z8land_0_lC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel3shmC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel9shm_smallK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3oppc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_fwA_sloop9shm_machAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_ApC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_wsI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_lbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AhC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_hsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AsC46Stdlib5Lists4List2InK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K47Corelib4Init9Datatypes4prod01I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zp_defl_iface4fw_WC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4av16C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zp_fwA_w03fwRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSI47Corelib4Init5Logic2ex00C47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep<dlayA_rangesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep4dl_SC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep6di_topC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_dkit;dlayA_sizesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview<av16_zlengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_srliC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics5Riscv7Prelude4zextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_srliK4ELinuxProcessSemantics5Riscv5Instr5instr09C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:C45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib2FP9bv_lit_eqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_dkit=dlayA_eighthsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit6shz_rdC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview8av16_nthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit;u16arr_readC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4zx16C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@zext_extract_le2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_addiwC45stdpp9bitvector;definitions8bv_swrapC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_sltuC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:v_sltu_b2zC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_sltuC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec5v_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateAunsigned_lit_wrapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7alu_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel9shm_rangeC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith6BinInt1Z8max_specC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview;av16_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit?u16arr_store_okC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step>store_bytes_2'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview:av16_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit6u16arrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem=mem_inv_storeC46Stdlib9micromega;ZifyClasses3injC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5dfactK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac4ibnd01C47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac9store_ctxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame6insideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib9StoreFast=munch_write_nC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_writeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface4parrC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init3Nat3subC46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_inbC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;wmono_transK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_monoC56Stdlib6ZArith6BinInt1Z6eqb_eqK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModelDslide_hash_loop_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_evt_memK46Stdlib9micromega7EnvRing5PExpr06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_dkit=bv_swrap32_idC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit:zx16_smallC46Stdlib5Arith6Wf_nat9lt_wf_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P5Z_kit4u16sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz?slide_hash_loopC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses5mkappC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC56Stdlib6ZArith6BinInt1Z3maxI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z8inj_succI4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib7Numbers7BinNums1N01C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zp_fwA_defs7FW_SH1XC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zp_fwA_defs6FW_SH1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8Zp_dimgA3haIC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_fwA_sloop5S_INhK4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K4ELinuxProcessSemantics5Riscv5Instr5aluop07I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K4ELinuxProcessSemantics5Riscv5Instr5msize01I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5msize02K4ELinuxProcessSemantics5Riscv5Instr5aluop05K4ELinuxProcessSemantics5Riscv5Instr5aluop02K4ELinuxProcessSemantics5Riscv5Instr5aluop0:C46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zp_fwA_defs7FW_SH2XC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zp_fwA_defs6FW_SH2c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_fwA_sloop5S_INp".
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
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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

Lemma shm_machA : forall ws v, 0 <= ws <= 32768 -> 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? ws) + -1) mod 18446744073709551616) ((v - ws) mod 18446744073709551616) = shm ws v.
Proof.
ltac2:(KRzUD.kr_run_zd (kr_t_Zp_fwA_sloop ()) [] "p'0h04__x1h14__x2h27__arithh34__ffh48__varmaph55__with64__p1h71Hh84__p2h91zh:1bi001bh;1Ch<2Hah=4__x3h>4__x4h?1mh@1nhA1xhB1yhC2H0hD2H1hE2H2hF2H3hG2HvhH3HwshI6__sat0hJ6__sat1hK2b0hL1qhM1rhN1vhO2wsp&0p;1p;2p;3p;4p;6p;7p;8p-1p10000p4p710p8p1000Gp4p70g001^R0p4p710R1p8p1002<p4p7210P1p8p1002hp4p710P1p8g004Gj11Tg004lj1JTg005Jj25Tg005fR1j24Tg006Aj20Tg006]j2ZTg007:j27Tg007Wj2ATg0084j1?Tg008Qj1aTg008oj23Tg009Lj22Tg009lj29Tg00:Jk206Tg00:lR2k305Tg00;Pk202Tg00<0j1yTg00<Pj1qTg00=0j2NTg00=Nj1nTg00=lj4QTg00>Jj1kTg00>hj1jTg00?Sj2KTg00@6j1fTg00@Xj2eTg00A:j2dTg00ATj2cTg00B@j3bTg00B_j4`Tg00CQj4YTg00Cmj3ETg00DGk10=Tg00Dek20<Tg00EBk30;Tg00Eek20:Tg00FMk307Tg00G1j1DTg00GPj2^Tg00H9j2VTg00Hej3UTg00IEj2BTg00Ihk104Tg00JFk303Tg00Jij3]TP0j6HTg00KLk301Tg00Koj2}Tg00LRj6STg00Lnj2xTg00MOj1pTg00Mhj2WTg00NEj2\Tg00Nbj2oTg00OIj2sTg00P0j2tTg00PVj2uTg00Q<j2vTg00Q]j3wTg00RFj2RTg00S2j2mTg00S[j3lTg00TDj1zTg00Tij6{Tg00UMj3|Tg00V0j3[Tg00VSj2~Tg00W3k100Tg00WUj2iTg00Y2j4hTg00ZUj4TTg00[@j7_Tg00[dj8XTg00\Hj3gTg00]1k608Tg00]Uk709Tg00^9R0f0R3'5p=8%13#1#1#1p=r%13#1#1#1#1#1#1#1p=@g00^WR4f1R5;E3p=6g00_5R6g00_UR77E3p=Pf2R8g00`5R9g00`TR:P:g00a4R;P4P5g00aTP3CTg00b;R<F_p=>f3R=P9P:P:P;P8P5P3GXp==g00b[R>9E63p=LP4P5g00c;P3CTp=OP5P9P:P:P;P3P<F_p=;1^43p=FAg453p=:P5P9P:P:P;P3J08p=GP4P5g00cbP3CTp=CP8P9P:P:P;P5P3K09p=<f6R<P9P:P:P;f5R?f4R@P=P9P:P:P;P8P5P3GXGXp=MAE430p=I%85RAg00dIRB#1RC#1RD#rRE#1#@RF#JRG,55'4%1FRF#JRH,05RI,4ARJP4P6P41Z=8RK178=RLP0n01000000200001A=@#?%aBRM'3%@F#@#@#@#@#@#JRF'217=@RN/2F'9/63X94206=815=8108=RO<05K1Z@=P6P215?@10@?f7R2,A<RK#?/3M/2F17<2RP/2FRQ'9P6P4P5PPP0n0100000020000'6P515<?P4PPf8RR,A2RS#?/3M/2F/93172RRT'6X94P6PKP7P11A53RU#P1558RV[1535RW1A85RX#P[RY1A=8RZ#P\V20253P3n2001000000120000000XB4XA4PY^B4^A4P3P2PRg00dnRY#yR[%qYR\P41N48P5%n4R]CQR^%k4R_%j4R`1K4BRa1K4CRb5>`Rc%f:RdPcC=1e`;RcP3P81d6>1c38#LdAb405C`Reb3b4b5X04X14PV\W^04^14P3PRf9RWP8O3b2O3b7CYAE67KP6P7%?3/3M/2FRK17RWRV'9/6VX:6P4%JERf$0=Rg,9TRh163VX94RiP4%JCRC00<fRj,2TRkPiP4PTPiP[P\P^P_B0;4abRi/Oi,;`PcPeb3b4b5X04X141735Rl/6l^04^14P3PWPRO2b2Pk20:Cf100C%8fRk100j[[%8CRlg00eZRmB07Cf5UW<%8j\m^<lp-0Rlg00f6Rm#DRn#DRo#FRp%FnRn1^4mRm':Rq':g00fURr'V=UY[RsP\P^P_P`A>`baRtPdP`1G`@1B4H,Ca,;`Ru5<`RvPdP`1B40Rw=>`b1G`?5<`RxPdA>`wiRy1B4C&04E6034,Ci,;`5<`C=FMPcPeb3b4b5X04X14X6lW81553RE14=IRI%8=RC/4?Rz%8NR{10Nj'4[[[^04^14^6l^8lP3f;R|/5Gf:R}#8P|P}P@PRPWO7b2bIbJ9]TjEHPhP[P\P]P_1B4f9>`wPcPeb3b4b5PkP3b2:01TfEH19gT1}gTEH%?7/3M/2F/9T/6TePSP3ESb7PQPsP\P^P_P`PtPdP`PvPdP`PxPd1B4FRx,Ci,;`9<`yC=FMPcPeb3b4b5X04X14X6lX8l10NF,4{\z\I\E^04^14^6l^8lP315RG%82PRP2P5P?P<O7b29]PFEHW;P3O110?<1xPF%IFRE#p1WTF,\F12TFRI'3,6T[1oTF100FRz12VFR{#810{F'4[1sVF10F017W}R{/2FRN,0F15N0'4[1t{F17}|RN/WF#I\E1uNFf<RN,7|R|/2F/6|\E1W|FP4f=R|,7N/2FP4%DoRo#DR0#DRy#D#FRv1v4M%F05w4R0%FoRo':':%FyRy/:n1Vqr'R'R1:0m1m4F=l4m1:op,:y,:v':/Vr'R=UY[5UYP\P4P41N4@P8P]CQP51N4=CQP_P`P`1Cwx,;`Pd%zB,K4RB9>`w1CBx,;`5<`C=PdP`P`P`P9P:P:P;1Oxw,;`E{Pd1K4D9|4x=[4B,Oi,;`C=PdP`1Cab,;`RDPdP`A>`waRw1G`<5<`PdP`1G`21B4G9>`b5<`PdA[4ix/OB,;`C=FMFMPcPeb3b4b5X04X14X=4X>4X6lX8l10=F,4C\zg00gA\E1\F?/3@,6L[14C215?G,4W17?</3F/62[[\O[[^04^14^=4^>4^6l^8lP3f?RO#8f>R?/0HP8P5POP?P<P2PRPNP|O;b2bMbLbFbEbDbCb713PF/6QP413TF1ARWRT#?/3M/2F/93#IX94P6PSP>P1%LU1085RU[1053%LX[RX%LZ\U1~53P3n2001000000120000000X?4X@4PX^?4^@4P3PRPWP[P\P^P_P`PDPdPDC=PcPeb3b4b5X04X1410351058[^04^14P3P}PWP=O3b2O3b7CYAE6>SP6P>13{F,9K#IX:613VFRV$00%?>/3M/2F/9V#IePTP3ESb7PIP3ESb7W;P3O1n200210000000021100011000bKb:1i=8P=P8P[P\1N45RIP_P`1G`=9<`wPdPwC=PcPeb3b4b5X04X6l%83RT/45PA[^04^6lP315@GP@P8O3b2P[P\PIP_P`A<`wuRwPdPwC=PcPeb3b4b5X04103H,4TPJ[^04P3P=P5O2b2ChEHWGWHXN4XO4o"). Qed.
Lemma shm_machA' : forall ws v, 0 <= ws <= 32768 -> 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? ws) + -1) mod 18446744073709551616) ((v + Z.opp ws) mod 18446744073709551616) = shm ws v.
Proof.
ltac2:(KRzUD.kr_run_zd (kr_t_Zp_fwA_sloop ()) [] "h02Hvh13Hwsh21vh32wsh41zp;2p;1p;3p;4p;6g005Jj29Tg004Gj10Tg004lj14Tg005fj27Tg006Aj2<Tg007Wj25Tg0084j16Tg008Qj1:Tg008oj23Tg009Lj22Tg007:j2DTg009lj28Tg00g^j1CTg00Cmj3BTg00A:j2ATg00WUj2?Tg00h;j4>Tg00LRj6@Tf0R0#0#0p==%00#0#0#0p=;%00#0#0#0#0#0#0#0p=1g00^WR1g00^9f1R2'9R3g00dIR4#0#=#;#1R5#4,92'7%05R5#4,<2,73P1f2R3f3R6'5#6%:4R4'3%15#1#1#1#1#1#4R5'21D36/25'8R7f4R8,56#6/34/25%C8,36/25'8=B10X411A171?63P6P3P2P0C>E@W0W1X21W3o"). Qed.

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

Lemma S_INp : In (dl_Ap L, 2 * dl_ws L) (rt_live RT Σ).
Proof.
ltac2:(KRzUD.kr_run_zd (kr_t_Zp_fwA_sloop ()) ["SL"] "p;1p;2p;3p;4g00i^j1ETg004Gj10Tg004lj14Tg00k8j1<Tg00NEj27Tg00lRj2?Tg00m2j1>Tg00nLj1=Tg00Cmj36Tg00ofj1;Tg011@j1:Tg012Zj19Tg0144j1DTg00TDj13Tg00<0j1CTg00Hej32Tg015Nj35Tg00A:j2ATg015ej3@Tg016?j38Tg016Yj4BTg00^WR0P0f1f0CBp=1p,2LVp,1LR1#Eg00dI#0R2#4R3%<1'7R4'1R51?00R0%>1%=1%02#4'7'1;65%;1%:1,73'1R3%91/14%D1%32#3#3#0#3#0#0#0#0#0#0#4'1%C0520520R29205R15209505A6035A5051A6055A50521A053@3838O2o"). Qed.
Lemma S_INh : In (dl_Ah L, 2 * dl_hs L) (rt_live RT Σ).
Proof.
ltac2:(KRzUD.kr_run_zd (kr_t_Zp_fwA_sloop ()) ["SL"] "p;1p;2p;3p;4g00ofj1ETg004Gj10Tg004lj14Tg011@j1;Tg00NEj25Tg00lRj2>Tg00m2j1=Tg00nLj1<Tg00Cmj36Tg00i^j1:Tg00k8j18Tg012Zj19Tg0144j1DTg00TDj13Tg00<0j1CTg00Hej32Tg015Nj37Tg00A:j2?Tg015ej3@Tg016?j3ATg016Yj4BTg00^WR0P0f1f0CBp=1p,2LVp,1LR1#Eg00dI#0R2#4R3%;1'5'1R41>00R0%=1%<1%02#4'5'1;64%:1%81,53R3'1%91/13%D1%32#3#3#0#3#0#0#0#0#0#0#4'1%C0520520520R292049704A6044A70421?043@3AO2o"). Qed.

Lemma fwA_shloop1 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m : mem),
  k = Z.of_nat (S n) -> k <= (dl_hs L) -> munch (fw_W L lo sp) me m -> wmono bsegs me m ->
  u8arr bsegs m (dl_Ah L) (u16s (av16 a (dl_hs L))) -> arr_len a = (dl_hs L) -> (forall i, 0 <= i < (dl_hs L) -> 0 <= arr_get a i < 65536) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x14' x15' m',
      ms' = MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ah L - 2)) (wz (dl_ws L)) (wz 0) (wz (dl_Ah L)) x14' x15' x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
               F (wz FW_SH1X) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ah L, dl_Ah L + 2 * dl_hs L)] m m' /\ wmono bsegs m m'
      /\ munch (fw_W L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ u8arr bsegs m' (dl_Ah L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k (dl_ws L)) (dl_hs L))))
    (MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ah L + 2 * (k - 1))) (wz (dl_ws L)) (wz k) (wz (dl_Ah L + 2 * k)) x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_SH1) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO SPH AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold fwR, FW_SH1. unfold fw_W in MU, AM |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0). pose proof S_INh as INh.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a (dl_hs L) ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ah L, dl_Ah L + 2 * (dl_hs L))] m) as MU0. pose proof (wmono_refl bsegs m) as WM0.
  gF. zstep. zstep. zstep. zstep. if_false.
  zstep. replace (wz (dl_Ah L + 2 * k + -2)) with (wz (dl_Ah L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a (dl_hs L) (dl_Ah L) (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machA (dl_ws L) (arr_get a (k - 1)) ltac:(lia)) by exact Rv.
  pose proof (shm_range (dl_ws L) (arr_get a (k - 1))) as Rsh.
  st16 ARR a (dl_hs L) (dl_Ah L) (k - 1) (shm (dl_ws L) (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a (dl_ws L)) by exact K1. cbv zeta.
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
  k = Z.of_nat (S n) -> k <= (dl_ws L) -> munch (fw_W L lo sp) me m -> wmono bsegs me m ->
  u8arr bsegs m (dl_Ap L) (u16s (av16 a (dl_ws L))) -> arr_len a = (dl_ws L) -> (forall i, 0 <= i < (dl_ws L) -> 0 <= arr_get a i < 65536) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x14' x15' m',
      ms' = MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ap L - 2)) (wz (dl_ws L)) (wz (dl_Ap L)) (wz 0) x14' x15' x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
               F (wz FW_SH2X) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ap L, dl_Ap L + 2 * dl_ws L)] m m' /\ wmono bsegs m m'
      /\ munch (fw_W L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ u8arr bsegs m' (dl_Ap L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k (dl_ws L)) (dl_ws L))))
    (MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ap L + 2 * (k - 1))) (wz (dl_ws L)) (wz (dl_Ap L + 2 * k)) (wz k) x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_SH2) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO SPH AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold fwR, FW_SH2. unfold fw_W in MU, AM |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0). pose proof S_INp as INp.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a (dl_ws L) ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 2 * (dl_ws L))] m) as MU0. pose proof (wmono_refl bsegs m) as WM0.
  gF. zstep. zstep. zstep. zstep. if_false.
  zstep. replace (wz (dl_Ap L + 2 * k + -2)) with (wz (dl_Ap L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a (dl_ws L) (dl_Ap L) (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machA (dl_ws L) (arr_get a (k - 1)) ltac:(lia)) by exact Rv.
  pose proof (shm_range (dl_ws L) (arr_get a (k - 1))) as Rsh.
  st16 ARR a (dl_ws L) (dl_Ap L) (k - 1) (shm (dl_ws L) (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a (dl_ws L)) by exact K1. cbv zeta.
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
