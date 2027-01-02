(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 180 of its 216 lines of code are new or changed and 411 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_slow_kit Z_dkit Zl_defl_iface Zl_dparams_kit Zl_dparams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe DeflateParams FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Zg_defl_ifaceA Z_slowA_defs Zl_defl_ifaceA Zl_dparamsA_kit Zl_dparamsA_kit2 Zl_dparamsA_epi Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zl_dparamsA_tbl () := "C46Stdlib5Lists4List2InC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02I47Corelib4Init9Datatypes4prod00C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AbI47Corelib4Init5Logic2eq00C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AhC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_ApC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AwK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K47Corelib4Init9Datatypes4prod01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addC5ARocqVerifyHarness?AgentSubmission1P6Z_drep4dl_SK47Corelib4Init9Datatypes3nat02C5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit4FRMPC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7ds_strmC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep=zs_call_cellsC5ARocqVerifyHarness?AgentSubmission1B6L_libA5LIB_AC5ARocqVerifyHarness?AgentSubmission1B<Z_defl_iface6slow_WC5ARocqVerifyHarness?AgentSubmission3Lib5Frame5munchC5ARocqVerifyHarness?AgentSubmission1B8RT_iface3ARTC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep<dlayA_rangesC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C5ARocqVerifyHarness?AgentSubmission1A7ZG_drep6di_topC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3subC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C5ARocqVerifyHarness?AgentSubmission6Common8PropExec7seg_romC5ARocqVerifyHarness?AgentSubmission3Lib6MState2MSI47Corelib4Init5Logic2ex00C5ARocqVerifyHarness?AgentSubmission1A7ZG_drep:dlay_belowC56Stdlib6ZArith6BinInt1Z3mulC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4la_sC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_SsC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5apartC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_zsC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep8sh_apartC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit:shad_rangeC5ARocqVerifyHarness?AgentSubmission1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z2ltC5ARocqVerifyHarness?AgentSubmission1B8RT_iface7rt_liveK46Stdlib9micromega=RingMicromega5Psatz02C5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litC45stdpp9bitvector;definitions;bv_unsignedC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_NOC5ARocqVerifyHarness?AgentSubmission3Lib5Frame:munch_reflC5ARocqVerifyHarness?AgentSubmission3Lib5Frame:wmono_reflC5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit29cfgLA_rowC5ARocqVerifyHarness?AgentSubmission1P>Zl_dparams_kit=cfg_row_cellsC5ARocqVerifyHarness?AgentSubmission1Z9DeflateLzCconfiguration_tableK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell03C5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit2=cfg_row_rangeC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dsAC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dsBC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dsCC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dsDC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dltC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3ddtC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dbtC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4dblcC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5dheapC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4ddepC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4dwinC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5dprevC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5dheadC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5dpendI5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dlens00I5ARocqVerifyHarness?AgentSubmission1A7ZG_drep8dlay_okA00C5ARocqVerifyHarness?AgentSubmission1P6Z_drep9dsA_cellsC47Corelib4Init5Logic5proj2C47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z7compareC5ARocqVerifyHarness?AgentSubmission1P:Zl_dparams9dp_tbl_stK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC5ARocqVerifyHarness?AgentSubmission3Lib6MState:interp_effC5ARocqVerifyHarness?AgentSubmission3Lib6MState;lift_resultC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC4ELinuxProcessSemantics5Riscv7Prelude4sextK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C5ARocqVerifyHarness?AgentSubmission3Lib2FP9bv_lit_eqC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC5ARocqVerifyHarness?AgentSubmission3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05C5ARocqVerifyHarness?AgentSubmission1B6ZA_kit6shz_rdC5ARocqVerifyHarness?AgentSubmission3Lib4StepDunsigned_Z_to_bv_addC45stdpp9bitvector;definitions6bv_addC5ARocqVerifyHarness?AgentSubmission6Common8PropExec9b_addsextC5ARocqVerifyHarness?AgentSubmission3Lib6MState8step_genC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC47Corelib4Init9Datatypes4negbC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast<sf_branch_pcC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic6eq_symC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_slliC56Stdlib6ZArith6BinInt1Z6shiftlC4ELinuxProcessSemantics5Riscv7Prelude4zextC4ELinuxProcessSemantics5Riscv3Sem5alu64C5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast8sf_congTC56Stdlib6ZArith6BinInt1Z6of_natC5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waC5ARocqVerifyHarness?AgentSubmission3Lib3Mem3le4C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell01C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_statusC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateCds_pending_buf_sizeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_pending_outK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell05C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_window_sizeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateCds_max_chain_lengthC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateAds_max_lazy_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8ds_levelC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;ds_strategyC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_good_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_nice_matchC5ARocqVerifyHarness?AgentSubmission3Lib4Step>store_bytes_4'C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast7sf_reflC5ARocqVerifyHarness?AgentSubmission3Lib4Step7zhandleC5ARocqVerifyHarness?AgentSubmission3Lib5Cells:cells_sizeC5ARocqVerifyHarness?AgentSubmission3Lib4Step5zsizeC5ARocqVerifyHarness?AgentSubmission3Lib4Step>rw_cells_boundC5ARocqVerifyHarness?AgentSubmission3Lib3Tac5dfactK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell02C5ARocqVerifyHarness?AgentSubmission3Lib5Cells5csizeC5ARocqVerifyHarness?AgentSubmission3Lib5Cells6cbytesC5ARocqVerifyHarness?AgentSubmission3Lib5Cells8cell_updC5ARocqVerifyHarness?AgentSubmission3Lib4Step4ztgtC5ARocqVerifyHarness?AgentSubmission3Lib3TacAstore_lb_of_boundC5ARocqVerifyHarness?AgentSubmission3Lib3TacAstore_ub_of_boundC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_NIC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:cs_next_inC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;cs_avail_inC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;cs_total_inC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:cs_out_revC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<cs_avail_outC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<cs_total_outC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState6cs_msgC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep7msg_ptrC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<cs_data_typeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8cs_adlerC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC5ARocqVerifyHarness?AgentSubmission3Lib3Tac4zsepC5ARocqVerifyHarness?AgentSubmission3Lib3Tac:zsep_storeC47Corelib4Init9Datatypes6lengthK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05I47Corelib4Init5Logic2or00C46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses;rew_iff_revC5ARocqVerifyHarness?AgentSubmission3Lib5Frame6insideC5ARocqVerifyHarness?AgentSubmission3Lib9StoreFast=munch_write_nK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_geC5ARocqVerifyHarness?AgentSubmission3Lib4StepFunsigned_Z_to_bv_add_rK4ELinuxProcessSemantics5Riscv5Instr5instr0:C5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_addiC5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit29cfgLA_zshC56Stdlib6ZArith6BinInt1Z6shiftrC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit7shz_rdSC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_addiC5ARocqVerifyHarness?AgentSubmission1B6Zh_kit3zalC5ARocqVerifyHarness?AgentSubmission3Lib3Mem4zx16C5ARocqVerifyHarness?AgentSubmission3Lib3Mem3le2C5ARocqVerifyHarness?AgentSubmission3Lib3Mem@zext_extract_le2C5ARocqVerifyHarness?AgentSubmission3Lib4Step@ro_cells_read_atC5ARocqVerifyHarness?AgentSubmission3Lib5Cells7cell_atC46Stdlib9micromega;ZifyClasses5mkrelC35stdpp7tactics<f_equal_helpC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:ds_pendingC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7ds_wrapC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_gzheadC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:ds_gzindexC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_last_flushC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_w_sizeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_w_bitsC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_w_maskC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8ds_ins_hC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<ds_hash_sizeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<ds_hash_bitsC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<ds_hash_maskC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_hash_shiftC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_block_startC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState?ds_match_lengthC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_prev_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateBds_match_availableC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;ds_strstartC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_match_startC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<ds_lookaheadC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_prev_lengthC5ARocqVerifyHarness?AgentSubmission1P5Z_kit:zx16_smallK4ELinuxProcessSemantics5Riscv5Instr5instr03C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast7sf_btgtC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_swC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_spC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_shC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_sbK46Stdlib9micromega5Tauto8GFormula01C5ARocqVerifyHarness?AgentSubmission1A7ZG_drep9dsB_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep9dsC_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep9dsD_munchC5ARocqVerifyHarness?AgentSubmission3Lib5Frame=disjoint_fromC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep9dlt_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep9ddt_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep9dbt_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep:dblc_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep;dheap_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep:ddep_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep:dwin_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep;dprev_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep;dhead_munchC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep;dpend_munchK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell04K47Corelib4Init5Logic3and01C5ARocqVerifyHarness?AgentSubmission1P6Z_drep9cells_simC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep<rw_cells_simK47Corelib4Init5Logic2ex01C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState?ds_dyn_ltree_fcC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState?ds_dyn_ltree_dlC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState?ds_dyn_dtree_fcC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState?ds_dyn_dtree_dlC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_bl_tree_fcC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_bl_tree_dlC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;ds_bl_countC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7ds_heapC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8ds_depthC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_windowC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7ds_prevC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7ds_headC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_pending_bufK5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dlens01K5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4DSTx01C5ARocqVerifyHarness?AgentSubmission3Lib4Exec8evt_doneC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C5ARocqVerifyHarness?AgentSubmission3Lib4Exec8evt_stepC5ARocqVerifyHarness?AgentSubmission3Lib3Mem7mem_invC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3stkC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit3zshC5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3DSTC5ARocqVerifyHarness?AgentSubmission3Lib5Frame5wmonoC5ARocqVerifyHarness?AgentSubmission3Lib4Exec3evtK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t03C5ARocqVerifyHarness?AgentSubmission3Lib4Step8ro_cellsC5ARocqVerifyHarness?AgentSubmission1B6Zh_kit6zal_exK45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC56Stdlib6ZArith6BinInt1Z7add_0_rC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC5ARocqVerifyHarness?AgentSubmission3Lib7ZBridge6zr_litC5ARocqVerifyHarness?AgentSubmission3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC56Stdlib6ZArith6BinInt1Z9add_assocC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_methodC5ARocqVerifyHarness?AgentSubmission3Lib4StepDrw_cells_store_ok_atC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast@sf_install_storeC5ARocqVerifyHarness?AgentSubmission3Lib4StepArw_cells_store_okC5ARocqVerifyHarness?AgentSubmission3Lib4StepDmem_inv_store_cbytesC5ARocqVerifyHarness?AgentSubmission3Lib4Step>rw_cells_writeC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula06C5ARocqVerifyHarness?AgentSubmission3Lib3Tac@rw_cells_frame_sC5ARocqVerifyHarness?AgentSubmission3Lib3Tac@ro_cells_frame_sC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit;zsh_frame_nC5ARocqVerifyHarness?AgentSubmission3Lib5Frame;wmono_writeC5ARocqVerifyHarness?AgentSubmission3Lib9StoreFast;stk_write_nC5ARocqVerifyHarness?AgentSubmission6Common8PropExec5v_addC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr08C5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_srliC5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_srliC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast<sf_load_goalC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast?sf_install_loadC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9set_levelC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateBset_max_lazy_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>set_good_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>set_nice_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateDset_max_chain_lengthC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<set_strategyC5ARocqVerifyHarness?AgentSubmission1Z6ZIface7arr_lenC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast;sf_evt_stepC5ARocqVerifyHarness?AgentSubmission3Lib6ImageA5bsegsC5ARocqVerifyHarness?AgentSubmission1B7Z_dimgA3haIK47Corelib7Numbers7BinNums1Z01C5ARocqVerifyHarness?AgentSubmission1A6Shadow3SHBI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega:ZMicromega;ZArithProof01I46Stdlib9micromega:ZMicromega;ZArithProof00I5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00K4ELinuxProcessSemantics5Riscv5Instr5msize01K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1N01I4ELinuxProcessSemantics5Riscv3Sem4core00K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02I47Corelib4Init9Datatypes3nat00K4ELinuxProcessSemantics5Riscv5Instr5msize03K47Corelib4Init5Logic4True01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic5False00K4ELinuxProcessSemantics5Riscv5Instr5aluop01C5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit=ZLA_CFG_TABLEK4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr5msize02K47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic4True00I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=deflate_state00C5ARocqVerifyHarness?AgentSubmission1B6Layout@K_HIGH_SHADOW_hic5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_tbl5T_INsI5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4DSTx00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5aluop03C5ARocqVerifyHarness?AgentSubmission1B7Z_dimgA:ZA_ZCALLOCC5ARocqVerifyHarness?AgentSubmission1B7Z_dimgA9ZA_ZCFREEK4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit:ZLA_DP_EPIC5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit:ZLA_DP_TBLC5ARocqVerifyHarness?AgentSubmission1B8RT_iface3rtsC5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit6SKPretC5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit5SINVPC5ARocqVerifyHarness?AgentSubmission1B:Zlib_iface7za_sameI5ARocqVerifyHarness?AgentSubmission1B6ZA_env5denvA00C5ARocqVerifyHarness?AgentSubmission1B8RT_iface9rt_framesC5ARocqVerifyHarness?AgentSubmission1B8RT_iface:rt_pres_fpC5ARocqVerifyHarness?AgentSubmission1B8RT_iface6rt_sp0C5ARocqVerifyHarness?AgentSubmission1A7ZG_drep7dchunksC5ARocqVerifyHarness?AgentSubmission1B8RT_iface7fs_sizeC47Corelib4Init3Nat3addI47Corelib4Init5Peano2le00C5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit8SINVP_AMc5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_tbl8dpA_tblwC5ARocqVerifyHarness?AgentSubmission1B8RT_iface4ASTAC5ARocqVerifyHarness?AgentSubmission1B6I_lift9asta_evt'C5ARocqVerifyHarness?AgentSubmission1B6D_defs;ASTA_unpackC5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit=SINVP_stchunkC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS<cps_realizesC5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit6SKPtblI5ARocqVerifyHarness?AgentSubmission1P:Z_slow_kit3Box00C5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dinC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4doutI5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes00C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC5ARocqVerifyHarness?AgentSubmission1B:Zlib_iface9ZA_FRAMESC56Stdlib6ZArith4Znat5Nat2Z6inj_leC5ARocqVerifyHarness?AgentSubmission1B8RT_iface:FRAMES_MAXC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C5ARocqVerifyHarness?AgentSubmission1B6D_defs4TP_AC5ARocqVerifyHarness?AgentSubmission1B8RT_iface9STACK_WINC5ARocqVerifyHarness?AgentSubmission1B8RT_iface:USTACK_TOPC5ARocqVerifyHarness?AgentSubmission1B>Zl_defl_ifaceA@ZA_DPARAMS_STACKI5ARocqVerifyHarness?AgentSubmission1Z<DeflateState5cstrm00".
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation dp_tbl_st := P.Zl_dparams.dp_tbl_st.
Notation dp_pre := P.Zl_dparams.dp_pre.
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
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

Section TW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Lemma T_INs : In (dl_As L, 5968) (rt_live RT Σ).
Proof.
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs ["TW"]) "p% p-1p/C46Stdlib5Lists4List2InS  p4p710p8p0C4ELinuxProcessSemantics5Riscv7Prelude5bvmapp4p7210S !p0C47Corelib4Init5Logic6eq_indp4p710p8Q !p0C47Corelib4Init5Logic8eq_ind_rp4p710p8p,2LVp/K47Corelib4Init9Datatypes4prod01S !p/I47Corelib7Numbers7BinNums1Z00S #Q #p/C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_Asp,1LS $O1p/K47Corelib7Numbers7BinNums1Z02S %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O4S &p/K47Corelib4Init5Logic2or02S 'p/I47Corelib4Init5Logic2eq00S (p/I47Corelib4Init9Datatypes4prod00Q #Q #O2S )Q !Q #Q #p/C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AbQ $O1Q %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S %O4Q &O3Q  Q )Q &p/K47Corelib4Init9Datatypes4list02S *Q )Q !Q #Q #p/C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AhQ $O1Q %O4S +Q *Q )Q !Q #Q #p/C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_ApQ $O1Q %O4S ,Q *Q )Q !Q #Q #p/C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AwQ $O1Q %O4S %Q *Q )Q &p/K47Corelib4Init9Datatypes4list01Q )O1S *O3S $O3S #O3S !O3O3Q 'Q (Q )Q +Q &O3Q  Q )Q &Q !O3Q 'Q (Q )Q ,Q &O3Q  Q )Q &Q #O3Q 'Q (Q )Q %Q &O3Q  Q )Q &Q $O3p/K47Corelib4Init5Logic2or01Q (Q )Q &Q &O3Q  Q )Q &Q *O3p/K47Corelib4Init5Logic2eq01Q )Q &O2O3O3O3O3O3O2o")).
 Qed.


Local Ltac dbg_goal := lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => idtac "DBG pc:" pc; idtac "DBG regs:" R | |- ?G => idtac "DBG goal:" G end.

(* the configuration table's shadow at the CURRENT memory (a store into s drops the old fact: no shadow-apart fact
   for the table is in context) *)
Local Ltac zc_now ZC AM MUs WM :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    try clear ZC; pose proof (cfgLA_zsh RT AF Σ mm (AM mm MUs WM)) as ZC; unfold ZLA_CFG_TABLE in ZC end.

(* dpA_tblw at 1.4 on the asanubsan image, walked by hand (A's twin,
   A/Zl_dparamsA_tbl h2): the 1.3.1 replay opened the D group with 1.3.1's four junk words; the 1.4 D group has five.
   0x87e80..0x87f64: s->level (and UBSan's pointer-overflow guard on level * 16 against ~table, trap 0x87f68), then
   the four configuration_table fields (each a shadow check of the table half-word and of the state word), then
   s->strategy and j EPI. *)
Lemma dpA_tblw : forall (X : deflate_state) (level strategy : Z)
    (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (j0 : list byte) (zp1 zp2 zp3 : list byte) (zresv : word),
  mem_inv bsegs m -> stk bsegs m lo (sp + -112) -> zsh bsegs m (dl_S L) 14 ->
  rw_cells bsegs m (sp + -112) (FRMP ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0) -> DST haI bsegs m L X ->
  rw_cells bsegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> LIB_A m ->
  (forall m', munch (slow_W L rest0 lo sp) m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  0 <= level <= 9 -> 0 <= strategy <= 4 ->
  evt bsegs (fun ms => exists (m' : mem) (y10 y11 y14 : word),
      ms = MS (mkR x1 (wz (sp + -112)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 200)) y10 y11 (wz strategy) (wz 0) y14 x15 x16 x17
                   (wz (dl_As L + 196)) x19 (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3 + SHB))
                   (wz ZLA_CFG_TABLE) (wz (18446744073709551615 - ZLA_CFG_TABLE)) x25 x26 x27 x28 x29 x30 x31)
              F (wz ZLA_DP_EPI) fc None m' (seg_rom bsegs)
      /\ munch [(dl_As L + 188, dl_As L + 212)] m m' /\ munch (slow_W L rest0 lo sp) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ DST haI bsegs m' L (dp_tbl_st X level strategy))
    (MS (mkR x1 (wz (sp + -112)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 200)) x10 (wz level) (wz strategy) x13 x14 x15 x16 x17
             (wz (dl_As L + 196)) x19 (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3 + SHB))
             (wz ZLA_CFG_TABLE) (wz (18446744073709551615 - ZLA_CFG_TABLE)) x25 x26 x27 x28 x29 x30 x31)
        F (wz ZLA_DP_TBL) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until zresv. intros MI STK ZSH FR ST ZS LIB AM RL9 RS1. unfold ZLA_DP_TBL, ZLA_DP_EPI.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof T_INs as INs.
  (* the configuration table (rodata, 160 bytes at ZLA_CFG_TABLE) is apart from s, so the s stores keep ROW *)
  assert (TSEP : dl_As L + 5968 <= ZLA_CFG_TABLE \/ ZLA_CFG_TABLE + 160 <= dl_As L).
  { unfold ZLA_CFG_TABLE. destruct (la_s _ _ LAY) as (_ & _ & _ & [H|H]);
      [left; lia| right; unfold haI, ZA_SEGTOP in H; cbn [di_top] in H; lia]. }
  pose proof (cfgLA_row m level LIB RL9) as ROW. unfold cfg_row_cells in ROW.
  destruct (configuration_table level) as [[[good lazy] nice] chain] eqn:ECT.
  pose proof (cfg_row_range level good lazy nice chain RL9 ECT) as RT0.
  pose proof (munch_refl [(dl_As L + 188, dl_As L + 212)] m) as MU0.
  pose proof (munch_refl (slow_W L rest0 lo sp) m) as MUs. pose proof (wmono_refl bsegs m) as WM.
  pose proof (cfgLA_zsh RT AF Σ m (AM m MUs WM)) as ZC.
  unfold ZLA_CFG_TABLE in ZC, ROW, TSEP |- *.
  unfold slow_W in AM, MUs |- *.
  assert (EL : bv_unsigned (wz level) = level) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA. dsred_in GA.

  (* lb a0,0(s6); bnez; sll a0,a1,4; sw a1,0(s2) (s->level = level) *)
  zstep. sl. zstep.
  rewrite ?EL. rewrite ?(Z.shiftl_mul_pow2 level 4) by lia. try change (2^4) with 16 in *.
  zstep.
  (* UBSan: bltu s8,a0 (~table < level * 16: false); add a0,s7,a0 = &configuration_table[level] *)
  zstep. first [gdecide_false | dbg_goal; fail].
  zstep.
  (* max_lazy: a1 = row + 2, its shadow; a3 = s + 192, its shadow; lhu a1; sw a1,192(s0) *)
  zc_now ZC AM MUs WM. zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zstep. sl.
  rewrite ?zx16_small by lia.
  zstep.
  (* good: shadow of the row; a1 = s + 204, its shadow; lhu a3,0(a0); sw a3,204(s0) *)
  zc_now ZC AM MUs WM.
  (* the read at offset 0 of the row is not found by the load solver (P's dp_tbl reads it the same way) *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with R : ro_cells bsegs mm (821088 + level * 16) ?cs |- _ =>
      pose proof (ro_cells_read_at bsegs mm (821088 + level * 16) cs 0%nat (C2 (wz good)) 2 (wz (821088 + level * 16))
                    R eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR0
    end end.
  zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zstep. sl. clear HR0.
  rewrite ?zx16_small by lia.
  zstep.
  (* nice: a1 = row + 4 *)
  zc_now ZC AM MUs WM. zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zstep. sl.
  rewrite ?zx16_small by lia.
  zstep.
  (* chain: a0 = row + 6; a1 = s + 188 *)
  zc_now ZC AM MUs WM. zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zstep. sl.
  rewrite ?zx16_small by lia.
  zstep.
  (* strategy: lb a0,0(s5); bnez; li a3,0; sw a2,0(s1); j EPI *)
  zstep. sl. zstep. zstep. zstep.

  apply evt_done. do 4 eexists. split; [first [reflexivity | dbg_goal; fail]|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  tr_groupsA MU0.
  unfold dp_tbl_st. rewrite ECT.
  constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
Qed.
End TW.

Section TG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_DPARAMS_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Local Notation SKPret' := (SKPret RT Σ0 PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKPtbl' := (SKPtbl RT Σ0 PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Lemma glue_tbl : forall (T : TSet) (Σc : rts RT) (k level strategy : Z) (X : deflate_state),
  0 <= level <= 9 -> 0 <= strategy <= 4 ->
  SKPret' T Σc k 0 (dp_tbl_st X level strategy) -> SKPtbl' T Σc k level strategy X.
Proof.
  (* by tactics (the replayed term applied the bv 32 cuts); after G's
     B/Z_slowA_stages pattern: walk dpA_tblw to the epilogue, keep SINVP by SINVP_stchunk, close at SKPret *)
  intros T Σc k level strategy X RL RS KR.
  unfold SKPtbl. intros until c. intros SINV Hc.
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof LO as G_LO'. unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in G_LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS0).
  assert (AM : forall m', munch (slow_W L rest0 lo sp_) m m' -> wmono bsegs m m' -> ART RT Σc m')
    by (intros m' MU WM; eapply SINVP_AM; eauto).
  pose proof (dpA_tblw RT AF Σc L rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL (de_live _ _ _ _ _ _ ENV)
                X level strategy x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 F fc m j0 zp1 zp2 zp3 zresv
                (de_mi _ _ _ _ _ _ ENV) (de_stk _ _ _ _ _ _ ENV) (de_zsh _ _ _ _ _ _ ENV) FR ST ZS (de_lib _ _ _ _ _ _ ENV) AM RL RS) as W.
  to_cps RT AF W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & y10 & y11 & y14 & -> & MU1 & MUs1 & WM1 & MI1 & DST1) & Hc1'). clear Hc1.
  assert (ES : ds_strm (dp_tbl_st X level strategy) = ds_strm X).
  { unfold dp_tbl_st. destruct (configuration_table level) as [[[g1 g2] g3] g4]. reflexivity. }
  eapply KR; [| exact Hc1'].
  eapply SINVP_stchunk; [eauto ..| exact SINV| exact MU1| lia| lia| exact MUs1| exact WM1| exact MI1| exact DST1| exact ES].
Qed.
End TG.
