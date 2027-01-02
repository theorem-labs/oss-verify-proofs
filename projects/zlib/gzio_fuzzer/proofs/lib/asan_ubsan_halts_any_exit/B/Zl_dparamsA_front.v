(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 385 of its 421 lines of code are new or changed and 411 lines of the source are left out. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_rlkit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Zg_defl_ifaceA Z_slowA_defs Zl_defl_ifaceA Zl_slidehashA Zl_dparamsA_kit Zl_dparamsA_kit2 Zl_dparamsA_epi Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zl_dparamsA_front () := "C46Stdlib5Lists4List2InC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02I47Corelib4Init9Datatypes4prod00C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AbI47Corelib4Init5Logic2eq00C5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AhC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_ApC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_AwK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K47Corelib4Init9Datatypes4prod01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C5ARocqVerifyHarness?AgentSubmission1B8RT_iface3ARTC5ARocqVerifyHarness?AgentSubmission1B6L_libA5LIB_AC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3DSTC5ARocqVerifyHarness?AgentSubmission1P6Z_drep4dl_SC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7ds_strmC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep=zs_call_cellsK47Corelib4Init9Datatypes3nat02C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_statusC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8ds_levelC56Stdlib6ZArith6BinInt1Z2leC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;ds_strategyC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z03C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_last_flushC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep<dlayA_rangesC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addI47Corelib4Init5Logic3and00C5ARocqVerifyHarness?AgentSubmission1A7ZG_drep6di_topC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3subC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3mkRC5ARocqVerifyHarness?AgentSubmission1Z=DeflateParams?dparams_flushesK47Corelib4Init9Datatypes6option02C5ARocqVerifyHarness?AgentSubmission6Common8PropExec7seg_romK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell05K5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell01I47Corelib4Init5Logic2ex00C5ARocqVerifyHarness?AgentSubmission1A7ZG_drep:dlay_belowC56Stdlib6ZArith6BinInt1Z3mulC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4la_sC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_SsC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5apartC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_zsC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep8sh_apartC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5la_zSC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit:shad_rangeC5ARocqVerifyHarness?AgentSubmission1A6Shadow4shadC5ARocqVerifyHarness?AgentSubmission1B8RT_iface7rt_liveK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega6VarMap1t01C5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litC45stdpp9bitvector;definitions;bv_unsignedC5ARocqVerifyHarness?AgentSubmission3Lib5Frame5munchC5ARocqVerifyHarness?AgentSubmission1B8RT_iface9rt_framesC5ARocqVerifyHarness?AgentSubmission1B8RT_iface=client_staticC5ARocqVerifyHarness?AgentSubmission1B8RT_iface7in_liveC5ARocqVerifyHarness?AgentSubmission1B8RT_iface9in_fframeC5ARocqVerifyHarness?AgentSubmission1B8RT_iface@in_fframe_shadowI47Corelib4Init5Logic2or00C5ARocqVerifyHarness?AgentSubmission1B6ZA_kit;wclient_nilC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit<wclient_consC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit<ART_of_munchC5ARocqVerifyHarness?AgentSubmission3Lib5Frame:munch_reflC5ARocqVerifyHarness?AgentSubmission3Lib5Frame:wmono_reflC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC5ARocqVerifyHarness?AgentSubmission3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dsAC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dsBC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dsCC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dsDC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dltC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3ddtC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep3dbtC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4dblcC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5dheapC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4ddepC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4dwinC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5dprevC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5dheadC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep5dpendI5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dlens00I5ARocqVerifyHarness?AgentSubmission1A7ZG_drep8dlay_okA00C5ARocqVerifyHarness?AgentSubmission1P6Z_drep9dsA_cellsC5ARocqVerifyHarness?AgentSubmission1B8RT_iface@af_client_constsC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflK46Stdlib9micromega7EnvRing5PExpr04C5ARocqVerifyHarness?AgentSubmission3Lib5Frame9stk_carveC5ARocqVerifyHarness?AgentSubmission3Lib3TacArw_cells_split_CBC5ARocqVerifyHarness?AgentSubmission3Lib3Tac;mk_CB_cellsC47Corelib4Init9Datatypes3appC47Corelib4Init5Logic5proj2C47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z7compareC5ARocqVerifyHarness?AgentSubmission3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv3Sem4execC5ARocqVerifyHarness?AgentSubmission3Lib6MState:interp_effC5ARocqVerifyHarness?AgentSubmission3Lib6MState;lift_resultC45stdpp9bitvector;definitions9bv_signedC45stdpp9bitvector;definitions6bv_addC5ARocqVerifyHarness?AgentSubmission3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_addiC5ARocqVerifyHarness?AgentSubmission3Lib6MState8step_genK47Corelib4Init5Logic3and01C5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waC47Corelib5Lists7ListDef5skipnC5ARocqVerifyHarness?AgentSubmission6Common8PropExec9b_addsextC56Stdlib6ZArith6BinInt1Z9add_assocC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast=sf_addr_ztobvC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast7sf_reflC5ARocqVerifyHarness?AgentSubmission3Lib4Step7zhandleC5ARocqVerifyHarness?AgentSubmission3Lib5Cells:cells_sizeC5ARocqVerifyHarness?AgentSubmission3Lib4Step5zsizeC5ARocqVerifyHarness?AgentSubmission3Lib4Step>rw_cells_boundC5ARocqVerifyHarness?AgentSubmission3Lib3Tac5dfactC5ARocqVerifyHarness?AgentSubmission3Lib5Cells5csizeC5ARocqVerifyHarness?AgentSubmission3Lib4Step4ztgtC5ARocqVerifyHarness?AgentSubmission3Lib3TacAstore_lb_of_boundC5ARocqVerifyHarness?AgentSubmission3Lib3TacAstore_ub_of_boundC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_NIC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:cs_next_inC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;cs_avail_inC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;cs_total_inC5ARocqVerifyHarness?AgentSubmission1P6Z_drep5dl_NOC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:cs_out_revC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<cs_avail_outC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<cs_total_outC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState6cs_msgC5ARocqVerifyHarness?AgentSubmission1A7ZG_drep7msg_ptrC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<cs_data_typeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8cs_adlerC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC5ARocqVerifyHarness?AgentSubmission3Lib3Tac4zsepC5ARocqVerifyHarness?AgentSubmission3Lib3Tac:zsep_storeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateCds_pending_buf_sizeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_pending_outC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:ds_pendingC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState7ds_wrapC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_gzheadC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState:ds_gzindexC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_methodK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell04C5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_w_sizeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_w_bitsC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState9ds_w_maskC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_window_sizeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState8ds_ins_hC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<ds_hash_sizeC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<ds_hash_bitsC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<ds_hash_maskC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_hash_shiftC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_block_startC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState?ds_match_lengthC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_prev_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateBds_match_availableC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState;ds_strstartC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_match_startC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState<ds_lookaheadC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_prev_lengthC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateCds_max_chain_lengthC5ARocqVerifyHarness?AgentSubmission1Z<DeflateStateAds_max_lazy_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_good_matchC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=ds_nice_matchC5ARocqVerifyHarness?AgentSubmission3Lib5Cells6cbytesC47Corelib4Init9Datatypes6lengthC46Stdlib9micromega;ZifyClasses8or_morphC5ARocqVerifyHarness?AgentSubmission3Lib5Frame6insideC5ARocqVerifyHarness?AgentSubmission3Lib9StoreFast=munch_write_nC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast8sf_congTC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast<sf_branch_pcC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast8sf_cong1C56Stdlib6ZArith6BinInt1Z3eqbK46Stdlib9micromega5Tauto8GFormula01C56Stdlib6ZArith6BinInt1Z6eqb_eqC5ARocqVerifyHarness?AgentSubmission1B6Zh_kit3zalC56Stdlib6ZArith6BinInt1Z7eqb_neqC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_andiC56Stdlib6ZArith6BinInt1Z4landC4ELinuxProcessSemantics5Riscv3Sem5alu64C5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_andiK4ELinuxProcessSemantics5Riscv5Instr5instr08C47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z6shiftlC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7v_auipcC5ARocqVerifyHarness?AgentSubmission3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions9bv_concatC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC5ARocqVerifyHarness?AgentSubmission3Lib3Mem3le8C5ARocqVerifyHarness?AgentSubmission3Lib3Mem8load_u64C4ELinuxProcessSemantics5Riscv7Prelude4zextC5ARocqVerifyHarness?AgentSubmission3Lib2FP9bv_lit_eqK46Stdlib9micromega:ZMicromega;ZArithProof03C56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses;rew_iff_revC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC47Corelib4Init5Logic8eq_transC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast6sf_ad2C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast?sf_load8_directC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_addiC56Stdlib6ZArith6BinInt1Z7add_0_rC5ARocqVerifyHarness?AgentSubmission3Lib7ZBridge6zr_litC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit6shz_rdC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast6sf_ad4C5ARocqVerifyHarness?AgentSubmission3Lib3Mem4sx32K5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell02C5ARocqVerifyHarness?AgentSubmission3Lib3Mem3le4C5ARocqVerifyHarness?AgentSubmission3Lib3Mem@sext_extract_le4C5ARocqVerifyHarness?AgentSubmission3Lib4Step@rw_cells_read_atK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C46Stdlib4Bool4Bool=negb_true_iffK4ELinuxProcessSemantics5Riscv5Instr5instr05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z6ltb_geC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_slliC5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09C5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_xoriC5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_xoriK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit2Acfunc_addrA_casesC5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit2;cfunc_addrAC5ARocqVerifyHarness?AgentSubmission1B8RT_iface9in_rangesC5ARocqVerifyHarness?AgentSubmission1B6ZA_env<LIB_FP_rangeC5ARocqVerifyHarness?AgentSubmission3Lib5Frame7outsideC5ARocqVerifyHarness?AgentSubmission1B6ZA_env>LIB_A_of_munchC5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit2:cfgLA_funcC5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit29cfgLA_zshC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit3zshC5ARocqVerifyHarness?AgentSubmission3Lib4Step=wa_of_Z_to_bvC47Corelib4Init5Logic6eq_symC5ARocqVerifyHarness?AgentSubmission3Lib6MStateAunsigned_lit_wrapC47Corelib4Init9Datatypes3orbC47Corelib4Init9Datatypes4andbC46Stdlib4Bool4Bool:orb_true_rC5ARocqVerifyHarness?AgentSubmission1Z=DeflateParams8cfunc_idC5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit2?cfunc_addrA_eqbC47Corelib5Lists7ListDef6firstnC5ARocqVerifyHarness?AgentSubmission3Lib4Exec8evt_doneC46Stdlib4Bool4Bool<andb_false_rC5ARocqVerifyHarness?AgentSubmission1A7ZG_dkit7sx32_wzC5ARocqVerifyHarness?AgentSubmission3Lib4Exec8evt_stepC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC5ARocqVerifyHarness?AgentSubmission1B6Z_bkit:land7_al16C47Corelib4Init5Logic9False_indC47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC5ARocqVerifyHarness?AgentSubmission3Lib5Image:ro_bytes_bC5ARocqVerifyHarness?AgentSubmission3Lib5Image>ro_cells_imageC5ARocqVerifyHarness?AgentSubmission6Common8PropExec5v_srlC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7alu_srlK4ELinuxProcessSemantics5Riscv5Instr5instr0:K4ELinuxProcessSemantics5Riscv5Instr5instr03C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast7sf_btgtK46Stdlib9micromega5Tauto8GFormula02C5ARocqVerifyHarness?AgentSubmission1B6Z_bkit:land7_mod8C5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit4FRMPC5ARocqVerifyHarness?AgentSubmission3Lib5Frame3stkC5ARocqVerifyHarness?AgentSubmission3Lib3Mem7mem_invC5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsC5ARocqVerifyHarness?AgentSubmission3Lib5Frame5wmonoC5ARocqVerifyHarness?AgentSubmission3Lib4Exec3evtK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega5Tauto8GFormula06C5ARocqVerifyHarness?AgentSubmission3Lib4Step8ro_cellsC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC5ARocqVerifyHarness?AgentSubmission1B6Zh_kit6zal_exK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK4ELinuxProcessSemantics5Riscv5Instr5instr07C4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC47Corelib4Init5Logic7f_equalC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast6sf_ad1C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast@sf_store8_directC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast@sf_install_storeC5ARocqVerifyHarness?AgentSubmission3Lib4StepArw_cells_store_okC5ARocqVerifyHarness?AgentSubmission3Lib4StepDmem_inv_store_cbytesC5ARocqVerifyHarness?AgentSubmission3Lib4Step>rw_cells_writeC5ARocqVerifyHarness?AgentSubmission3Lib5Cells8cell_updC5ARocqVerifyHarness?AgentSubmission3Lib3Tac@rw_cells_frame_sC5ARocqVerifyHarness?AgentSubmission3Lib3Tac@ro_cells_frame_sC5ARocqVerifyHarness?AgentSubmission1B6ZA_kit;zsh_frame_nC5ARocqVerifyHarness?AgentSubmission3Lib5Frame;wmono_writeC5ARocqVerifyHarness?AgentSubmission3Lib9StoreFast;stk_write_nK46Stdlib9micromega5Tauto8GFormula0:C5ARocqVerifyHarness?AgentSubmission3Lib7ZBridgeBinr64_unsigned_litC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC45stdpp9bitvector;definitions:bv_extractC5ARocqVerifyHarness?AgentSubmission3Lib5Cells7cell_atC5ARocqVerifyHarness?AgentSubmission3Lib4Step@ro_cells_read_atC5ARocqVerifyHarness?AgentSubmission3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast?sf_install_loadC5ARocqVerifyHarness?AgentSubmission6Common8PropExec6v_srliC5ARocqVerifyHarness?AgentSubmission6Common8PropExec8alu_srliC5ARocqVerifyHarness?AgentSubmission6Common8PropExec5v_addC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7alu_addK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05C5ARocqVerifyHarness?AgentSubmission1B6ZA_kit7shz_rdSK47Corelib4Init5Logic2ex01C5ARocqVerifyHarness?AgentSubmission3Lib8StepFast;sf_evt_stepC5ARocqVerifyHarness?AgentSubmission3Lib6ImageA5bsegsK47Corelib7Numbers7BinNums1Z01C5ARocqVerifyHarness?AgentSubmission1A6Shadow3SHBI5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega:ZMicromega;ZArithProof01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201C5ARocqVerifyHarness?AgentSubmission1B6LayoutHg_GOT_shadow_offset_cellC5ARocqVerifyHarness?AgentSubmission1B6LayoutOg_shadow_memory_dynamic_addressC5ARocqVerifyHarness?AgentSubmission1B6Layout@g_GOT_detect_uarC5ARocqVerifyHarness?AgentSubmission1B6LayoutOg_detect_stack_use_after_returnC46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes3nat00K4ELinuxProcessSemantics5Riscv5Instr5aluop01K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00K4ELinuxProcessSemantics5Riscv5Instr5msize04I4ELinuxProcessSemantics5Riscv3Sem4core00K47Corelib4Init5Logic4True01I47Corelib4Init5Logic5False00C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K46Stdlib9micromega5Tauto4kind02K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K47Corelib7Numbers7BinNums1N01K47Corelib4Init9Datatypes3nat01K4ELinuxProcessSemantics5Riscv5Instr5aluop07K4ELinuxProcessSemantics5Riscv5Instr5msize01K4ELinuxProcessSemantics5Riscv5Instr5msize03I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=deflate_state00C5ARocqVerifyHarness?AgentSubmission1B7Z_dimgA3haII47Corelib4Init5Logic4True00C5ARocqVerifyHarness?AgentSubmission1B6Layout@K_HIGH_SHADOW_hic5ARocqVerifyHarness?AgentSubmission1BAZl_dparamsA_front5R_INsC5ARocqVerifyHarness?AgentSubmission1B8RT_iface:USTACK_TOPI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02I5ARocqVerifyHarness?AgentSubmission1A7ZG_drep4DSTx00K4ELinuxProcessSemantics5Riscv5Instr5aluop0:K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06K4ELinuxProcessSemantics5Riscv5Instr5aluop03K4ELinuxProcessSemantics5Riscv5Instr5aluop06C5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit2BZLA_DEFLATE_STOREDC5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit2@ZLA_DEFLATE_FASTC5ARocqVerifyHarness?AgentSubmission1B@Zl_dparamsA_kit2@ZLA_DEFLATE_SLOWC5ARocqVerifyHarness?AgentSubmission1B:D_libiface6LIB_FPC5ARocqVerifyHarness?AgentSubmission1B8RT_iface8SEGTOP_AC5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit=ZLA_CFG_TABLEC5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit<ZLA_DP_FLUSHC5ARocqVerifyHarness?AgentSubmission1B?Zl_dparamsA_kit9ZLA_DP_LVC5ARocqVerifyHarness?AgentSubmission1B>Zl_defl_ifaceAAZLA_DEFLATEPARAMS".
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAA Require DAA_ParModel.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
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

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

Section FR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z).
Variables (gp tp : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Lemma R_INs : In (dl_As L, 5968) (rt_live RT Σ).
Proof. apply LV. do 4 right. left. reflexivity. Qed.


(* the tail of deflateParams' front walk (dpA_frontw), after the status test joins at
   0x87bc8; the three status cases run it alike. *)
Ltac dp_flushes_eq :=
  unfold dparams_flushes; rewrite <- ?cfunc_addrA_eqb;
  repeat match goal with
  | |- context [?a =? ?b] =>
      first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ]
  end; reflexivity.

Ltac dp_close b :=
  lazymatch goal with |- context [dparams_flushes ?d ?l ?s] =>
    replace (dparams_flushes d l s) with b by (symmetry; dp_flushes_eq) end;
  cbv iota;
  apply evt_done; do 8 eexists;
  split; [reflexivity|];
  split; [eassumption|]; split; [eassumption|]; split; [assumption|]; split; [assumption|];
  unfold FRMP; eassumption.

Ltac dp_lf_split :=
  (* 0x87c90: add a3,s0,76; srl; add; lb; bnez; lw a3 = s->last_flush; li a4,-2; bne a3,a4 (taken: flush) *)
  zstep; ck3; sl; zstep;
  lazymatch goal with RLF : - 2 <= ds_last_flush ?d <= 5 |- _ =>
    rewrite (sx32_wz (ds_last_flush d)) by lia;
    zstep;
    let C := fresh "C" in
    assert (C : ds_last_flush d = -2 \/ ds_last_flush d = -1 \/ ds_last_flush d = 0 \/ ds_last_flush d = 1
                \/ ds_last_flush d = 2 \/ ds_last_flush d = 3 \/ ds_last_flush d = 4 \/ ds_last_flush d = 5) by lia;
    destruct C as [C|[C|[C|[C|[C|[C|[C|C]]]]]]]; rewrite C; zstep; closed_br
  end.
Lemma dpA_frontw : forall (me : mem) (d : deflate_state) (level strategy : Z)
    (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (zp1 zp2 zp3 : list byte) (zresv : word),
  stk bsegs me lo sp -> mem_inv bsegs me -> ART RT Σ me -> LIB_A me ->
  DST haI bsegs me L d -> rw_cells bsegs me (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh bsegs me (dl_S L) 14 ->
  (ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666) -> 0 <= level <= 9 -> 0 <= strategy <= 4 ->
  0 <= ds_level d <= 9 -> 0 <= ds_strategy d < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  evt bsegs (fun ms => exists (m1 : mem) (j0 : list byte) (y5 y13 y14 y15 y16 y17 : word),
      ms = MS (mkR ra (wz (sp + -112)) gp tp y5 t1 t2 (wz (dl_As L)) (wz (dl_As L + 200)) (wz (dl_S L)) (wz level) (wz strategy) y13 y14 y15 y16 y17
                   (wz (dl_As L + 196)) s3 (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3 + SHB))
                   (wz ZLA_CFG_TABLE) (wz (18446744073709551615 - ZLA_CFG_TABLE)) s9 s10 s11 t3 t4 t5 t6)
              F (wz (if dparams_flushes d level strategy then ZLA_DP_FLUSH else ZLA_DP_LV)) fc None m1 (seg_rom bsegs)
      /\ munch [(lo, sp)] me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -112)
      /\ rw_cells bsegs m1 (sp + -112) (FRMP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz level) (wz strategy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZLA_DEFLATEPARAMS) fc None me (seg_rom bsegs)).
Proof.
  (* deflateParams' front on large B's 1.4 image, walked by hand (0x87a88 .. the level /
     flush split).  The 1.3.1 replay read a rodata table that 1.4 replaced: 1.4 tests the status against the bitmask
     at 0x103c0 (statuses 57 .. 113) after a range check, then 42 and 666. *)
  intros until zresv. intros STK MI HA LB ST ZS ZSH HST RL RS RLX RSX RLF.
  unfold ZLA_DEFLATEPARAMS, ZLA_DP_FLUSH, ZLA_DP_LV.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS0). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (la_s _ _ LAY) as (_ & AL16s & _). pose proof (la_S _ _ LAY) as (_ & AL16S & _).
  pose proof R_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  pose proof (af_client_consts RT AF Σ me HA) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  pose proof (cfgLA_func me (ds_level d) LB RLX) as CFd. pose proof (cfgLA_func me level LB RL) as CFl.
  pose proof (cfunc_addrA_cases (ds_level d)) as CAd. pose proof (cfunc_addrA_cases level) as CAl.
  unfold ZLA_DEFLATE_STORED, ZLA_DEFLATE_FAST, ZLA_DEFLATE_SLOW in CAd, CAl.
  (* the table's address in the open, so the prologue's stack saves are provably disjoint from it *)
  unfold ZLA_CFG_TABLE in CFd, CFl.
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  (* the frame [lo, sp) is client memory, so ART survives the prologue's saves (the shadow reads need it) *)
  assert (WC : wclient [(lo, sp)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { intros a b x IN R. destruct IN as [E|[]]. injection E as <- <-. left. unfold USTACK_TOP. lia. }
  assert (AM : forall m', munch [(lo, sp)] me m' -> wmono bsegs me m' -> ART RT Σ m')
    by (intros m' MU' WM'; exact (ART_of_munch RT AF Σ me m' _ lo HA LOW MU' WM' WC)).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  open_DST ST. open_A GA. dsred_in GA.
  carve_frame 112%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,-112; the 13 saves; li a3,-2 *)
  do 14 zstep. zstep.
  (* beqz a0 (strm); and a4,a0,7; bnez a4 *)
  zstep. brF. zstep. al8 (dl_S L). zstep. if_false.
  (* auipc a4; ld a4 = the GOT's shadow-offset cell; ld s4 = SHB *)
  zstep. zstep. clear G1. zstep.
  (* strm->zalloc (S + 64): add; srl; add; lbu; bnez; ld; beqz *)
  zstep. ck3. sl. zstep. zstep. brF.
  (* strm->zfree (S + 72) *)
  zstep. ck3. sl. zstep. zstep. brF.
  (* strm->state (S + 56): add a4; srl a6; add a6; lbu a5,0(a6); bnez; ld a5,0(a4); beqz *)
  zstep. ck3. sl. zstep. zstep. brF.
  (* and a7,a5,7; bnez a7; srl a7,a5,3; add; lbu; bnez (the shadow of s->strm) *)
  zstep. al8 (dl_As L). zstep. if_false. ck3. sl.
  (* ld a7,0(a5) = s->strm; beq a7,a0 (taken: s->strm == strm) *)
  zstep. zstep. brT.
  (* s->status (As + 8): add a5,a5,8; srl; add; lb; bnez; lw a5 *)
  zstep. ck3. sl. zstep. rewrite (sx32_wz (ds_status d)) by lia.
  (* add a7,a5,-57; li t0,56; bltu t0,a7 (status - 57 above 56: to 0x87d04, 42 / 666) *)
  destruct HST as [E|[E|E]]; rewrite E.
  - zstep. zstep. zstep. closed_br.
    (* 0x87d04: li a7,42; beq a5,a7 (taken) *)
    zstep. zstep. closed_br.
    (* 0x87bc8 on: the config table's shadow at the current memory (no store follows the prologue) *)
    lazymatch goal with MU : munch _ _ ?m, WM : wmono _ _ ?m, AM : forall m', munch _ _ m' -> wmono _ _ m' -> ART _ _ m' |- _ =>
      pose proof (cfgLA_zsh RT AF Σ m (AM m MU WM)) as ZT; unfold ZLA_CFG_TABLE in ZT end.
    (* lbu a5,0(a6) (the shadow of &strm->state); bnez *)
    zstep. sl.
    (* li a5,-1; bne a1,a5 (level <> Z_DEFAULT_COMPRESSION: taken) *)
    zstep. zstep. brT.
    (* li a5,4; bltu a5,a2 (strategy <= Z_FIXED); li a5,9; bltu a5,a1 (level <= 9) *)
    zstep. zstep. brF. zstep. zstep. brF.
    (* ld s0,0(a4) = strm->state; beqz s0; and a3,s0,7; bnez a3 *)
    zstep. zstep. brF. zstep. al8 (dl_As L). zstep. if_false.
    (* add s2,s0,196; srl s6; add s6; lb a3,0(s6); bnez; lw a3,0(s2) = s->level *)
    zstep. ck3. sl. zstep. rewrite (sx32_wz (ds_level d)) by lia.
    (* li a4,10; bgeu a3,a4 *)
    zstep. zstep. brF.
    (* sll a3,a3,4 (as a product); auipc a4; add s7 = the config table; not s8,s7; bltu s8,a3 *)
    zstep. rewrite ?Z.shiftl_mul_pow2 by lia. try change (2 ^ 4) with 16.
    zstep. zstep. zstep. zstep. brF.
    (* add a3,s7,a3; add a3,a3,8; srl a4; add a4; lbu a4; bnez *)
    zstep. zstep. ck3. sl.
    (* add s1,s0,200; srl s5; add s5; lb a5,0(s5); ld a4,0(a3) = cfunc(s->level); bnez a5 *)
    zstep. zstep. zstep. zstep. zstep. sl.
    (* lw a3,0(s1) = s->strategy; bne a2,a3 *)
    zstep. rewrite (sx32_wz (ds_strategy d)) by lia.
    zstep.
    if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
    { (* the strategy changes: the last_flush test *)
      dp_lf_split. all: first [dp_close true | dp_close false]. }
    { (* the same strategy: sll a3,a1,4; bltu s8,a3; add; add 8; srl; add; lbu; bnez; ld a3 = cfunc(level); beq a4,a3 *)
      zstep. rewrite ?Z.shiftl_mul_pow2 by lia. try change (2 ^ 4) with 16.
      zstep. brF. zstep. zstep. ck3. sl. zstep. zstep.
      if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
      { (* the same function: no flush *) dp_close false. }
      { dp_lf_split. all: first [dp_close true | dp_close false]. } }
  - zstep. zstep. zstep. closed_br.
    (* auipc t0; ld t0 = the status mask (0x103c0); srl a7,t0,a7; and a7,a7,1; beqz a7 (bit 56 set: not taken) *)
    zstep. zstep. zstep. zstep. zstep. closed_br.
    (* 0x87bc8 on: the config table's shadow at the current memory (no store follows the prologue) *)
    lazymatch goal with MU : munch _ _ ?m, WM : wmono _ _ ?m, AM : forall m', munch _ _ m' -> wmono _ _ m' -> ART _ _ m' |- _ =>
      pose proof (cfgLA_zsh RT AF Σ m (AM m MU WM)) as ZT; unfold ZLA_CFG_TABLE in ZT end.
    (* lbu a5,0(a6) (the shadow of &strm->state); bnez *)
    zstep. sl.
    (* li a5,-1; bne a1,a5 (level <> Z_DEFAULT_COMPRESSION: taken) *)
    zstep. zstep. brT.
    (* li a5,4; bltu a5,a2 (strategy <= Z_FIXED); li a5,9; bltu a5,a1 (level <= 9) *)
    zstep. zstep. brF. zstep. zstep. brF.
    (* ld s0,0(a4) = strm->state; beqz s0; and a3,s0,7; bnez a3 *)
    zstep. zstep. brF. zstep. al8 (dl_As L). zstep. if_false.
    (* add s2,s0,196; srl s6; add s6; lb a3,0(s6); bnez; lw a3,0(s2) = s->level *)
    zstep. ck3. sl. zstep. rewrite (sx32_wz (ds_level d)) by lia.
    (* li a4,10; bgeu a3,a4 *)
    zstep. zstep. brF.
    (* sll a3,a3,4 (as a product); auipc a4; add s7 = the config table; not s8,s7; bltu s8,a3 *)
    zstep. rewrite ?Z.shiftl_mul_pow2 by lia. try change (2 ^ 4) with 16.
    zstep. zstep. zstep. zstep. brF.
    (* add a3,s7,a3; add a3,a3,8; srl a4; add a4; lbu a4; bnez *)
    zstep. zstep. ck3. sl.
    (* add s1,s0,200; srl s5; add s5; lb a5,0(s5); ld a4,0(a3) = cfunc(s->level); bnez a5 *)
    zstep. zstep. zstep. zstep. zstep. sl.
    (* lw a3,0(s1) = s->strategy; bne a2,a3 *)
    zstep. rewrite (sx32_wz (ds_strategy d)) by lia.
    zstep.
    if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
    { (* the strategy changes: the last_flush test *)
      dp_lf_split. all: first [dp_close true | dp_close false]. }
    { (* the same strategy: sll a3,a1,4; bltu s8,a3; add; add 8; srl; add; lbu; bnez; ld a3 = cfunc(level); beq a4,a3 *)
      zstep. rewrite ?Z.shiftl_mul_pow2 by lia. try change (2 ^ 4) with 16.
      zstep. brF. zstep. zstep. ck3. sl. zstep. zstep.
      if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
      { (* the same function: no flush *) dp_close false. }
      { dp_lf_split. all: first [dp_close true | dp_close false]. } }
  - zstep. zstep. zstep. closed_br.
    (* li a7,42; beq (not taken); li a7,666; bne (not taken); j 0x87bc8 *)
    zstep. zstep. closed_br. zstep. zstep. closed_br. zstep.
    (* 0x87bc8 on: the config table's shadow at the current memory (no store follows the prologue) *)
    lazymatch goal with MU : munch _ _ ?m, WM : wmono _ _ ?m, AM : forall m', munch _ _ m' -> wmono _ _ m' -> ART _ _ m' |- _ =>
      pose proof (cfgLA_zsh RT AF Σ m (AM m MU WM)) as ZT; unfold ZLA_CFG_TABLE in ZT end.
    (* lbu a5,0(a6) (the shadow of &strm->state); bnez *)
    zstep. sl.
    (* li a5,-1; bne a1,a5 (level <> Z_DEFAULT_COMPRESSION: taken) *)
    zstep. zstep. brT.
    (* li a5,4; bltu a5,a2 (strategy <= Z_FIXED); li a5,9; bltu a5,a1 (level <= 9) *)
    zstep. zstep. brF. zstep. zstep. brF.
    (* ld s0,0(a4) = strm->state; beqz s0; and a3,s0,7; bnez a3 *)
    zstep. zstep. brF. zstep. al8 (dl_As L). zstep. if_false.
    (* add s2,s0,196; srl s6; add s6; lb a3,0(s6); bnez; lw a3,0(s2) = s->level *)
    zstep. ck3. sl. zstep. rewrite (sx32_wz (ds_level d)) by lia.
    (* li a4,10; bgeu a3,a4 *)
    zstep. zstep. brF.
    (* sll a3,a3,4 (as a product); auipc a4; add s7 = the config table; not s8,s7; bltu s8,a3 *)
    zstep. rewrite ?Z.shiftl_mul_pow2 by lia. try change (2 ^ 4) with 16.
    zstep. zstep. zstep. zstep. brF.
    (* add a3,s7,a3; add a3,a3,8; srl a4; add a4; lbu a4; bnez *)
    zstep. zstep. ck3. sl.
    (* add s1,s0,200; srl s5; add s5; lb a5,0(s5); ld a4,0(a3) = cfunc(s->level); bnez a5 *)
    zstep. zstep. zstep. zstep. zstep. sl.
    (* lw a3,0(s1) = s->strategy; bne a2,a3 *)
    zstep. rewrite (sx32_wz (ds_strategy d)) by lia.
    zstep.
    if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
    { (* the strategy changes: the last_flush test *)
      dp_lf_split. all: first [dp_close true | dp_close false]. }
    { (* the same strategy: sll a3,a1,4; bltu s8,a3; add; add 8; srl; add; lbu; bnez; ld a3 = cfunc(level); beq a4,a3 *)
      zstep. rewrite ?Z.shiftl_mul_pow2 by lia. try change (2 ^ 4) with 16.
      zstep. brF. zstep. zstep. ck3. sl. zstep. zstep.
      if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
      { (* the same function: no flush *) dp_close false. }
      { dp_lf_split. all: first [dp_close true | dp_close false]. } }
Qed.

Local Ltac land64 K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; try change (Z.ones 64) with 18446744073709551615 in K).

Ltac dp_frame_tail :=
  split; [eassumption|]; split; [eassumption|]; split; [assumption|]; split; [assumption|];
  unfold FRMP; eassumption.

Ltac dp_bad NV :=
  apply evt_done; do 2 eexists; split; [left; split; [exact NV| do 27 eexists; reflexivity]|]; dp_frame_tail.

Ltac dp_close2 b HV :=
  lazymatch goal with |- context [dparams_flushes ?d ?l ?s] =>
    replace (dparams_flushes d l s) with b by (symmetry; dp_flushes_eq) | _ => fail 100 "T-close2" end;
  cbv iota;
  apply evt_done; do 2 eexists; split; [right; split; [exact HV| do 6 eexists; reflexivity]|]; dp_frame_tail.

(* 0x9db6c on (large 0x87bec), the parameters valid: the walk of dpA_frontw with lv in a1 *)
Ltac dp_good d lv E1 RL9 HV :=
  rewrite E1;
  (* the level's table entry read at the CURRENT memory (posed after the frame's stores, so not transported by them):
     LIB_A survives the frame's munch, as in the ASan library's parA_front *)
  lazymatch goal with LB : LIB_A ?me0, MU : munch [(lo, sp)] ?me0 ?m |- _ =>
    let LBm := fresh "LBm" in
    assert (LBm : LIB_A m)
      by (apply (LIB_A_of_munch me0 m [(lo, sp)]); [exact LB| exact MU|];
          let x := fresh "x" in let Hx := fresh "Hx" in let Rx := fresh "Rx" in
          intros x Hx; pose proof (LIB_FP_range x Hx) as Rx; unfold SEGTOP_A in Rx; cbn [outside]; lia);
    let CFl := fresh "CFl" in let CAl := fresh "CAl" in
    pose proof (cfgLA_func m lv LBm RL9) as CFl; pose proof (cfunc_addrA_cases lv) as CAl;
    unfold ZLA_DEFLATE_STORED, ZLA_DEFLATE_FAST, ZLA_DEFLATE_SLOW in CAl; unfold ZLA_CFG_TABLE in CFl
  | _ => fail 100 "T-LB" end;
  (* the frame's stores are apart from the level's table entry (what zhide made for s->level's entry) *)
  let zhDl := fresh "zhDl" in
  assert (zhDl : zsep (sp + -112) 112 (821088 + lv * 16 + 8) 8) by (unfold zsep; lia);
  (* level -1 -> 6: the walk computes the entry's address to the literal *)
  lazymatch lv with
  | 6 => change (821088 + 6 * 16 + 8) with 821192 in *
  | _ => idtac
  end;
  (* ld s0,0(a4) = strm->state; beqz s0; and a3,s0,7; bnez a3 *)
  zstep; zstep; brF; zstep; al8 (dl_As L); zstep; if_false;
  (* add s2,s0,196; srl s6; add s6; lb a3,0(s6); bnez; lw a3,0(s2) = s->level *)
  zstep; ck3; sl; zstep; rewrite (sx32_wz (ds_level d)) by lia;
  (* li a4,10; bgeu a3,a4 *)
  zstep; zstep; brF;
  (* sll a3,a3,4; auipc a4; add s7 = the config table; not s8,s7; bltu s8,a3 *)
  zstep; rewrite ?Z.shiftl_mul_pow2 by lia; try change (2 ^ 4) with 16;
  zstep; zstep; zstep; zstep; brF;
  (* add a3,s7,a3; add a3,a3,8; srl a4; add a4; lbu a4; bnez *)
  zstep; zstep; ck3; sl;
  (* add s1,s0,200; srl s5; add s5; lb a5,0(s5); ld a4,0(a3) = cfunc(s->level); bnez a5 *)
  zstep; zstep; zstep; zstep; zstep; sl;
  (* lw a3,0(s1) = s->strategy; bne a2,a3 *)
  zstep; rewrite (sx32_wz (ds_strategy d)) by lia;
  zstep;
  let KS := fresh "KS" in
  if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia;
  [ dp_lf_split; first [dp_close2 true HV | dp_close2 false HV]
  | zstep; rewrite ?Z.shiftl_mul_pow2 by lia; try change (2 ^ 4) with 16;
    zstep; brF; zstep; zstep; ck3; sl; zstep; zstep;
    let KF := fresh "KF" in
    if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia;
    [ dp_close2 false HV
    | dp_lf_split; first [dp_close2 true HV | dp_close2 false HV] ] ].

(* 0x9db5c on (large 0x87bdc): li a5,4; bltu a5,a2 (strategy); li a5,9; bltu a5,a1 (level after the mapping) *)
Ltac dp_checks d level strategy lv E1 RLI RSI :=
  let RLV2 := fresh "RLV2" in
  assert (RLV2 : - 2^31 <= lv < 2^31)
    by (clear - RLI E1;
        rewrite <- E1; unfold GzDAA.DAA_ParModel.dp_level, Z_DEFAULT_COMPRESSION; destruct (level =? -1); lia);
  zstep; zstep;
  let K7 := fresh "K7" in
  if_cases K7; zify_cond K7; land64 K7;
  [ let NV := fresh "NV" in
    assert (NV : ~ GzDAA.DAA_ParModel.dp_valid level strategy)
      by (unfold GzDAA.DAA_ParModel.dp_valid, Z_FIXED; let HS' := fresh in intros [_ HS'];
          clear - K7 HS' RSI; Z.div_mod_to_equations; lia);
    dp_bad NV
  | zstep; zstep;
    let K8 := fresh "K8" in
    if_cases K8; zify_cond K8; land64 K8;
    [ let NV := fresh "NV" in
      assert (NV : ~ GzDAA.DAA_ParModel.dp_valid level strategy)
        by (unfold GzDAA.DAA_ParModel.dp_valid; rewrite E1; let HL' := fresh in intros [HL' _];
            clear - K8 HL' RLV2; Z.div_mod_to_equations; lia);
      dp_bad NV
    | let RS1 := fresh "RS1" in let RL9 := fresh "RL9" in let HV := fresh "HV" in
      assert (RS1 : 0 <= strategy <= 4)
        by (clear - K7 RSI; Z.div_mod_to_equations; lia);
      assert (RL9 : 0 <= lv <= 9) by (clear - K8 RLV2; Z.div_mod_to_equations; lia);
      assert (HV : GzDAA.DAA_ParModel.dp_valid level strategy)
        by (unfold GzDAA.DAA_ParModel.dp_valid, Z_FIXED; rewrite E1; lia);
      clear K7 K8;
      dp_good d lv E1 RL9 HV ] ].

(* 0x9db48 on (large 0x87bc8, where the four status paths join) *)
Ltac dp_tail2 d level strategy RLI RSI :=
  lazymatch goal with MU : munch _ _ ?m, WM : wmono _ _ ?m, AM : forall m', munch _ _ m' -> wmono _ _ m' -> ART _ _ m' |- _ =>
    let ZT := fresh "ZT" in pose proof (cfgLA_zsh RT AF Σ m (AM m MU WM)) as ZT; unfold ZLA_CFG_TABLE in ZT
  | _ => fail 100 "T-MU" end;
  (* lbu a5,0(a6) (the shadow of &strm->state); bnez *)
  zstep; sl;
  (* li a5,-1; bne a1,a5 *)
  zstep; zstep;
  let K6 := fresh "K6" in
  if_cases K6; zify_cond K6; land64 K6;
  [ (* level <> -1 *)
    let E1 := fresh "E1" in
    assert (E1 : GzDAA.DAA_ParModel.dp_level level = level)
      by (unfold GzDAA.DAA_ParModel.dp_level, Z_DEFAULT_COMPRESSION;
          let HE := fresh in let HN := fresh in destruct (Z.eqb_spec level (-1)) as [HE|HN]; [| reflexivity];
          exfalso; clear - K6 RLI HE;
          subst; Z.div_mod_to_equations; lia);
    dp_checks d level strategy level E1 RLI RSI
  | (* level = -1: li a1,6 *)
    let E1 := fresh "E1" in
    assert (E1 : GzDAA.DAA_ParModel.dp_level level = 6)
      by (unfold GzDAA.DAA_ParModel.dp_level, Z_DEFAULT_COMPRESSION;
          let HE := fresh in let HN := fresh in destruct (Z.eqb_spec level (-1)) as [HE|HN]; [reflexivity|];
          exfalso; clear - K6 RLI HN;
          Z.div_mod_to_equations; lia);
    zstep; dp_checks d level strategy 6 E1 RLI RSI ].

Lemma dpA_frontw2 : forall (me : mem) (d : deflate_state) (level strategy : Z)
    (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (zp1 zp2 zp3 : list byte) (zresv : word),
  stk bsegs me lo sp -> mem_inv bsegs me -> ART RT Σ me -> LIB_A me ->
  DST haI bsegs me L d -> rw_cells bsegs me (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh bsegs me (dl_S L) 14 ->
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) ->
  - 2^31 <= level < 2^31 -> - 2^31 <= strategy < 2^31 ->
  0 <= ds_level d <= 9 -> 0 <= ds_strategy d < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  evt bsegs (fun ms => exists (m1 : mem) (j0 : list byte),
      ((~ GzDAA.DAA_ParModel.dp_valid level strategy
        /\ exists (x1 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
             ms = MS (mkR x1 (wz (sp + -112)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 (wz (-2)) x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (wz ZLA_DP_EPI) fc None m1 (seg_rom bsegs))
       \/ (GzDAA.DAA_ParModel.dp_valid level strategy
           /\ exists (y5 y13 y14 y15 y16 y17 : word),
                ms = MS (mkR ra (wz (sp + -112)) gp tp y5 t1 t2 (wz (dl_As L)) (wz (dl_As L + 200)) (wz (dl_S L))
                             (wz (GzDAA.DAA_ParModel.dp_level level)) (wz strategy) y13 y14 y15 y16 y17
                             (wz (dl_As L + 196)) s3 (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3 + SHB))
                             (wz ZLA_CFG_TABLE) (wz (18446744073709551615 - ZLA_CFG_TABLE)) s9 s10 s11 t3 t4 t5 t6)
                        F (wz (if dparams_flushes d (GzDAA.DAA_ParModel.dp_level level) strategy then ZLA_DP_FLUSH else ZLA_DP_LV))
                        fc None m1 (seg_rom bsegs)))
      /\ munch [(lo, sp)] me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -112)
      /\ rw_cells bsegs m1 (sp + -112) (FRMP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz level) (wz strategy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZLA_DEFLATEPARAMS) fc None me (seg_rom bsegs)).
Proof.
  intros until zresv. intros STK MI HA LB ST ZS ZSH HST RLI RSI RLX RSX RLF.
  unfold ZLA_DEFLATEPARAMS, ZLA_DP_FLUSH, ZLA_DP_LV, ZLA_DP_EPI.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS0). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (la_s _ _ LAY) as (_ & AL16s & _). pose proof (la_S _ _ LAY) as (_ & AL16S & _).
  pose proof R_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  pose proof (af_client_consts RT AF Σ me HA) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  pose proof (cfgLA_func me (ds_level d) LB RLX) as CFd.
  pose proof (cfunc_addrA_cases (ds_level d)) as CAd.
  unfold ZLA_DEFLATE_STORED, ZLA_DEFLATE_FAST, ZLA_DEFLATE_SLOW in CAd.
  unfold ZLA_CFG_TABLE in CFd.
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  assert (WC : wclient [(lo, sp)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { intros a b x IN R. destruct IN as [E|[]]. injection E as <- <-. left. unfold USTACK_TOP. lia. }
  assert (AM : forall m', munch [(lo, sp)] me m' -> wmono bsegs me m' -> ART RT Σ m')
    by (intros m' MU' WM'; exact (ART_of_munch RT AF Σ me m' _ lo HA LOW MU' WM' WC)).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  open_DST ST. open_A GA. dsred_in GA.
  carve_frame 112%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,-112; the 13 saves; li a3,-2 *)
  do 14 zstep. zstep.
  (* beqz a0 (strm); and a4,a0,7; bnez a4 *)
  zstep. brF. zstep. al8 (dl_S L). zstep. if_false.
  (* auipc a4; ld a4 = the GOT's shadow-offset cell; ld s4 = SHB *)
  zstep. zstep. clear G1. zstep.
  (* strm->zalloc, strm->zfree, strm->state *)
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  (* the shadow of s->strm; ld a7,0(a5) = s->strm; beq a7,a0 (taken) *)
  zstep. al8 (dl_As L). zstep. if_false. ck3. sl.
  zstep. zstep. brT.
  (* s->status (As + 8) *)
  zstep. ck3. sl. zstep. rewrite (sx32_wz (ds_status d)) by lia.
  (* add a7,a5,-57; li t0,56; bltu t0,a7: 42 and 666 by compares at 0x9dc84, 57 and 113 through the bitmask *)
  destruct HST as [E|[E|[E|E]]]; rewrite E.
  - (* 42: bltu taken; li a7,42; beq taken *)
    zstep. zstep. zstep. closed_br. zstep. zstep. closed_br. dp_tail2 d level strategy RLI RSI.
  - (* 57: bltu not taken; auipc t0; ld t0 = the mask; srl; and 1; beqz (bit 0 set: not taken) *)
    zstep. zstep. zstep. closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. dp_tail2 d level strategy RLI RSI.
  - (* 113: as 57, bit 56 *)
    zstep. zstep. zstep. closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. dp_tail2 d level strategy RLI RSI.
  - (* 666: li a7,42; beq (not taken); li a7,666; bne (not taken); j 0x9db48 *)
    zstep. zstep. zstep. closed_br. zstep. zstep. closed_br. zstep. zstep. closed_br. zstep. dp_tail2 d level strategy RLI RSI.
Qed.
End FR.
