(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Zp_slow_kit Zp_fw_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFast6 DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit Zlib_iface Zh_kit ZG_dview ZGp_drep ZA_kit ZAp_env Zp_dimgA ZGp_dkit Zp_defl_iface Zgp_defl_ifaceA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zp_slowA_defs Zgp_defl_iface2A Zgp_defl_iface3A Zgp_huffA_defs Zgp_huffA_kit Zgp_huffA_fillw.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zgp_huffA_fill () := "C46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC47Corelib4Init5Logic6eq_indC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState<ds_lookaheadK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_wsC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_hsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<FillWinModel5fw_wf00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState;cs_avail_inK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P=Zp_defl_iface7din_tieC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_creditI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z;DeflateSafe7hf_fillK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z:DeflateBlk8loop_out03K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zgp_huffA_kit6HKAretC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zgp_huffA_kit3HKAK47Corelib4Init9Datatypes6option02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>Zgp_huffA_defs6HV176LC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zgp_huffA_kit5HINVAC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>Zgp_huffA_defs6huffRAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:Zlib_iface7za_sameK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env5denvA00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_framesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zp_defl_iface6slow_WC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zgp_huffA_kit4FRMAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep4dl_SC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep<dlayA_rangesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AsC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_ApC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AhC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_lbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep6di_topI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_dkit;dlayA_sizesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep:dlay_belowC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env7de_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep7dchunksC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env5de_miC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env6de_stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env6de_artC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A?Zgp_huffA_fillw<huffA_head_zC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface4ASTAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6I_lift9asta_evt'C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_NIC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7zlengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:Zlib_iface8in_chunkI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zp_defl_iface4fw_WC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env6dpostAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6ret_stC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8rt_afterC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z9DeflateLz;fill_windowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<RefDeflSafeW@fill_window_keepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<RefDeflSafeW7fw_keepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState>ds_prev_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState<cs_total_outC47Corelib4Init5Logic7and_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_NOK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep7dio_sep00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5apartC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep8sh_apartK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zgp_huffA_kit:HINVA_callC56Stdlib6ZArith6BinInt1Z7add_0_rC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<RefDeflSafeWAfill_window_factsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<FillWinModel8fw_constC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z6eqb_eqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A?Zgp_huffA_fillw;huffA_f2retC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A?Zgp_huffA_fillw6fillRHC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS<cps_realizesC56Stdlib6ZArith6BinInt1Z7eqb_neqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A?Zgp_huffA_fillw<huffA_f2tailC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A?Zgp_huffA_fillw;huffA_f2litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A?Zgp_huffA_fillw=huffA_head_nzK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep=zs_call_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep3dinC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4doutC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState:cs_out_revI47Corelib4Init5Peano2le00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P;Zp_slow_kit3Box00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep3DSTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep3dzsK46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4DREPK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula06C47Corelib4Init5Logic6eq_symK47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8Zp_dimgA3haIC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=MIN_LOOKAHEADK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetK47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z:DeflateBlk8loop_out00K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z9DeflateLz;block_state01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z:DeflateBlk8loop_out02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>Zgp_huffA_defs7HA_TAILC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>Zgp_huffA_defs6HA_LITI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs4TP_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>Zgp_huffA_defs7HA_HEADI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>Zgp_huffA_defs:HA_FILL_RAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zp_defl_iface>ZA_FILL_WINDOWC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zp_defl_iface;ZA_FW_STACKI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zp_defl_iface:ZA_FW_COSTK47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface:Z_NO_FLUSHC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>Zgp_huffA_defs6HA_EPI".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section FILL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_HUFF_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation FI := (HINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Notation HKA' := (HKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKAret' := (HKAret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Lemma huffA_fill : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  0 <= ds_lookahead X < 2^32 -> (ds_lookahead X <> 0 -> ds_lookahead X <= 2 * dl_ws L) ->
  (ds_lookahead X = 0 -> fw_wf (dl_ws L) (dl_hs L) X) ->
  ds_wrap X <> 2 -> cs_avail_in (ds_strm X) < 2^31 -> P.Zp_defl_iface.din_tie inp X ->
  0 <= rt_credit RT Σc ->
  (forall Σ' X1, hf_fill X flush = (X1, Some (LRet need_more)) -> HKAret' T Σ' k 0 X1) ->
  (forall Σ' X1, hf_fill X flush = (X1, Some LBreak) -> HKA' T Σ' k HA_TAIL X1) ->
  (forall Σ' X1, hf_fill X flush = (X1, None) -> 1 <= ds_lookahead X1 <= 2 * dl_ws L -> HKA' T Σ' k HA_LIT X1) ->
  HKA' T Σc k HA_HEAD X.
Proof.
intros T Σc k X RLA RLAW FWOK WRAP AIN TIE CR0 KRET KBRK KLIT.
  unfold HKA. intros until c. intros SINV Hc. pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  unfold ZA_HUFF_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (de_live _ _ _ _ _ _ ENV) as LV. pose proof (de_mi _ _ _ _ _ _ ENV) as MI. pose proof (de_stk _ _ _ _ _ _ ENV) as STK.
  pose proof (de_art _ _ _ _ _ _ ENV) as ART1.
  destruct (Z.eq_dec (ds_lookahead X) 0) as [LZ|LNZ].
  -
    assert (EU' : bv_unsigned (wz (sp_ + -288)) = sp_ + -288) by (apply unsigned_lit; lia).
    pose proof (huffA_head_z RT AF Σc L X flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 v128 G_LO LOS SPH LAY BEL LV
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 F fc m ART1 ST FR LZ) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    unfold huffRA in Hc1.
    apply (HFW Σc PMc (wz HA_FILL_RA) (wz (sp_ + -288)) gp (wz TP_A) x5 x6 x7 (wz (dl_As L + 212)) (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (dl_As L)) x11 x12 x13 x14
             (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x16 x17 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 160)) (wz (dl_As L + 96)) (wz (dl_As L + 172))
             (wz SHB) (wz (dl_As L + 152)) (wz (dl_As L + 5888)) (wz (dl_As L + 180)) (wz (dl_As L + 5900)) (wz (dl_As L)) (wz (dl_As L + 5904)) x29 x30 x31
             F fc m L X inp (Z.of_nat (length rest0)) lo FDO MST eq_refl eq_refl).
    + split; [exists zp1, zp2, zp3, zresv; exact ZS| exact ST].
    + exact DIN.
    + exact TIE.
    + rewrite EU'. exact ENV.
    + rewrite EU'. unfold ZA_FW_STACK, RT_STACK. lia.
    + pose proof SAME as (_ & _ & _ & CR). unfold ZA_FW_COST. lia.
    + rewrite EU'. unfold dlay_below in *. lia.
    + exact IO.
    + pose proof SAME as (EL & _). rewrite EL. exact INO.
    + apply FWOK. exact LZ.
    + exact WRAP.
    + exact AIN.
    + exact Hc1.
    + intros c2 (Σ' & Hc2 & SAME'). clear Hc1.
      destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m2 & RST & RA & PRESc & [ZS2 ST2]) & Hc2'). clear Hc2.
      destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F2 & fc2 & ->).
      rewrite EU' in RA, PRESc. unfold HA_FILL_RA in Hc2'. rewrite (ret_pc_even 0x8df7c) in Hc2' by lia.
      destruct ZS2 as (zq1 & zq2 & zq3 & zqv & ZS2).
      pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
      assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption). clear KEEP.
      pose proof (HINVA_call RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X (fill_window X) m m2
                    v0 v128 (HV176L L) _ _ _ _ _ _ _ _ (fw_W L lo (sp_ + -288)) SINV RA ltac:(unfold ZA_FW_COST in SAME'; exact SAME') PRESc
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fw_W; cbn [outside] in Hx |- *; lia)
                    ltac:(intros x Hx; unfold fw_W; cbn [outside]; lia)
                    ltac:(intros x Hx; pose proof IO as IO'; destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ SEPos SEPow SEPop SEPoh _ SEPoS _ _];
                          unfold apart in SEPos, SEPow, SEPop, SEPoh, SEPoS; unfold fw_W; cbn [outside]; lia)
                    ST2 ZS2 EO) as SINV2.
      rewrite Z.add_0_r in SINV2. pose proof RA as (ART2 & MI2 & WM2 & STK2).
      pose proof (proj1 SAME') as EL'. pose proof SAME as (EL & _). rewrite EL in EL'.
      assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; rewrite <- EL; exact (LV cc Hcc)).
      remember (fill_window X) as X1 eqn:EX1.
      assert (EFm : hf_fill X flush = (X1, if ds_lookahead X1 =? 0 then (if flush =? Z_NO_FLUSH then Some (LRet need_more) else Some LBreak) else None)).
      { unfold hf_fill. replace (ds_lookahead X =? 0) with true by (symmetry; apply Z.eqb_eq; exact LZ). rewrite <- EX1.
        destruct (ds_lookahead X1 =? 0); [destruct (flush =? Z_NO_FLUSH)|]; reflexivity. }
      unfold Z_NO_FLUSH in *.
      pose proof SINV2 as (_ & _ & _ & _ & FR2 & _).
      pose proof SINV2 as (_ & _ & _ & _ & _ & ST2' & _).
      assert (RLA1 : 0 <= ds_lookahead X1 <= 2 * dl_ws L).
      { pose proof (fill_window_facts (dl_ws L) (dl_hs L) X (FWOK LZ) ltac:(change MIN_LOOKAHEAD with 262; lia)) as FF. cbv zeta in FF.
        rewrite <- EX1 in FF. destruct FF as (_ & _ & _ & (LA1 & LA2) & _). lia. }
      destruct (Z.eq_dec (ds_lookahead X1) 0) as [L0|L0].
      * replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; exact L0).
        destruct (Z.eq_dec flush 0) as [F0|F0].
        -- replace (flush =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; exact F0).
           pose proof (huffA_f2ret RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 v128 G_LO LOS SPH LAY BEL LV'
                         (wz 0x8df7c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 ART2 ST2 FR2 L0 F0) as W.
           walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
           destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->) & Hc3'). clear Hc3.
           exact (KRET Σ' X1 EFm y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F2 fc2 m2 _ _ _ _ _ _ _ c3 SINV2 Hc3').
        -- replace (flush =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; exact F0).
           pose proof (huffA_f2tail RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 v128 G_LO LOS SPH LAY BEL LV'
                         (wz 0x8df7c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 ART2 ST2 FR2 L0 F0 ltac:(lia)) as W.
           walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
           exact (KBRK Σ' X1 EFm (wz 0x8df7c) t0 t1 t2 (wz flush) a1 a2 a3 a4 a6 a7 t4 t5 t6 F2 fc2 m2 _ _ _ _ _ _ c3 SINV2 Hc3).
      * replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; exact L0).
        pose proof (huffA_f2lit RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 v128 G_LO LOS SPH LAY BEL LV'
                      (wz 0x8df7c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 ART2 ST2 FR2 ltac:(lia)) as W.
        walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
        exact (KLIT Σ' X1 EFm ltac:(lia) (wz 0x8df7c) t0 t1 t2 (wz (ds_lookahead X1)) a1 a2 a3 a4 a6 a7 t4 t5 t6 F2 fc2 m2 _ _ _ _ _ _ c3 SINV2 Hc3).
  -
    assert (EF : hf_fill X flush = (X, None)).
    { unfold hf_fill. replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; exact LNZ). reflexivity. }
    pose proof (huffA_head_nz RT AF Σc L X flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 v128 G_LO LOS SPH LAY BEL LV
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 F fc m ART1 ST FR ltac:(lia)) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    exact (KLIT Σc X EF ltac:(pose proof (RLAW LNZ); lia) x1 x5 x6 x7 (wz (ds_lookahead X)) x11 x12 x13 x14 x16 x17 x29 x30 x31 F fc m _ _ _ _ _ _ c1 SINV Hc1).
Qed.
End FILL.
