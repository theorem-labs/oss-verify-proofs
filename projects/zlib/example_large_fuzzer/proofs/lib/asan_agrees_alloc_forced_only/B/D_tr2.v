(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog ZApiL ZHarnessL ZInstL.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_trpro D_trwalk D_trdefs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_D_tr2 () := "C46Stdlib5Lists4List2hdC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=client_staticC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clxCclient_static_rangeK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clxIoutside_of_not_in_ranges'K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AK47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8drv_cellC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clx7LIB_imgC47Corelib4Init5Logic5proj1c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_tr2Doutside_image_rangesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface6LIB_FPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib4Init9Datatypes3nat02C47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8so_linesI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs5TLOOPC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:emit0_nextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs5TFREEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4PMfdC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs5XSUSPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs4TCTXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface9zhl_diffAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs3CLXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs:main_frameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_trpro8tr_frameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0C46Stdlib5Lists4List2InC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface<af_sp0_rangeC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_trpro7tr_xenvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_trpro?trinit_contractK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit8agree_onC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00K47Corelib4Init9Datatypes4list02C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffK47Corelib4Init5Logic2or02K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs=TCTX_in_ownedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=af_live_rangeC56Stdlib6ZArith6BinInt1Z6moduloK47Corelib4Init5Logic2or01C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_emitC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9emit0_outK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01K47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs=TCTX_live_posK46Stdlib9micromega=RingMicromega5Psatz07C56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega5Tauto8GFormula01C45stdpp9bitvector;definitions;bv_unsignedK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4ZPREC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clx:CLX_io_sspC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC47Corelib7Classes?RelationClasses;reflexivityC56Stdlib6ZArith6BinInt1Z6divideC56Stdlib6ZArith6BinInt1Z:mod_divideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6ret_stC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface7leak_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_after_fC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSK46Stdlib9micromega:ZMicromega;ZArithProof03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs:XSUSP_loc'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs=CLXw_libio_nwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs4CLXwc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_tr2>LIB_outside_hic99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_tr2=IO_outside_hiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clx@outside_app_alibC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_rlkitCagree_stack_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7aclientC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface@in_fframe_shadowc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_tr2BLIB_outside_staticc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_tr2AIO_outside_staticC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit@agree_of_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs:XSUSP_incbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:rt_pres_fpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trwalk@tr_fuzz_ret_walkK47Corelib4Init9Datatypes4prod01K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8asta_evtK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefsCagree_ximg_of_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs:agree_ximgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs;CLXw_resumeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit>agree_of_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit>rw_cells_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8af_frameC46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6io_sspC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7drv_sspC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7call_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefsFemit0_next_nonpristineC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs7CLXw_ioC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clxCclient_static_introC47Corelib4Init5Logic6or_indC47Corelib4Init5Logic7and_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clxHnot_in_ranges_of_outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit9agree_subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trwalk@tr_emit_ret_walkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit;agree_transC46Stdlib5Lists4List9in_or_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs<TCTX_leak_nwC47Corelib4Init3Nat3addC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs=tr_enter_loopC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS<cps_realizesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:t_emit_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8t_eq_symK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS4cpsEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec9ZHarnessL=harness_callLC47Corelib4Init9Datatypes3sndI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8entry_stC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon3evwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs7tr_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC46Stdlib9micromega;ZifyClasses6mkapp2I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio;stdout_initI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec6ZInstL9the_zapiLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface6e_fuzzC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface9FUZZ_LEAKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface9FUZZ_COSTI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8TR_EMPTYC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs5IN_CBK46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C56Stdlib6ZArith4Znat5Nat2Z8inj_succC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_iface9SSP_GUARDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7ERRNO_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7TR_INITC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout<g_read_stageC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9e_vprintfI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C56Stdlib6ZArith4Znat5Nat2Z6inj_ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6e_freeC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4fds0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4TP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8TR_LATCHI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02I4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface9FUZZ_LIVEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8LIVE_MAXC56Stdlib6ZArith6BinInt1Z;le_preorderC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface:FUZZ_STACKC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8FMT_emitC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8RT_STACK".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section Tr2.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable fs : Fs.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis FUZZ : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB.
Hypothesis VPR : vprintf_emit0_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, g_read_stage in *; lia.

Lemma outside_image_ranges : forall (W : list (Z * Z)), (forall x, in_ranges W x -> client_static x) ->
  forall x, SEGTOP_A <= x -> outside W x.
Proof.
ltac2:(KReplay.run1 (kr_t_D_tr2 ()) ["Tr2"] "h04__p1h14__p2h24__x1h34__x2h41xh51Hh62HWh73Hinh82Hxh91Wh:7__arithh;4__ffh<8__varmaph=5__witp;2p;1p;4p;7p;3p;6p;8p-1p10000p4p710p8p1000Gp4p70p10015p4p710p8p1001Rp4p7210R0p1002>p4p710p8P0p1002Zp4p710p8g0038j2RTg003Xj1;Tg0048j29Tg005\j1?Tg007Dj21Tg007`j2ITg009Kj12Tg00:0j1ATg00:Nj2:Tg00:jj28Tg00;Ej1=Tg00;ej2<Tg00<Cj1QTg00<aj4PTg00=?j1OTg00=]j1HTg00>Hj26Tg00>kj47Tg00?Vj7DTg00@:j1CTg00@\j2BTg00A>j2ETg00AXj2FTg00BDj3GTg00B^j3@Tg00C=j4JTg00Coj1KTg00DHj3>Tg00F9j6LTg00F]j7MTg00GAj8NTf0R0#2#2p=0f1R1g00GeR2g00HDR3P3g00HdR4P0ELp=5P1P2P3P3P4P0g00IDFMp=4f3R5P2P3P3P4f2R6P1P0GNp=3g00IdR7/R7#;1910%?1[^47g00JBR8/101951R9P5P6P0O2,I6g00KeR:#2R;#2#0#0#0#0#0#0#0#AR</161:68'8p-0R=g00LJR>#=%;>P71<76P1%Q7CP%O7%H7R>P>P2P3P3P4f4R2,5>P7167;R;g00M6167:R:C7,4>FD%C3R3P>P7P:g00M]P;C7,4>P3f5R3,5>C3C31B>4P0P6g00NDR>g00NdR4'E1F06=G>4dg00OD=@71CJb;b<b=X27X37X0=W11:10,861116P3[[^27^37^0=^1=P0g00Ob11<2P2P8P1P5O6b:b5W7%K9e9>51W8X47W6W9o"). Qed.

Lemma LIB_outside_hi : forall x, SEGTOP_A <= x -> outside LIB_FP x.
Proof.
ltac2:(KReplay.run1 (kr_t_D_tr2 ()) ["Tr2"] "h02Hxh11xp;2p;1p;3g0048j26Tg005\j15Tg00P?j10Tg00Coj11Tg00Q`j24Tg00S?j32Tg00SZj23Tg00UFR0g00Idf0R1,60f1R0#5%00#1140132W0W1'3o"). Qed.

Lemma IO_outside_hi : forall x, SEGTOP_A <= x -> outside IO_FP x.
Proof using IO_img.
ltac2:(KReplay.run1 (kr_t_D_tr2 ()) ["Tr2"] "h02Hxh11xp;2p;1p;3g0048j27Tg005\j16Tg00P?j10Tg00Coj11Tg00Vij25Tg00:jj22Tg00S?j33Tg00SZj24Tp,5IO_FPR0g00Idf0R1,70f1R0#6%00#1g00UF/50'2p,6IO_imgP0P1O233W0W1'4o"). Qed.

Lemma LIB_outside_static : forall x, ~ (0x10000 <= x < SEGTOP_A) -> outside LIB_FP x.
Proof.
ltac2:(KReplay.run1 (kr_t_D_tr2 ()) ["Tr2"] "h03Hinh12Hxh21xp;1p;2p;3g00:0j1=Tg007Dj24Tg00:Nj23Tg00:jj2<Tg00Coj11Tg0048j2;Tg005\j15Tg00P?j16Tg00Q`j27Tg00S?j38Tg007`j29Tg00DHj3:Tg009Kj12Tf0R0#2#2p=0g00Idg00Ke#0#0#0#0#0#0#0#0#=/40g00JB,30'<#1g00UFR1f1R21;12R1P2f2R2%52%62#1172038'9O1W0%11e3:W1W2o"). Qed.
Lemma IO_outside_static : forall x, ~ (0x10000 <= x < SEGTOP_A) -> outside IO_FP x.
Proof using IO_img.
ltac2:(KReplay.run1 (kr_t_D_tr2 ()) ["Tr2"] "h03Hinh12Hxh21xp;1p;2p;3g00:0j1=Tg007Dj2;Tg00:Nj24Tg00:jj23Tg00Coj11Tg0048j2<Tg005\j1:Tg00P?j15Tg00Vij26Tg00S?j37Tg007`j28Tg00DHj39Tg009Kj12Tf0R0#2#2p=0g00Idg00Ke#0#0#0#0#0#0#0#0#=/;0g00JB,40'3#1p,5IO_FPR1f1R21<12R1P2f2R2%:2%52#1g00UF/62'3p,6IO_imgP2P0O237'8O1W0%11e39W1W2o"). Qed.

Theorem tr_iter : forall pl k so dv usp buf cap x0 x1 x2 x3 x4 x5 x6 x7, (so = stdout_init \/ exists j, (j < 499)%nat /\ so = so_lines j) ->
  cpsE bsegs (TLOOP RT OUT_rep ERR_rep XENV XENV_FP LIB fs pl k so dv usp buf cap x0 x1 x2 x3 x4 x5 x6 x7)
    (evw 2 (fst (harness_callL the_zapiL pl dv)) ++ evw 1 (emit0_out so))
    (fun c => (1 < k /\ TLOOP RT OUT_rep ERR_rep XENV XENV_FP LIB fs pl (k - 1) (emit0_next so) (snd (harness_callL the_zapiL pl dv)) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c)
              \/ (k = 1 /\ TFREE RT OUT_rep ERR_rep XENV LIB fs (emit0_next so) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c)).
Proof using AF AF_DRV FUZZ VPR OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros pl k so dv usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 Hso T c HL Hk.
  destruct HL as (Σ & plen & d & owned & payload & gp & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s3
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7
                  & F & fc & m & HA & HT & Hk14 & HCR & HLEN & HPL & HZD & HDV).
  subst pl.
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof XTR as (_ & XINCB & _ & INFP).
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity. unfold ASTK in LOE.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
  assert (DPOS : 0 < d /\ ((exists p n, In (p, n) (rt_live RT Σ) /\ p <= d /\ d + plen <= p + n) \/ payload = [])).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ].
    - destruct (P0 Z0) as [-> _]. split; [unfold TR_EMPTY; lia|]. right. destruct payload; [reflexivity| cbn in PL; lia].
    - rewrite (P1 ltac:(lia)).
      assert (IN : In (owned, plen) (rt_live RT Σ)) by (eapply TCTX_in_owned; [exact HT| exact NZ]).
      pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & _).
      split; [lia|]. left. exists owned, plen. split; [exact IN| lia]. }
  assert (LVP : forall p n, In (p, n) (rt_live RT Σ) -> 0 < n) by (eapply TCTX_live_pos; exact HT).
  assert (HLM : Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE <= LIVE_MAX) by (unfold LIVE_MAX, FUZZ_LIVE, FUZZ_LEAK in *; lia).
  assert (HCO : FUZZ_COST <= rt_credit RT Σ) by (unfold FUZZ_COST in *; nia).
  assert (HS0 : bv_unsigned (Z_to_bv 64 plen) < bv_unsigned (Z_to_bv 64 (usp - 160))
                \/ bv_unsigned (Z_to_bv 64 plen) mod 8 <> 0 \/ 2^63 <= bv_unsigned (Z_to_bv 64 plen))
    by (left; rewrite EU, unsigned_lit by lia; ul).
  assert (HSSP : io_ssp m) by (io_ssp_tac AF_DRV).
  assert (HST : stk bsegs m lo (bv_unsigned (Z_to_bv 64 (usp - 160)))) by (rewrite EU; exact ST0).
  assert (HLO1 : rt_sp0 RT Σ - STACK_WIN <= lo) by ul.
  assert (HLO2 : lo + FUZZ_STACK <= bv_unsigned (Z_to_bv 64 (usp - 160))) by (rewrite EU; ul).
  assert (HSP1 : bv_unsigned (Z_to_bv 64 (usp - 160)) + 16 <= USTACK_TOP) by (rewrite EU; ul).
  assert (HSP2 : bv_unsigned (Z_to_bv 64 (usp - 160)) mod 16 = 0)
    by (rewrite EU; apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 10); lia).
  assert (HSP3 : bv_unsigned (Z_to_bv 64 (usp - 160)) <= rt_sp0 RT Σ) by (rewrite EU; lia).
  pose proof (FUZZ Σ fds0 fs (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
                (Z_to_bv 64 d) (Z_to_bv 64 d) (Z_to_bv 64 plen) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k)
                (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m d payload lo dv) as FZ.
  rewrite <- PL in FZ.
  eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
  apply (FZ eq_refl eq_refl eq_refl eq_refl (proj1 DPOS) PB BD (proj2 DPOS) FRS LVP HLM HCO HS0
            (proj1 (proj2 (proj2 (proj2 CLX0)))) HZD HDV (proj1 (proj2 CLX0)) HSSP ART0 MI0 HST HLO1 HLO2 HSP1 HSP2 HSP3); [exact HA|].
  intros cf1 (Σ1 & leaked & Hc1 & LV1 & (LKN & LKP) & FRS1 & SP1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS1 & (ART1 & MI1 & ST1) & PRES1 & LIB1 & ZD1 & DV1 & ERR1 & OUTP1) & Hc1').
  destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  rewrite EU in ST1, PRES1.
  rewrite (ret_pc_even RET_FUZZ) in Hc1' by lia.
  assert (CW1 : CLXw OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) so m1)
    by exact (CLXw_libio_nw OUT_rep ERR_rep IO_FP XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img
                (XSUSP XENV XENV_FP) so m m1 _ _ _ (XSUSP_loc' XENV XENV_FP XTR) CLX0 PRES1 LIB1 (OUTP1 so (proj1 CLX0)) ERR1).
  pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; apply outside_app_alib; [apply LIB_outside_hi| apply IO_outside_hi]; ul)) as AG1.
  assert (AGD1 : agree_on (fun x => d <= x < d + plen) m m1).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; lia|].
    rewrite (P1 ltac:(lia)) in *. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES1). intros x Hx.
    assert (IN : In (owned, plen) (rt_live RT Σ)) by (eapply TCTX_in_owned; [exact HT| exact NZ]).
    pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & R2 & R3).
    split; [right; right; left; exists owned, plen; split; [exact IN| lia]|].
    apply outside_app_alib; [apply LIB_outside_static| apply IO_outside_static]; lia. }
  destruct (XSUSP_incb XENV XENV_FP m1 (proj1 (proj2 (proj2 CW1)))) as [vi IC1].
  pose proof (tr_fuzz_ret_walk (usp - 160) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen) (Z_to_bv 64 d) a1' a2' a3' a4' a5' a6' a7'
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3' t4' t5' t6' vi F' fc' m1 lo ST1
                ltac:(ul) ltac:(ul) ltac:(apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 10); lia)
                ltac:(ul) IC1 MI1) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ1 _ fs _ _ W1') Hc1').
  intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & junk & -> & MU2 & WM2 & MI2 & EF1 & EF2 & EF3 & ST2 & IC2) & Hc2').
  assert (AGX2 : agree_ximg m1 m2).
  { apply (agree_ximg_of_munch _ _ _ MU2). intros x Hx Hn. cbn [outside]. split; [ul|]. split; [lia| exact I]. }
  assert (CW2 : CLXw OUT_rep ERR_rep LIB XENV so m2)
    by exact (CLXw_resume OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR so m1 m2 CW1 AGX2 WM2 IC2).
  pose proof CW2 as (OUT2 & ERR2 & XE2 & LIB2 & (g2 & SSP2) & _).
  assert (ZD2 : zhl_diffA m2 (snd (harness_callL the_zapiL plen dv))).
  { unfold zhl_diffA in ZD1 |- *. apply (rw_cells_agree bsegs m1 m2 _ _ ZD1); [| exact WM2].
    apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbv beta in Hx.
    cbn [outside]. unfold IN_CB. split; [ul|]. split; [lia| exact I]. }
  assert (ART2 : ART RT Σ1 m2).
  { apply (af_frame RT AF Σ1 m1 m2 (usp - 160 - 80) ART1); [rewrite SP1; ul| |exact WM2].
    intros a Ha. apply MU2. cbn [outside]. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
    intros Hin. apply Ha. right; left. replace (bv_unsigned a) with IN_CB by lia. exact CSI. }
  assert (EU2 : bv_unsigned (Z_to_bv 64 (usp - 160 - 80)) = usp - 160 - 80) by (apply unsigned_lit; ul).
  apply (VPR Σ1 fds0 fs (Z_to_bv 64 RET_VPRINTF) (Z_to_bv 64 (usp - 160 - 80)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen)
           (Z_to_bv 64 d) (Z_to_bv 64 FMT_emit) (Z_to_bv 64 (usp - 160 - 80 + 24)) a2' a3' a4' a5' a6' a7' (Z_to_bv 64 owned)
           (Z_to_bv 64 0) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 so
           (usp - 160 - 80 + 24) lo); try reflexivity; try assumption.
  + rewrite EU2. reflexivity.
  + destruct Hso as [->|(j & Hj & ->)]; [left; reflexivity| right; exists j; split; [lia| reflexivity]].
  + io_ssp_tac AF_DRV.
  + unfold call_ok. rewrite EU2, SP1. split; [exact ST2|]. ul.
  + intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (v & m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & OUT3 & ERRP3) & Hc3').
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & ->).
    rewrite EU2 in ST3, PRES3.
    rewrite (ret_pc_even RET_VPRINTF) in Hc3' by lia.
    assert (CLX3 : CLX OUT_rep ERR_rep XENV LIB (emit0_next so) m3)
      by exact (CLXw_io OUT_rep ERR_rep IO_FP XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img
                  XENV so (emit0_next so) m2 m3 _ _ _ XENV_loc CW2 PRES3 WM3 OUT3 (ERRP3 ERR2) (emit0_next_nonpristine so)).
    pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES3 ltac:(intros x Hx; apply IO_outside_hi; ul)) as AG3.
    assert (ZD3 : zhl_diffA m3 (snd (harness_callL the_zapiL plen dv))).
    { unfold zhl_diffA in ZD2 |- *. apply (rw_cells_agree bsegs m2 m3 _ _ ZD2); [| exact WM3].
      apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES3). intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbv beta in Hx.
      assert (INL : in_ranges LIB_FP x) by (apply diff_lib_fp; unfold ZHL_DIFF_A; lia).
      split; [right; left; exact (proj1 (LIB_img x INL))|].
      apply outside_of_not_in_ranges'. intros Hin. exact (not_in_ranges_of_outside _ _ (proj2 (proj2 (IO_img x Hin))) INL). }
    assert (EF1' : rw_cells bsegs m3 (usp - 160 - 80) [C8 (Z_to_bv 64 (usp - 160 - 80 + 24)); C8 (Z_to_bv 64 RET_EMIT); CB 8 junk]).
    { apply (rw_cells_agree bsegs m2 m3 _ _ EF1); [| exact WM3]. eapply agree_sub; [exact AG3|]. intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
    assert (EF2' : rw_cells bsegs m3 (usp - 160 - 80 + 24) [C8 (Z_to_bv 64 0)]).
    { apply (rw_cells_agree bsegs m2 m3 _ _ EF2); [| exact WM3]. eapply agree_sub; [exact AG3|]. intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
    assert (EF3' : rw_cells bsegs m3 (usp - 160 - 80 + 32) [C8 a2'; C8 a3'; C8 a4'; C8 a5'; C8 a6'; C8 a7']).
    { apply (rw_cells_agree bsegs m2 m3 _ _ EF3); [| exact WM3]. eapply agree_sub; [exact AG3|]. intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
    pose proof (tr_emit_ret_walk (usp - 160) k gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen) (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 owned) s8 s9 s10 s11 u3 u4 u5 u6 a2' a3' a4' a5' a6' a7'
                  F3 fc3 m3 lo junk ST3 ltac:(ul) ltac:(ul)
                  ltac:(apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 10); lia)
                  ltac:(ul) ltac:(lia) EF1' EF2' EF3' MI3) as W3.
    lazymatch type of W3 with evt bsegs _ ?X =>
      assert (W3' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W3) end.
    clear W3.
    apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ1 _ fs _ _ W3') Hc3').
    intros cf4 Hc4.
    destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & ((s3x & Hcase) & ST4) & Hc4').
    assert (AG13 : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m1 m3).
    { apply (agree_trans _ m1 m2 m3).
      - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn. split; [lia|]. split; [ul| exact I].
      - eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta in *. lia. }
    assert (AG03 : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m3)
      by exact (agree_trans _ m m1 m3 AG1 AG13).
    assert (AGD03 : agree_on (fun x => d <= x < d + plen) m m3).
    { apply (agree_trans _ m m1 m3); [exact AGD1|].
      destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; lia|].
      assert (IN0 : In (owned, plen) (rt_live RT Σ)) by (eapply TCTX_in_owned; [exact HT| exact NZ]).
      assert (IN : In (owned, plen) (rt_live RT Σ1)) by (rewrite LV1; apply in_or_app; right; exact IN0).
      pose proof (af_live_range RT AF Σ1 m1 owned plen ART1 IN) as (R1 & R2 & R3).
      rewrite (P1 ltac:(lia)) in *. apply (agree_trans _ m1 m2 m3).
      - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn. split; [ul|]. split; [ul| exact I].
      - apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES3). intros x Hx.
        split; [right; right; left; exists owned, plen; split; [exact IN| lia]|].
        apply IO_outside_static. lia. }
    assert (HT3 : TCTX RT OUT_rep ERR_rep LIB XENV Σ1 (emit0_next so) usp buf cap plen d owned payload
                    c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m3)
      by exact (TCTX_leak_nw RT OUT_rep ERR_rep LIB AF (XSUSP XENV XENV_FP) XENV Σ Σ1 so (emit0_next so) usp buf cap plen d owned payload
                  c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m3 leaked HT ART3 MI3 ST4 SP1 LV1 LKP FRS1 CLX3 AG03 AGD03).
    destruct Hcase as [(K1 & ->)|(K1 & ->)].
    * eapply (tr_enter_loop RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR
                (snd (harness_callL the_zapiL plen dv)) (k - 1) (emit0_next so) Σ1 usp buf cap plen d owned payload);
        [exact HT3| lia| unfold FUZZ_COST in *; nia| rewrite LV1, length_app; unfold FUZZ_LEAK in *; lia| exact ZD3| exact DV1| exact Hc4'|].
      intros c' HL'. apply Hk. left. split; [exact K1| exact HL'].
    * apply Hk. right. split; [exact K1|].
      exists Σ1, plen, d, owned, payload, gp, u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, s3x, s8, s9, s10, s11.
      exists u3, u4, u5, u6, c0, c1, c2, c3, c4, c5, c6, c7, F3, fc3, m3.
      split; [exact Hc4'| exact HT3].
Qed.

End Tr2.
