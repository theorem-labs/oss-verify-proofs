(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs FX_Layout FX_Exit FX_Stdio_iface I_iodefs X_atexit X_atx X_xdefs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore AsanPlan AsanPlanSound AsanPlanSoundSums.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import HandoffKit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import HandoffImage.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_HandoffCLX () := "C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfK47Corelib4Init9Datatypes4list01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01K47Corelib4Init5Logic3and01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell03K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell04K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C47Corelib4Init9Datatypes6lengthC56Stdlib5Arith8PeanoNat3Nat3eqbc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9cells_wfbC47Corelib4Init9Datatypes9andb_propI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C56Stdlib5Arith8PeanoNat3Nat6eqb_eqC47Corelib4Init9Datatypes8list_indK47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes3nat00K47Corelib4Init5Logic2eq01C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic9False_indC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9blist_eqbC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic5False00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX8hs_cellsC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3lebc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX8hs_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A:HandoffKit2mHC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6leb_leC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP2knC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage8klit_cutC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP8hs_tableI47Corelib4Init9Datatypes6option00C45stdpp9bitvector;definitions7Z_to_bvC47Corelib5Lists7ListDef3mapK47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes6option02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX<blist_eqb_eqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage:hi_lit_cutC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX?cells_wfb_soundK47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX;hs_rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage9seg_rw_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX;hi_ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage?seg_rw_ok_soundC47Corelib4Init5Logic5proj1I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage9stk_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_wfC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List9app_nil_rC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib5Arith8PeanoNat3Nat7add_0_rK47Corelib4Init5Logic2ex01K47Corelib4Init9Datatypes3nat01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9hs_out_okc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9out_cellsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX7hs_wordC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8I_iodefs8OUT_repAc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX7hi_blobC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio9so_activeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio8so_firstC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio9so_lbf_nlC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9FX_Layout:file_cellsC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio8to_bytesc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX7hs_blobc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX;hi_rw_cellsC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega6VarMap1t01C46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init9Datatypes3nat02C46Stdlib9micromega;ZifyClasses5mkappC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio;stdout_initc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9hs_err_okc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9err_cellsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX8err_wendc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX5err_eC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8I_iodefs8ERR_repAI47Corelib4Init5Logic2or00C46Stdlib4Bool4Bool8orb_propK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec9u64_rangeK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula01K46Stdlib9micromega5Tauto8GFormula0:K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega5Tauto4kind02K46Stdlib9micromega=RingMicromega3Op205c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX6hs_gdsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7X_xdefs6gds_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7X_xdefs8gd_cellsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7X_xdefs5gdesc00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9mod_smallC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S7u_lit64C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX25two64c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9hs_tid_okK:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX24expr01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage7kw_findc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX6x_tidEC56Stdlib6ZArith6BinInt1Z3subK:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26kentry06C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP7fact_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage:kw_find_inK:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX25saddr01K:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26kentry01C46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS2MrC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS7co_knowC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS=fact_ok_soundC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S9kentry_okC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26edenotK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A:HandoffKit8hk_kwordC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS?AxSymExec3Sound4AX2S6estartC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics@word_to_le_bytesc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX;clx_u64_litC56Stdlib6ZArith6BinInt1Z7add_0_lC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C46Stdlib9micromega;ZifyClasses3injK46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC46Stdlib9micromega;ZifyClasses6mkapp2I:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX24expr00I:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26kentry00C46Stdlib9micromega8ZifyInst7Inj_Z_Zc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX:hs_xenv_okc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX8x_atexitc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX6x_libcc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX7x_stdinC47Corelib4Init9Datatypes4negbc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX7hs_byteC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7X_xdefs5XENVAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7X_xdefs6XCOREAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx6atx_phC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7X_xdefs6XRESTAc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX6hi_tidC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx7atx_tabC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx9atx_latchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx8atx_slotC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8X_atexit<atexit_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7FX_Exit:stdin_fileC47Corelib4Init5Logic3notc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX6hi_gdsC46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z7eqb_neqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs8TR_LATCHC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs5IN_CBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx6ATX_F1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx6ATX_A1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7X_xdefs8asan_gdsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx9atx_phase00K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx9atx_phase01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx3ATXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx7BUILTINC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx6E_CALLK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx9atx_phase02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5X_atx7E_GUARDc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX9hs_clx_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<HandoffImage>hi_clx_staticsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX6hi_outc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX6hi_errc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX7hi_xenvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs3CLXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7D_iface9SSP_GUARDC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs7ERRNO_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout<g_read_stageC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs7TR_INIT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance hc_fx : PropExec.FPState := PropExec.fx0.

Fixpoint cells_wfb (cs : list cell) : bool :=
  match cs with
  | [] => true
  | CB n bs :: r => (Nat.eqb (length bs) n && cells_wfb r)%bool
  | _ :: r => cells_wfb r
  end.

Lemma cells_wfb_sound : forall cs, cells_wfb cs = true -> cells_wf cs.
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffCLX ()) [] "p'0h01Hh11ni001nh21vi011vh32csh41mh52H1h62H2h72IHh81bi021bh92bsi032bsh:1ci041ch;1rp;1p;4p;2p;3p;5p10000p4p710p1000Mp4p710p8g000kj1?Tg001Kj12Tg002hj1CTg003Hj15Tg003mj1=Tg004Kj1>Tg004nj1<Tg006Ij4;Tg006dj18Tg008?j19Tg009Zj1:Tg00;5j2BTg00<Pj26Tg00=0j27Tg00=Pj1ATg00?1j3GTg00?TR0j2@Tg00?oj33Tg00@Ij2FTg00@lj5ETg00ANj3DTg00AnR1f0R2#Ag00BNR333p=1g00BnR4f1R5;D2p=0A3123p=4%?4R3P4%12%25[R1X33%C4#1g00DIR6W0f2R7/05#1P4f3R8,02#1f4R9,05#2]0P8g00De#5#5#5R:#5#5#5#=#>R;%<2/09#1g00EJf5R<#2P6P9P2O1C;R6%<5/0<#2eW0W2P2O1%82/09#1P6%85/0<#2eW0X2;P2O1%92/09#1P6%95/0<#2eW0X2;P2O1%=:#>R:%:2/09#1P6%:5/0<#2eW0W8P2O1g00EfR6%?:1B52f6R;'0#116:5/77R=f7R>#AR?;G2%4=%4?'@P016:7/78#4f8R?#116:8=369f9#2'@P216:9/7<#4f;R<#116:;=36>f<#2P01752#4A3675[R0A36521775#4R;[A3687\;1F52P5n2001000000120000000X46X16P0^46^16P216:>P?P7O3b0P<P2O1C;W6W5P5P2O2n2001000000120000000b01B75/0>#2eW0W9W1P5P2O2n0110400051010110101101011010220100103P2O1W0X71X;3X:4P2DEW3o"). Qed.

Fixpoint blist_eqb (xs ys : list byte) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => (bv_eqb x y && blist_eqb xs' ys')%bool
  | _, _ => false
  end.

Lemma blist_eqb_eq : forall xs ys, blist_eqb xs ys = true -> xs = ys.
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffCLX ()) [] "p'0h01Hh12xsh21yh32ysh42H0h52H1h61ah71bi001bh83ys0h92H2h:2IHh;1eh<1xi011lp;1p;3p;2p;6p;5g003Hj15Tg003mj1BTg004Kj1;Tg000kR0j1:Tg00?oj30Tg002hj1<Tg00FEj29Tg00ANj31Tg00F_j67Tg00G;j26Tg00GZj34Tg00HGj28Tg00?1j3ATg00?TR1j2@Tg00Ihj3=Tg000Mj6>Tg00@lj5?Tg00AnR2f1R3f0R4'8g00BNR530p=2A0245p=3g00De#5#5#5#BR6#;R7#:R8P71234f2R9=083[^38R:X18P0P7%<7R;/24A08;3[P412;;198;W0A1734R<,2;P2g00J]P2p-0P4g00K=R=g00EJn0110000020000X;2g00DIP5P4E7R5P=f3R2=179R>908;/64b4W0X38X27P3P4O2n10110100020020100101X88P0P7f4R0=172R?/24f5R@=170R0=083[P412>;P5P=A080;/64b4W0f7R0f6517/2<f8R<=469R;1803R0;A4%3;%30'@P1f9R0=462#312<9f:=170=08?P4f;R?=46@#312?@P1A4634#3A0793[R1A0734A4693#3R?[A0729\?A=634P3n2001000000120000000X77X67P1^77^67P4f>R1P<P9O3A071<P7f?R6f@R?=176A1740508X27P8P<A17?4A17?0508X18A176<,98P1f=P<P9O2E>P0P4E7b5b0W9W5P3P4O2n2001000000121000000b0W0X38X27P3P4O2n10110100020021100101X88X::X18X<7P4D?W1o"). Qed.

Definition hs_bytes (ch : acs) (a n : Z) : option (list byte) :=
  match AP.hs_table bsegs (klit_cut a (a + n) (kn ch)) a n with Some zs => Some (map (Z_to_bv 8) zs) | None => None end.

Definition hs_cells (ch : acs) (a : Z) (cs : list cell) : bool :=
  (cells_wfb cs && Z.leb 0 a && Z.leb (a + Z.of_nat (cells_size cs)) (2 ^ 47)
   && match hs_bytes ch a (Z.of_nat (cells_size cs)) with
      | Some bs => blist_eqb (cells_bytes cs) bs
      | None => false
      end)%bool.

Definition hs_rw_cells (ch : acs) (a : Z) (cs : list cell) : bool :=
  (hs_cells ch a cs && seg_rw_ok bsegs a (Z.of_nat (cells_size cs)))%bool.

Definition dec_le (bs : list byte) : Z := fold_right (fun b acc => bv_unsigned b + 256 * acc) 0 bs.
Definition hs_word (ch : acs) (a : Z) (n : nat) : word :=
  match hs_bytes ch a (Z.of_nat n) with Some bs => Z_to_bv 64 (dec_le bs) | None => Z_to_bv 64 0 end.
Definition hs_blob (ch : acs) (a : Z) (n : nat) : list byte :=
  match hs_bytes ch a (Z.of_nat n) with Some bs => bs | None => [] end.
Definition hs_byte (ch : acs) (a : Z) : byte := nth 0 (hs_blob ch a 1) (Z_to_bv 8 0).

Section Cells.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').

Lemma hi_ro_cells : forall a cs, hs_cells ch a cs = true -> ro_cells bsegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffCLX ()) ["Cells"] "p'0h01Hh12Hbh22Hth32Hah43Hhih53Hloh66__sat2h74__x1h81mh91nh:2Hlh;3Hwfh<7__arithh=4__ffh>6__sat1h?8__varmaph@5__withA1ahB2cshC4cstrhD1ehE1li001lhF1oi011ohG2zsi022zsi031bi042bsi051xp;1p;3p;2p;4p;7p;8p;Kp;6g000kj1ATg00KZj3oTg00=Pj15Tg00M:j23Tg00MXj22Tg003Hj1DTg00N5j1KTg00NSj1@Tg00O8j2QTg00OUj26Tg003mj1nTg004Kj1gTg00P2j3GTg00QRj19Tg00HGj2>Tg00?1j3FTg00?TR0j2HTg00S2j3VTg00TLj4=Tg00Uhj2<Tg00VDj2TTg00Vdj1STg00X@j3;Tg00Ybj4:Tg00[DR1j1JTg00FEj2CTg00?oj38Tg00[fj1RTg00\Lj4?Tg00\hj2ITg00]Jj1BTg00]lj3PTg00_Pj1LTg00`oj1MTg00aOj1OTg00b4j2UTg00b\j2NTg00c8j3mTg00c\j2lTg002hj1fTg00d=j2eTg00d[j1dTg00e9j1`Tg00edj2_Tg00fGj2]Tg00fjj4\Tg00gUj7[Tg00h9j8^Tg00h]j2ZTg00i?j2aTg00ikj3bTg00jJj4YTg00k<lKcTg00l`j4ETg001Kj1XTg00n;j2WTg000Mj6hTg006Ij4iTg00F_j6jTg00G;j2kTg00AnR2f0R3g00BNR438p=0g00obR5/63p=4%L3#Mp=11<53p=7g010@R6g00Bn#Ap,2chR7f1R8;o3#0%58f2R9#4'3%18R:,29g00DeR;#DR<#KR=%@<#@#@#@#KR>'QR?'6'3R@P1%D<#D#nR<#gRA#ARBP2AG79:%99/>3g00J]R:n10110500021010400RC;F3%0@%0C'HP0%59f3RC#4'3%19R@,2C/6?'3#0P1PBP2AG7C@%9C/>3P:n10110500021010400#0g010^R@p,4FULLRDp,5modelREp,2A'RF3VRGf4RHPCC=P3%5Hf5RI#4'3%1H,2I/6?'3#0P1PBP2f6RJ%1I5G7%9J/>3P:n10110500021010400#0%5Jf7RI#4'3RK%1J,2I/6?RJ;F8%0K%0J'HP0%5If8RJ#4'3#0%1I,2J/6?#0P@PGf9RKPJC=P3%5Kf:RL#4'3#0f;RM%1L'2/6?#0%5MRMf<RL#4RN;F8%0M%0N'HP0%5L#0f=RL#4#0P@PGf>RNPLC=P3%5N#0f@RN#4#0P01683#01<98[R01<831698#0RM[1<C9\M1T83P8n2001000000120000000X86X96RMP0^86^96R0P3P5fBROP8O3%7OPMP0P3fDR0fC#1'2RMP?PJO31<M?P@fERM%10R0,2M%S7RJ3;PMP0C:%A6R0#JRO1CO3P@fFRP%1MRM,2P;;JPPPMC:=8O3P1P0P@fHRMfGRQ#1RR,2M;;JPMPRC:=8O3P1PBP2P1P0%JBP8P6PA%R<R<P3C?,IB%BBn10110500021010200fIR1#9RR/>3P:n10110500021010400#0P@PGfJRSP1C=RT]1]2P8P@%1MRM,21=;1JP1PMC:1I0358OP6PAP<P8C?,>R#0%9SRSP6PAP<P9C?RR;P3A8BSRP@p,1Ap,3nx0p,5LIMITp,4SINVp,4argHp,3FS0p,<SEGS_in_hullp,7HULL_okp,9argH_highp,1EP7p,1RPDPEp,2HCPFp,3HA'fLRFfK#LRE#MRD,2FPFPDPCP9PK%OE%7D1U=>1N5=RD%7>1N5?[RE[%7=RKg00EJR7Am=>8UW3%7?\7^3KP8g01291l5='CPDeO1PEg012_RE#f%AE1e68%d6%`6REg013KRDg013jR=P=g014JRKPEPDP=P=PKP61_65g014j1]6;C\g015QF[R;%B=P;G^1ZEKP3P91C241a39#0dAb658CYb=b?b@X76%73%78[^76P3fP#1PHO2b<b6b>b6bCPIMKcP@PGPFP6PAP<PCC?CE%XFP@PGfMRC%9FRICE1WFLPBP6PAP<PHC?P@PGfNP3CEXEBP3PIP8EhCiP@PGPCPFC=eb:b1W1W2XG0P3O1P@%1PRP,2Q=;QJPQPPC:%B058OA82:4P2P:P2p-0P3g00K=R:P7n0110300020000XD2g00DIP4P3EjP:1kT3b0W1W2n10110100021110000P3PNO2b2bFb4b0b5b0W5W;P8P3O2n2001000000121000000b0W4W0P8P3O2n2001000000121000000b0W1W0P8P3O2n2001000000121000000b0W0WBWAo"). Qed.

Lemma hi_rw_cells : forall a cs, hs_rw_cells ch a cs = true -> rw_cells bsegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffCLX ()) ["Cells"] "h01Hh12Hsh21ah32csp;1p;3p;2p;4p;5g000kj1CTg0161j3BTg00KZj33Tg00_Pj11Tg00`oj12Tg017Tj34Tg00?1j38Tg00?TR0j27Tg00S2j36Tg0197j45Tg01:Sj49Tg01<0j4:Tg01=Hj3ATg00MXj2@Tg01>kj4?Tg01@Cj5<Tg01Alj3=Tg006Ij4>Tg00?oj3;Tg00Anf0R1g00BN3;p=0g010@g00Bn#Cp,2chR2f1R3;B1#0f2R4=323R5g010^R6%13#2744R7;81%05%07'7P0f3R0=324#0%14#29460#0P6p,4FULLp,5modelp,2A'36R4f4R7P0C5P1f5R0=327#0f6R7%10#2546#0P6P4f7R0P7C9P6P4P0%17#2R2C:R5AA073P6P4P01@02C?P6P0P2P1P4D<5=5C>W1W0P3P1O2n2001000000120000000b0W0W3W2o"). Qed.

End Cells.

Definition out_cells (ch : acs) : list cell :=
  file_cells (hs_word ch RSTDOUT 4) 0 0 0 F_STDOUT_WRITE RSTDOUT_BUF 1024 1 (hs_word ch (RSTDOUT + 136) 4) 10
    (hs_blob ch (RSTDOUT + 152) 80).
Definition hs_out_ok (ch : acs) : bool :=
  (hs_rw_cells ch RSTDOUT (out_cells ch) && Z.eqb (Z.land (bv_unsigned (hs_word ch RSTDOUT 4)) 72) 0
   && seg_rw_ok bsegs RSTDOUT_BUF 1024)%bool.

Definition err_wend (ch : acs) : Z := bv_unsigned (hs_word ch (RSTDERR + 32) 8).
Definition err_e (ch : acs) : Z := bv_unsigned (hs_word ch (RSTDERR + 40) 8).
Definition err_cells (ch : acs) : list cell :=
  file_cells (hs_word ch RSTDERR 4) (err_wend ch) (err_e ch) (err_e ch) F_STDIO_WRITE 0x61bb60 0 2
    (hs_word ch (RSTDERR + 136) 4) 0xffffffff (hs_blob ch (RSTDERR + 152) 80).
Definition hs_err_ok (ch : acs) : bool :=
  (hs_rw_cells ch RSTDERR (err_cells ch) && Z.eqb (Z.land (bv_unsigned (hs_word ch RSTDERR 4)) 40) 0
   && (Z.eqb (err_wend ch) 0 || (Z.eqb (err_wend ch) 0x61bb60 && Z.eqb (err_e ch) 0x61bb60)) && Z.ltb (err_e ch) (2 ^ 63))%bool.

Section Stdio.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation RWC := (hi_rw_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').

Lemma hi_blob : forall a (n : nat), seg_rw_ok bsegs a (Z.of_nat n) = true -> exists bs, rw_cells bsegs m a [CB n bs].
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffCLX ()) ["Stdio"] "p'0h02bsh11nh21Hh32H0h42Hbh52Hlh61Sh71Wh81ah92a0h:1eh;1li001xp;1p;3p;5p;4p;2p;6g00`oj11Tg017Tj3QTg00?oj32Tg00S2j3DTg01@Cj5PTg01<0j43Tg00MXj29Tg01>kj4;Tg00?TR0j26Tg003Hj1:Tg003mj1CTg004Kj1BTg000kj1ATg00;5j25Tg002hj1@Tg00ANj34Tg0197j47Tg01BGR1j28Tg01Baj5OTg00<Pj2<Tg01:Sj4JTg00_Pj1HTg001Kj1>Tg00QRj1GTg01DDj1FTg006Ij4=Tg01E`j3ITg01F=j2ETg000Mj6?Tg01F[j2KTg01G;j1LTg01G_j4MTg00l`j4NTg010^R2f2R3f1R4f0R5CNp=0g010@g00EfR6g00An%15R79Q24g00BN32P2P3%14R8P5p,4FULLp,5modelp,2A'3DR9DPP2P9P3P8C3P2P9P31938C;'6P0P2P9f3R8%13R3C3P2P9P81983C;g00De#:#:#:#C#BR3#AR:P2P9f5R;g00BnR<f4R=/55%@<R>34C7X0:'8P5P2P9P;%1=C3P2P9f6R?%1;,9?C;P2P9f7R@P?P5DO1<35R?=26@f8R@=095'6X0:,8:P1P:A26?@f9R@=095'6X0:P2P9f:R115@5=4<>C7X0:,8:P5A26?1f;R?=095'6P01<34=26?f<=094P2P9f>f=R?/55=4<>C7X0:,8:P51<38=26?f?R?=09=P:P2P9fAR=f@R8/55=4<>C7X0:P;P2P9P815?;R0=4<>R<CJP2P9P8%H<#1C3R@%><%G<9098R8%F0%>>P4g00DIC=P:P;A09=5X;:P5%@39I3;1E3;E?P8eC=P6P?P2P9P=P7C3X16P1g01H9,K?%L?E?P@eC=CMW4W5P4P5O2n2001000000121000000W3X0:P4P5O2n2001000000121100000b:W6W7P4P5O2n2001000000121000000b9W2W1W8o"). Qed.

Theorem hi_out : hs_out_ok ch = true -> OUT_repA stdout_init m.
Proof.
  intros H. unfold hs_out_ok in H. apply andb_prop in H as [H Hbuf]. apply andb_prop in H as [Hc Hfl].
  destruct (hi_blob RSTDOUT_BUF 1024 Hbuf) as [bs Hb].
  unfold OUT_repA, stdout_file.
  exists (hs_word ch RSTDOUT 4), (hs_word ch (RSTDOUT + 136) 4), (hs_blob ch (RSTDOUT + 152) 80), bs.
  cbn [so_active so_first so_lbf_nl so_buf stdout_init].
  split; [exact (RWC _ _ Hc)|]. split; [apply Z.eqb_eq; exact Hfl|]. split; [exact Hb|].
  split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. intros _. reflexivity.
Qed.

Theorem hi_err : hs_err_ok ch = true -> ERR_repA m.
Proof.
  intros H. unfold hs_err_ok in H.
  apply andb_prop in H as [H He]. apply andb_prop in H as [H Hw]. apply andb_prop in H as [Hc Hfl].
  unfold ERR_repA, stderr_wfile0.
  exists (hs_word ch RSTDERR 4), (hs_word ch (RSTDERR + 136) 4), (err_e ch), (err_wend ch), (hs_blob ch (RSTDERR + 152) 80).
  split; [exact (RWC _ _ Hc)|]. split; [apply Z.eqb_eq; exact Hfl|].
  split.
  - apply orb_prop in Hw as [Hw|Hw]; [left; apply Z.eqb_eq; exact Hw|].
    apply andb_prop in Hw as [H1 H2]. right. split; apply Z.eqb_eq; assumption.
  - apply Z.ltb_lt in He. unfold err_e in *. pose proof (u64_range (hs_word ch (RSTDERR + 40) 8)). lia.
Qed.

End Stdio.

Definition x_tidE (ch : acs) : expr := match kw_find (kn ch) (ELit 0) (TP_A - 168) 4 with Some v => v | None => ELit 0 end.
Definition hs_tid_ok (ch : acs) : bool :=
  (match kw_find (kn ch) (ELit 0) (TP_A - 168) 4 with Some _ => true | None => false end
   && fact_ok (kn ch) (KRange (x_tidE ch) 1 (2 ^ 31 - 1)) && seg_rw_ok bsegs (TP_A - 168) 4)%bool.
Definition x_atexit (ch : acs) : list cell :=
  [C1 (Z_to_bv 8 0); CB 3 (hs_blob ch 0x61b4a9 3); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 1); CB 4 (hs_blob ch 0x61b4b4 4);
   C8 (Z_to_bv 64 0x61b4c0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0xaec00)].
Definition x_libc (ch : acs) : list cell :=
  [C1 (hs_byte ch 0x61b6e8); C1 (hs_byte ch 0x61b6e9); C1 (hs_byte ch 0x61b6ea); C1 (Z_to_bv 8 0); C4 (hs_word ch 0x61b6ec 4)].
Definition x_stdin (ch : acs) : list cell :=
  [CB 8 (hs_blob ch 0xc3af0 8); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 16 (hs_blob ch 0xc3b08 16); C8 (Z_to_bv 64 0);
   CB 8 (hs_blob ch 0xc3b20 8); C8 (Z_to_bv 64 0); CB 76 (hs_blob ch 0xc3b30 76); C4 (Z_to_bv 64 0xffffffff);
   CB 88 (hs_blob ch 0xc3b80 88)].
Fixpoint hs_gds (ch : acs) (a : Z) (gs : list gdesc) : bool :=
  match gs with
  | [] => true
  | g :: gs' => (hs_cells ch a (gd_cells g) && hs_gds ch (a + 64) gs')%bool
  end.

Definition hs_xenv_ok (ch : acs) : bool :=
  (hs_tid_ok ch
   && (hs_rw_cells ch 0x61b4a8 (x_atexit ch)
       && hs_rw_cells ch TR_LATCH [C1 (Z_to_bv 8 0)] && hs_rw_cells ch IN_CB [C1 (Z_to_bv 8 0)]
       && hs_rw_cells ch ATX_F1 [C8 (hs_word ch ATX_F1 8)] && hs_rw_cells ch ATX_A1 [C8 (hs_word ch ATX_A1 8)])
   && hs_rw_cells ch 0x61b5c8 [C8 (Z_to_bv 64 0x74454)]
   && hs_rw_cells ch 0x61b6c8 [C4 (Z_to_bv 64 0)]
   && hs_rw_cells ch 0x61b6e8 (x_libc ch)
   && hs_rw_cells ch 0x61bb50 [C8 (Z_to_bv 64 0)]
   && hs_rw_cells ch 0xc39f8 [C8 (Z_to_bv 64 0xc3910)]
   && hs_rw_cells ch 0xc3ae8 [C8 (Z_to_bv 64 0xc3a00)]
   && hs_rw_cells ch 0xc3af0 (x_stdin ch) && hs_rw_cells ch 0xc3bd8 [C8 (Z_to_bv 64 0xc3af0)]
   && hs_gds ch 0xc3c10 asan_gds
   && negb (Z.eqb (bv_unsigned (hs_word ch 0xc4d80 8)) 0) && hs_rw_cells ch 0xc4d80 [C8 (hs_word ch 0xc4d80 8)]
   && hs_rw_cells ch 0xc4dd0 [C1 (Z_to_bv 8 0)]
   && hs_rw_cells ch 0x5fab40 [C1 (hs_byte ch 0x5fab40)] && hs_rw_cells ch 0x5fab41 [C1 (hs_byte ch 0x5fab41)]
   && hs_rw_cells ch 0x5fab42 [C1 (hs_byte ch 0x5fab42)])%bool.

Section Xenv.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').
#[local] Notation RWC := (hi_rw_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').
#[local] Notation ROC := (hi_ro_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA').

Lemma hi_gds : forall gs a, hs_gds ch a gs = true -> gds_at m a gs.
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffCLX ()) ["Xenv"] "h01Hh11ah22gsh32H1h42H2h52IHh61gp;1p;3p;2p;4p;Dp;5g000kj1BTg026Fj32Tg00S2j39Tg027dj36Tg002hj1;Tg00ANj37Tg029?j13Tg00KZj35Tg003Hj11Tg00N5j18Tg00MXj24Tg00?1j3:Tg00?TR0j2ATg00TLj4@Tg01=HlD?Tg006Ij4<Tg00@lj5=Tg00?oj3>Tg00Anf0R1g00BN3>p=0g02:\R2#BR3P2g010@R4p,2chR5f1R6721#0p,4FULLR7p,5modelR8p,2A'R939R:f2R;766[]1R<X23%;29251#0g00DIW0X14f3R==72;9251#0f4R>#39556R?g00De#1#1#1#1#1#1#8R@,46=25=RA;:1%0?%0A'AP0f5R0#3955;#014;@=25>#0f6R;=72096:=P1f7R=#3955>#0140@=25=#0g010^P:P;f9#3R0C@14;@R@f856:p,1Ap,3nx0p,5LIMITp,4SINVp,4argHp,3FS0p,<SEGS_in_hullp,7HULL_okp,9argH_highp,1EP5p,1RP7P8p,2HCP9p,3HA'P;P0P6MD?P=P@P1O2C<W4W3P6P1O2n2001000000120000000b0W0X14X5<X23X62P1D=W2o"). Qed.

Lemma clx_u64_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffCLX ()) ["Xenv"] "h01zh12Hzp;2p;1p;3p;6g00Uhj2=Tg003Hj10Tg00N5j12Tg00O8j23Tg00b\j2<Tg00?Tj2:Tg02<8j25Tg00?oj31Tg02<Xj34Tg003mj16Tg00[fj27Tg01M9j28Tg02=;j19Tg000Mj6;Tg010@R0g00obf0R1'=g00De#0R2#2%02#0#0#0#0R2#2'3R3,<1':P0f1R4g02>e'5R5f29101X00A4431A1054e%62R21724'8%94E;W1W0o"). Qed.

Lemma hi_tid : hs_tid_ok ch = true -> exists tid : Z, 1 <= tid < 2 ^ 31 /\ rw_cells bsegs m (TP_A - 168) [C4 (Z_to_bv 64 tid)].
Proof.
  intros H. unfold hs_tid_ok in H. apply andb_prop in H as [H Hs]. apply andb_prop in H as [Hf Hr].
  unfold x_tidE in Hr. destruct (kw_find (kn ch) (ELit 0) (TP_A - 168) 4) as [v|] eqn:Hk; [|discriminate].
  apply kw_find_in in Hk.
  pose proof (APS.fact_ok_sound bsegs E (APS.Mr A argH E ch model FULL) (kn ch) _ (APS.co_know _ _ _ _ _ _ _ _ _ _ _ _ HC) Hr) as Kr.
  cbn [kentry_ok] in Kr.
  exists (bv_unsigned (edenot E v)). split; [lia|].
  pose proof (hk_kword bsegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ 4 v Hk) as X.
  unfold estart in X. cbn [a_base a_off edenot] in X. rewrite clx_u64_lit in X by lia. rewrite !Z.add_0_l in X.
  split; [split; [repeat split|]| exact (proj1 (seg_rw_ok_sound bsegs _ _ Hs m))].
  rewrite Z_to_bv_bv_unsigned. change (cells_bytes [C4 (edenot E v)]) with (le4 (edenot E v) ++ []). rewrite app_nil_r.
  exact (X ltac:(unfold TP_A; lia)).
Qed.

Theorem hi_xenv : hs_xenv_ok ch = true -> XENVA m.
Proof.
  intros H. unfold hs_xenv_ok in H.
  apply andb_prop in H as [H H19].
  apply andb_prop in H as [H H18].
  apply andb_prop in H as [H H17].
  apply andb_prop in H as [H H16].
  apply andb_prop in H as [H H15].
  apply andb_prop in H as [H H14].
  apply andb_prop in H as [H H13].
  apply andb_prop in H as [H H12].
  apply andb_prop in H as [H H11].
  apply andb_prop in H as [H H10].
  apply andb_prop in H as [H H9].
  apply andb_prop in H as [H H8].
  apply andb_prop in H as [H H7].
  apply andb_prop in H as [H H6].
  apply andb_prop in H as [H H5].
  apply andb_prop in H as [H H4].
  rename H into H1.
  apply andb_prop in H4 as [H4 H4g]. apply andb_prop in H4 as [H4 H4f]. apply andb_prop in H4 as [H4 H4i]. apply andb_prop in H4 as [H4 H4l].
  unfold XENVA. split; [| exact (RWC _ _ H4i)].
  unfold XCOREA. split; [exact (hi_tid H1)|].
  split; [exists (Z_to_bv 8 0), (hs_blob ch 0x61b4a9 3), (hs_blob ch 0x61b4b4 4); exists AXP1;
          split; [exact (RWC _ _ H4l)|]; split; [exact (RWC _ _ H4)|]; split; [| reflexivity];
          exists (hs_word ch ATX_F1 8), (hs_word ch ATX_A1 8); split; [exact (RWC _ _ H4f)|]; split; [exact (RWC _ _ H4g)| intros HX; discriminate HX]|].
  unfold XRESTA.
  split; [exact (RWC _ _ H5)|]. split; [exact (RWC _ _ H6)|].
  split; [exists (hs_byte ch 0x61b6e8), (hs_byte ch 0x61b6e9), (hs_byte ch 0x61b6ea), (hs_word ch 0x61b6ec 4); exact (RWC _ _ H7)|].
  split; [exact (RWC _ _ H8)|]. split; [exact (RWC _ _ H9)|]. split; [exact (RWC _ _ H10)|].
  split; [unfold stdin_file; exists (hs_blob ch 0xc3af0 8), (hs_blob ch 0xc3b08 16), (hs_blob ch 0xc3b20 8), (hs_blob ch 0xc3b30 76),
                             (hs_blob ch 0xc3b80 88); exact (RWC _ _ H11)|].
  split; [exact (RWC _ _ H12)|].
  split; [exact (hi_gds _ _ H13)|].
  split; [exists (hs_word ch 0xc4d80 8); split; [apply negb_true_iff in H14; apply Z.eqb_neq in H14; exact H14| exact (RWC _ _ H15)]|].
  split; [exact (RWC _ _ H16)|].
  exists (hs_byte ch 0x5fab40), (hs_byte ch 0x5fab41), (hs_byte ch 0x5fab42).
  split; [exact (RWC _ _ H17)| split; [exact (RWC _ _ H18)| exact (RWC _ _ H19)]].
Qed.

End Xenv.

Definition hs_clx_ok (ch : acs) : bool := (hs_out_ok ch && hs_err_ok ch && hs_xenv_ok ch)%bool.

Section Clx.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs.Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Variable A' : list (Z * Z).
Hypothesis HA' : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true.

#[local] Notation m := (mH FULL model A').

Theorem hi_clx : forall LIB : mem -> Prop, LIB m -> hs_clx_ok ch = true ->
  CLX OUT_repA ERR_repA XENVA LIB stdout_init m.
Proof.
  intros LIB HL H. unfold hs_clx_ok in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  destruct (hi_clx_statics m) as (G & Er & Ss & Tr).
  unfold CLX.
  split; [exact (hi_out A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' H1)|].
  split; [exact (hi_err A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' H2)|].
  split; [exact (hi_xenv A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' H3)|].
  split; [exact HL|]. exact (conj G (conj Er (conj Ss Tr))).
Qed.

End Clx.
