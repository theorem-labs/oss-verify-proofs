                                                  

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_trpro D_trwalk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_D_trdefs () := "C46Stdlib5Lists4List2hdC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List9app_assocC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C47Corelib5Lists7ListDef6repeatK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C47Corelib4Init9Datatypes7nat_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon9zeros_outC46Stdlib5Lists4List6concatI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio9stdout_st01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs>zeros_out_snocC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio8so_firstC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8so_linesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:emit0_nextK47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02I47Corelib4Init9Datatypes4bool00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio9stdout_st00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_trpro?trinit_contractK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_rangesC47Corelib4Init5Logic3notI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs8fp_localc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs5XSUSPI47Corelib4Init5Logic2ex00C45stdpp9bitvector;definitions;bv_unsignedK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addI47Corelib4Init9Datatypes4prod00C46Stdlib5Lists4List2InC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kitArw_cells_agree_nwK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsK47Corelib4Init9Datatypes4prod01C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs5IN_CBK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs8agree_xsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs=XSUSP_of_XENVc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs9XSUSP_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs3CLXK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs8drv_cellC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_clxCclient_static_rangeC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_clxHnot_in_ranges_of_outsideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_clx7LIB_imgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_clx?drv_cell_staticI47Corelib4Init5Logic2or00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit>ro_cells_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit>rw_cells_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit9stk_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_iface9SSP_GUARDC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs7ERRNO_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs7TR_INITC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout<g_read_stageC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:D_libiface6LIB_FPC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchK46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_clxIoutside_of_not_in_ranges'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit>agree_of_munchc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs:CLX_xagreeK46Stdlib9micromega5Tauto8GFormula03I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs:agree_ximgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_trpro7tr_xenvc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs@agree_xs_of_ximgc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs>XSUSP_set_XENVc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs=XENV_of_XSUSPc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs9XSUSP_locC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs4TCTXC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:main_frameC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_trpro8tr_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sp0C56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_livec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs7tr_liveC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7eqb_neqC46Stdlib5Lists4List9in_or_appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_framesC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs8TR_EMPTYC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:USTACK_TOPC46Stdlib5Lists4List9in_app_orC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C46Stdlib6ZArith6Zorder9Zle_0_natK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C47Corelib4Init5Logic7f_equalK46Stdlib9micromega=RingMicromega3Op201K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit9agree_subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface<af_sp0_rangeC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_rlkit@main_frame_agreec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs>tr_frame_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit>bytes_at_agreeI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_rlkitCmain_frame_agree_nwc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefsAtr_frame_agree_nwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface4PMfdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs5TLOOPC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trwalk;tr_loop_topC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs8asta_evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7aclientC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface@in_fframe_shadowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8af_frameC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_donec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefsCagree_ximg_of_munchc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs8CLX_suspC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs=TCTX_in_ownedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=af_live_rangeK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega5Tauto8GFormula06c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8D_trdefs:TCTX_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS<cps_realizesC47Corelib5Lists7ListDef3mapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon;harness_msgI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8entry_stC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:D_libiface9FUZZ_COSTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:D_libiface9FUZZ_LEAKI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:D_libiface6e_fuzzK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs4fds0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs4TP_AC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs8TR_LATCHK47Corelib4Init9Datatypes:comparison02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition tr_live (plen owned buf cap : Z) : list (Z * Z) := (if plen =? 0 then [] else [(owned, plen)]) ++ [(buf, cap)].

Lemma zeros_out_snoc : forall k, zeros_out k ++ [48; 10] = zeros_out (S k).
Proof.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) [] "h01kh11lh22IHp;1p;3p;2p;6p;4p-1R0p10000p4p710p8P0g000GR0p4p710p8g000dR1p4p710R2g001BR3p4p710R4p8P2g001^R2p4p710R5p8p1002<p4p7210R6P4p8P6P5p8g002hj1BTg003Hj1:Tg003mj13Tg004Rj18Tg0050j1ATg005Pj37Tg0060j32Tg006Oj14Tg006nj35Tg007Hj26TP2j6;TP1j4@TP3j6?Tg007bj4=Tg008Cj19Tg009cj2<TP0j3>Tg00:>R0f0R3'<p=1f1R1=>03p=0g00:\R2%B0R5g00;;R6#:#3#3#3#3#8%36#:#3#8%A0570570R6=253#1/06%43R49256#135R7X02g00;`#49256#1,65P5A2561#1R8/06R9,06f2#49256#1,06R:9553X15P5%419256#1R11063=55:X151061,65P9P3E;1068/06P0P6P8P6C@E?X27X02P3C=%93/06%94555eW0o"). Qed.

Lemma emit0_next_lines : forall j, emit0_next (so_lines j) = so_lines (S j).
Proof.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) [] "h01jp;1p;3p;2p;8p;4g008Cj14Tg003Hj1;Tg003mj10Tg004Rj15Tg0050j1GTg005Pj31Tg000Gj39Tg00<?j3:j28j1=j4ATg002hj1@Tg0060j3?Tg009cj2>Tg007Hj2<Tg00=aj1FTg00?Fj83Tg00?cj1ETg00ABj1DTg006Oj1CTg006nj37Tg00B_j16Tg00D>j1BTg00E_R0f0R1g00F?R2P2CAp=2g00:\g00F_R3g00G?R4g00:>R5%41R6g00;;R7#;#0#0#0#0#5R8%07#;#0#5R7%G5515515R939R:=:02%@5R;??91,>591579158R8=:02P2P2P3P4\3R7180:1808P2P2P;P7\3R7%=0R0P0P:P8P7\;/<0%F1G31<32R2G3P2G3P3P4%26R6#Eg00;`#4#2%D6=959#2n0100000020000%C1R9#4#2574e%61#B%69574eW0o"). Qed.

Section XSusp.
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).

Definition XSUSP (m : mem) : Prop :=
  exists (m0 : mem) (v : byte), XENV m0 /\ agree_on (fun x => in_ranges XENV_FP x /\ x <> IN_CB) m0 m /\ rw_cells bsegs m IN_CB [C1 v].

Hypothesis XTR : tr_xenv XENV XENV_FP.

Lemma XSUSP_loc : fp_local XENV_FP XSUSP.
Proof using XTR.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["XSusp"] "p'0h01Hh11ah21vh31xi001xh42hih51mh62loh72m0h82Hah94__x1h:4__x2h;4__x3h<4__x4h=2m'h>2AGh?3AG'h@3Ha0hA3HinhB3HlhhC2HnhD2IChE4INFPhF2X0hG2_HhH3_H0hI3_H1hJ7__arithhK4__ffhL8__varmaphM5__withN1nhO1ohP1thQ1yp;2p;1p;3p;4p;6p;<p;7p;Bp;8g00Haj2}Tg003mj1@Tg00JFj1WTg00Jdj1QTg00KGj1|Tg00Kij2rTg0050j1STg00LOj25Tg00Moj1BTg00NHR0j21Tg00Ncj32Tg00P?j2xTg00Q\R1j1ETg00S8R2j2CTg00SRj24Tg006nj36Tg00T<j4HTg001^j6fTg00TWj1cTg00V7R3j1LTg00VWR4j2?Tg00W4j2_Tg00WTj3;Tg00Wkj2<Tg00XGR5j29Tg006Oj1FTg004Rj1^Tg00Xcj1PTg007Hj2>Tg00YAj4\Tg00Ydl<{Tg00ZIj6zTg00[2j4yTg00[Yj2DTg00\Bj3ITg00\kj2YTg005Pj3KTg002hj1vTg00]Wj2VTg00^5j1qTg00^Sj4UTg00_1j1pTg00_Oj1oTg00`:j2GTg00`]j2lTg00a@j3kTg00acj1iTg003Hj1hTg00bEj2jTg00bgj2gTg00cSj3mTg00d2j4nTg00ddj4JTg00e>j7eTg00fcj1dTg00h?j4sTg00i\j4tTg00j<l<uTg00jalBbTg00kGj4XTg00l2j7wTg00lVj7aTg00m:j8`Tg00m^R6f1R7#df0R83Kp=7g00o:R9P7g010VR:P8Csp=0g00:>R;?68:p=Af2R<1178'1p=3f3R=?2<7/18p=R1<=<1978'1p=8P;P;P7P8Ctp=:1978,1<p=]g00:\R>P;P;P;P3P3f5R3f4R?P=P<P7P8M<up=[P;P;P;P;P;P;P4f7R@f6RAP3P4P?P:P:P=P<P7P8MBbp=ZP;P7g0120P8CXp=OP7g012WR4g0136RBPBg013VRCP8g0146Fwp==P;P7g014VP8CXp=MP<P4PBPBPCP7P8Fap=NP=P4PBPBPCP<P7P8G`p=Tp,3XTRp,4XENVR4p,7XENV_FPRD'}REg00;;RF#@RG#@RH#@RI#@#@#@#WRJ#QRK%WIRI#QRL#|RM[RNP4P8O1g015=RO,rI%S6R6'7RI,07[]5RPP4P7O1RQ15D8%A8#B'1X3;RR?2<710<IP4P=O1[[[^=N^5NRI15D:RS'1RT'1RU'1P0PEPU1xD1R1P8P0PPPTP1P8P0PIPSP1P8PM^3K%E7P2PNA2R7?1786RV,0?53QX2L,CLX7N14J8RW,5DRXP?P7O1P3P7O156M[^1K%E=[P8A2R7A10AV53QX2L,CLP2PLP4P<O1A2R<@10@V33X2Lf8RYP7O1f9RZP7O156M\X^1K%E@[P8P4P?O1A2R?Z10ZV33P0P4P3O1PRP3f:R[1776,0[CRf<R\P7O1f=R]P7O156M\X^1Kf;R^#E[P8P4P@O1PRPYP]17?6,0]CRP0f>R_92RZ1736,0_f@R`P7O1fARaP7O156M\X^1Kf?Rb#E[P8A2R^`17Y6,0afCR`P7O1fDRcP7O156M\X^1KPNA2R7c10cV53QX2L,CLX7NP_PLP4PbO1A2Rb`10`V33X2LP[P4P_O1fBR492R_RR17[6RV,04RQ'1PAPRPQ%AW#B,1XP014J7RX,5D%AX#BfERXP<O1PaP<O156MP814J=,5D14J?#A#BPMfIP3O1PXPAO196M8XOMPYP314J3RM,5D%AM#BP7P8CHO2fHP3O1PAP3P7O2EfWCW8P7P8O2n2001000000120000000W0X1KPReP9P`P4P:PVP7P:PWPW17^6#c#L,?:R6C8P<P7P2P;1_;;RW1:78;;DRV1<7:19:8R933X4;,C;RRX6;14J<,5DfFP2P;1:<8=;WD1<<:;39X4;14JA,5DP81:?8=;WD1<?:;39P01:37=;WDP3P:P:P7C814J[,5DP81:@==;WDPYP:P:P?C8P;14JbRb,<719b853VX4;,C;X6;PZP;1:[8=;WD14J_R_,<[19_833X4;P31:Z3=;WDPZ14J]R]P]P3C8P71<:]R3g00;`RJ#FRZ#LRW,?:RD,9]R_'1%^FR[,?:9]3]RVP3P_P3P8X3;R_P[O1RY,?:R0,9]%P3P;P;P5P_P51978#PXQ;X3;P]P]1>;]PDP0P_P_P_P;P;g015[1?78C\,>;X5;XN;1>;:PWPYP_P_%L8,>;X3>PZP[1>;[E[GZM<{EzP\CyPVg016?RV%FZR\#FR>#F,D;1D;\1D;JRJ5I;5I;g016kR\'Y1D;>1D;Z=I;J5I;/Y\%SV5KV3K%vVP;P;1V;?P<%q;CUP71V;=CU%p;%o;RV1G;HRH1G;GRG'O,=V1l;[9k;H,MG,=V5NV%iBRBPV1G;FR\/OH,=V%hF,G;RF,MH,=V5NVPB1O\G,=V1MGF,=V5NVCTCT1jVCP8P<g00F_RVg00E_RC'>1g8<=6VCdAm;O7CnbKbLbMX9;X:;X;;X<;P=P7P71?=[C8P7P?P?P=C8P<P=P=P?C8[[^9;^:;^;;^<;P8P:P@PbP^P7P<O6bJb@CHCJCJWBWAP7P8O2n2001000000121000000W0X4;P7P8O2n2001000000121100000X0RX6;P7P8O2n2001000000121100000O2W8X1KP:P8P8P6C8X3;?2`4eFeCHCHCJCJW?WDW>P7P8O2n2001000000121000000W0WFP7P8O2n2001000000121000000W0X2LP7P8O2n2001000000121100000W0X7NP7P8O2n2001000000121100000W0W=X5NP1eXESXIIP7P8O2n2001000000121000000X0TXHPP7P8O2n2001000000121000000X0UXGEP7P8O2n2001000000121000000bPo"). Qed.

Lemma XSUSP_of_XENV : forall m, XENV m -> XSUSP m.
Proof using XTR.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["XSusp"] "h01mh11Hh22_Hh31vh44INCBh51Xh63_H0h73_H1h81ah92m'h:2m0h;1th<1xp;2p;1p;3p;4g00Haj2ETg003mj11Tg00JFj17Tg00Jdj15Tg00KGj1DTg00Kij2BTg00fcj1<Tg0050j1=Tg005Pj36Tg00LOj24Tg006nj38Tg00Moj19Tg00NHR0j20Tg00Ncj33Tg00Q\j1CTg00S8j2ATg00SRj2@Tg007Hj2?Tg00T<j4:Tg00ddj4;Tg00h?j4>Tg00o:f1R1g010VR2f0R3C>p=2p,3XTRp,4XENVR4p,7XENV_FPR5'ER6g00;;#1#1#1R7#1#1#1#7R8#5R9%77R7#5R:#DR;[R<P4P3O1R=g00m^R>g015=,B7R7#<%=>R?36R@,21RA[]0RBP4P1O1RCg00:>RD1453A8D32#9'0W<REf2RF;3112F@P4f3R@O1[[[^9<^0<RG1452RH'0RI'0RJ'0P0P6PJ%C1\=^0<RKP3P0PBPIPKP3P0PGPHPKP3P<A3E1@%<3=6>?R?,2@'0,0CX3:,A:X:<P1P:P4PFO1A3EFF12F?'0'0X3:P7PCA3E11RE/0AP3PEPA1@83R8,45A8D82#9'0P@P1O1,?;W2X89PEef7P1P3O2C:C:C;C;X5=X0<X7HX6GP1P3O2n2001000000121000000X1IX4BP1P3O2n2001000000121000000X1JX26P1P3O2n2001000000121000000b;o"). Qed.

Definition agree_xs (m m' : mem) : Prop := agree_on (fun x => in_ranges XENV_FP x /\ x <> IN_CB) m m'.

Lemma XSUSP_set : forall m m' v', XSUSP m -> agree_xs m m' -> rw_cells bsegs m' IN_CB [C1 v'] -> XSUSP m'.
Proof.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["XSusp"] "p'0h01vh11Hh22m0h32AGh43AG'h52Hah62ICh73IC'h82X0h91ah:1mh;2m'h<1oh=2v'h>1xi001xp;1p;2p;3p;6p;4g003mj14Tg00JFj1ATg00Jdj1<Tg00KGj1DTg00Q\j16Tg00LOj2BTg006nj38Tg00Moj1>Tg00NHR0j21Tg0050j1ETg00S8R1j29Tg017Wj25Tg00Ncj37Tg00SRj2GTg001^j6FTg00T<j4?Tg00ddj4:Tg00fcj1;Tg005Pj3=Tg00h?j4@Tg00m^R2f1R3#;f0R43=p=Cg00o:R5P3g010VR6P4C@p=3f3R7f2R8;73/14p=2P5P8P6%;3==24C@p=0g00;;#4#4#4R5#4#4#4#AR9#<R:%A5#<R5#DR;[R<%68P1P<p,4XENVR=P3O1R>g00:>R?p,7XENV_FPR@/B4A8?46#>'1W>RAP3f5RB%E2R2,C4RC,3BC2'1X05,95X2<f4RD/57A0D72%6B[[P4PAP3f7RE13ECC2,1>X05,95P1P5P=P8O1PAP8f8R1131CC2'1X05151EA01E2f9RF#6[[P4P=PDO1PAPDf:RG13GCC2'1P0P=PBO1PAPBf;RGA0G32C2f<RH/5GA0HG2f=#6[[P4P=PEO1PAP1f>RHA0HD2C2P0f?R097AFA00B2f@RF/50A0F02fARH#6[[P4A7AGHfBRH?012fCR1/5HA01H2P<PAP3fFRG13GCC2,1>X05,95X2<P0P5P=PFO1PAPFfERF13FCC2'1X05P1P=P0O1fDR=97A0R0A0=12R='1PEP0P=1G94R9,B@A8?96#>'1P;fGP3O1PHP8O198;4X<;PBP3P4O2PGP3O1P7P3P4O2EFW5X9:P0eP4C?C?C:C:W7W4W6W3P3P4O2n2001000000121000000W1W8P3P4O2n2001000000121000000W1X05P3P4O2n2001000000121100000W1X2<P3P4O2n2001000000121100000W1X=5X;<W:o"). Qed.

Lemma XSUSP_set_XENV : forall m m' v', XENV m -> agree_xs m m' -> rw_cells bsegs m' IN_CB [C1 v'] -> XSUSP m'.
Proof using XTR.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["XSusp"] "h03AG'h13IC'h21Xh31mh42m'h52v'p;1p;2p;3p;4p;6g003mj10Tg00JFj12Tg00Jdj11Tg00KGj13Tg017Wj2:Tg00fcj19Tg0050j18Tg005Pj34Tg00h?j45Tg0196j26Tg01:Zj67Tg00;;#0#0#0R0#0#0#0#2#1%20#1R0#3[R1p,4XENVf2R2O1f3R3/:2g00o:P3g010Vg00m^R4%92%8434C5f5R4f4P31642f1f0E7W1W0W2X50X41W3o"). Qed.

Lemma XENV_of_XSUSP : forall m m', XSUSP m -> agree_xs m m' -> rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 0)] -> XENV m'.
Proof using XTR.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["XSusp"] "p'0h01Hh11mh21vh32m'h42m0h52AGh63AG'h72Hah82ICh93IC'h:3RESh;2X0h<2_Hh=3_H0h>3_H1h?1ah@1ohA1thB1xi001xp;2p;1p;3p;6p;4g00Haj2ETg003mj16Tg00JFj1;Tg00Jdj19Tg00KGj1DTg00Kij2@Tg00fcj15Tg0050j1=Tg00LOj27Tg006nj38Tg00Moj1:Tg00NHR0j20Tg00Ncj32Tg00Q\j1CTg017Wj24Tg00S8R1j2<Tg00SRj2?Tg001^j6>Tg005Pj3ATg00h?j4BTg00m^R2f1R3f0R43Ap=3g00o:P3g010VR5P4CBp=1p,3XTRp,4XENVR6p,7XENV_FPR7'ER8g00;;#6#6#6R9#6#6#6#;R:#9R;%;9R9#9R<#DR=[R>P6P4O1g015=,@9#5%=2R2'3R9,13[]1R?P6P3O1R@g00:>RA1774A8A45#:'0WBRBf2RC;2311C9P6f3RDO1[RE[[^3>^1>RF1775RG'0RH'0RI'0P0P8PI%C3RJ14C3PE[[^3>^1>REP4P0P?PHPEP4P0PFPGPEP4P1P>f4RE92B3%54/32RK,1E'0,0@X2<,<<X4>14DC11D9P6PEO1RL[[P4f6RM92B311MK'0,0@X2<,<<P1P<P6PCO1f7R192BC111K'0'0X2<141M1119P6f8RMO1[[P4f9R@92BE11@K'0,0LP0P6f5RLO1f:RK92BL%53/32,1K'0f;RN/4K11N9P6f<O1[[P4P6P1O1f=RK92BM%5E/32,1K'0P0f>R092B@%5L/32,10f?R@/4011@9P6f@R6O1[[P4A2BN6fAR6%5M/32'1fBR2/461129fFR9P@fCR6P11?:4R:,77A8A:5#:'0P=P9P3O1P2PCO198=4X@=PLP3P4O2fEP3O1PDP3P4O2E>W7X?;A2B@6eP4O5W9W6W8W5P3P4O2n2001000000120000000W0W;P3P4O2n2001000000121000000W0X2<P3P4O2n2001000000121100000W0X4>P3P4O2n2001000000121100000X0JX3>X1>X>GX:FP3P4O2n2001000000121000000X0HX=?P3P4O2n2001000000121000000X0IX<8P3P4O2n2001000000121000000bAo"). Qed.

Lemma XSUSP_incb : forall m, XSUSP m -> exists v, rw_cells bsegs m IN_CB [C1 v].
Proof.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["XSusp"] "p'0h01vh11Hh22m0h32ICh42_Hh53_H0h61mh71xi001xp;1p;2p;3p;4g003mj14Tg00JFj18Tg00Jdj17Tg00KGj1:Tg00Q\j1@Tg00LOj2>Tg006nj3<Tg00Moj1;Tg00NHR0j21Tg00Ncj32Tg00fcj15Tg0050j19Tg005Pj36Tg00S8R1j23Tg00ddj4?Tg00h?j4=Tg00o:f1R2g010VR3f0R4C=p=0g00;;#4#4#4R5#4#4#4#8#7%85#7R5#:[R6%@4P1P6p,4XENVR7P2O1R8g00:>R9p,7XENV_FP/>4A<943#;'1W7R9f3R3722g00m^R:%54%9:R;36R<,03R3'1'1X05,35X26P3X05,35P4f5R39292103<'1,18X05,35P1P5P7f2R1O1f6R89291108<'1'1X05f7R8/0<X05,35P4P7f4R1O1f8R=929110=<'1'1P0P7P3O1f9R>9293%52=6:;,0>'1f;R?/0<X05,35P4P7P8O1f<R8929=%51=6:;,08'1P0f=R0929>%53=6:;,00f?R0/0<X05,35P4A29?0f@%5==6:;'0P5fB/0<X05P>P4C?W3W5P2P4O2n2001000000120000000W1W4P2P4O2n2001000000120000000W1X05P2P4O2n2001000000121100000W1X26P2P4O2n2001000000121100000W1W6o"). Qed.
End XSusp.

Section ClxX.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Lemma CLX_xagree : forall (XE XE' : mem -> Prop) so m m',
  CLX OUT_rep ERR_rep XE LIB so m ->
  agree_on (fun x => 0x10000 <= x < SEGTOP_A /\ ~ in_ranges XENV_FP x) m m' -> wmono bsegs m m' -> XE' m' ->
  CLX OUT_rep ERR_rep XE' LIB so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["ClxX"] "p'0h01vh11gh21xi001xh31Hh44__x1h54__x2h62Hxh71ah87__arithh94__ffh:8__varmaph;5__with<2Hah=3Hx0h>1Ph?1mh@4ADRVhA2AGhB3AIOhC4ALIBhD2ERhE2H1hF2H2hG2H3hH2H4hI2HPhJ2LThK2RShL2SGhM2WMhN2X'hO2XEhP3XE'hQ1lhR2m'hS1nhT2sohU1yp&0p;1p;6p;2p;3p;4p;7p;8p;<p;Bg003mj1BTg00JFj1lTg00Jdj1iTg00KGk10?Tg01<:j69Tg01=Rj1_Tg0050j1kTg00S8R0j22Tg01>nj1TTg004Rj1RTg00VWR1j2<Tg00fcj1fTg00Wkj27Tg00LOj2NTg00Moj1MTg00NHR2j20Tg00Ncj36Tg00SRj2aTg01@Jj1pTg01Anj1YTg01CKj2XTg01Dhj3Wk40=Tg01ECj2VTg01Fjj3UTg01GEj4hTg00T<j4;Tg006nj3STg01I1j2rTg01JLk20>Tg00TWj1gTg00V7R3j1ATg01Koj2qTg006Oj1@Tg00XGR4j2>Tg00Xcj1PTg00YAk40<Tg007Hj2GTg00ZIj6`Tg00[2j4eTg002hk108Tg00]Wk206Tg00^5k105Tg00^Sk404Tg00_1k103Tg00_Ok102Tg00`:j2oTg00kGj4mTg00`]j2OTg00a@j3ITg00acj1~Tg00bEj2}Tg00bgj2|Tg00cSj3{Tg00d2j4zTg01LIj3[Tg01Lcj3CTg01M=j7yTg00ddj4\Tg01N_j8nTg01PAj8wTg005Pk301Tg01Q^j4vTg00h?j4jTg01S;j4^Tg01TTj3uTg00j<m<07Tg00jalBdTg00Ydl<tTg00l2k709Tg00lVk70:Tg00m:j8sTf0R5#B#Bp=Eg00m^R6f1R7<015p==g00o:R8P7g01UoR9P5Cvp=5P8P7g01WNR:P5Cjp=3P8P7g01XjR;P5Cjp=1f5R<f4R='2P8f3R>g01ZFR?f2R@C^1275'0'0p=:1075,0@p=?1>75,0@p=KAu875p=812@7/05p=QP8P>P?P@C^1275'0p=ZP8P7P?P5C^p=]1<75,>@,0>p=4g00:>RA/G5p=Dg00:\RBPAPAPAP3P3P<P=P>P@P7P5N<07p=bPAPAPAPAPAPAP1f7R3f6RCP<P1P=P9P9P>P@P7P5MBdp>0;PAPAP4P3P4PCP<P=P>P@P7P5M<tp=cP7g012WR4g0136RDPDg013VREP5g0146K09p=FPAP7g014VP5Cmp=HP@P4PDPDPEP7P5K0:p=LP>P4PDPDPEP@P7P5Gsp=JPAPAPAPAPAPAP1P3PCP<P1P=P:P:P>P@P7P5MBdp=xPAPAPAPAPAPAP1P3PCP<P1P=P;P;P>P@P7P5MBdp>00g00;;R1#BR4#BRF#BRG#B#ERH#lRI#iRJ%lG#iRK$0?RL[RMp-0RN[ROg00G?p,7OUT_repRPp,7ERR_repRQP=p,3LIBRRP@P7E9P2PPP>P@O2PQP@O1P<P@O1PRP@O1%_5%k6R6'=RS,5>X1J,2JPJ%T5/=6RT,3>X0JP@%EH#E#E#E#E#RRH,<?RUPK%f5/=6RV,1>X0KE:3?3?17H5g01[gRW7K5p,7XENV_FPRX/N5#M'0X2ARY?6>@18=>P3P=O1PPPQf8RZPRP3P<E9[[[P5PPP<P=O2PQP<O1PZP<O1PRP<O115CSX1J,2JPJ13CTX0JP<PUPK11CVX0KE:3?3?P2PQPCO1f9R[PCO1PRPCO1153SX1JPJ133TX0JPCPUPK113VX0KE:5QJ3?A6Y3C18Z3f;R\PZO1PPPQf<R]PRP\P[E9[[[P5PQPZO1P]P[O1PRP[O1f:R^/5SX1JPJ13^TX0JP[PUPK11^VX0KE:5QJ3?P2f=R[P^O1PRP^O115\SX1J,2JPJ13\TX0JP^PUPK11\VX0KE:3?A6Y\^18]\f?R^P]O1R]PPPQf@R_PRP^P[E9[[[P5PRP[O1f>R`/5SX1J,2JPJ13`TX0JP[PUPK11`VX0KE:3?P2PRP`O115^SX1JPJ13^TX0JP`PUPK11^VX0KE:5QJA6Y^`18_^fCR`P_O1PPPQfDR[PRP`fARaE9[[[P5PRP_O1fBRb/5SX1JPJ13bTX0JPaPUPK11bVX0KE:5QJP215`SX1J,2JPJ13`TX0JPbPUPK11`VX0KE:A6Y`b18[`fGR`P[O1PPPQfHR[PRP`fERbE9[[[P515bSX1J,2JP0PJfFRb/5SX1JPJ13`TX0JPbPUPK11`VX0KE:A6Y`b18[`fKRbP[O1PPPQfLRcPRPbfIRdE9[[[[P515[SPJfJRe/3TX0JPdPUPK11eVX0KE:P213bTX0J,2JPePUPK11bVX0KCZA6Ybe18cbfORbPcO1PPPQfPRcPRPbfMReE9[[[P513eTX0J,2JP0PJfNRe/3TX0JPePUPK11bVX0KCZA6Ybe18cbfSRePcO1PPPQfTRfPRPefQRgE9[[[[P513cTPgPUPKfRRg/1VX0KCZP21]gU11eVX0K,2KA6Yeg18fefWRePfO1PPPQfXRgPRPefUE9[[[P51]fUfVRf/1VX0K,2KP0PK11eVX0KA6Yef18gef[RfPgO1PPPQf\PRPffYRgE9[[[P511gVfZR0=6Yg18f0f^R0PfO1p,5IO_FPRg1aI5RY'NR2P=P71aI7Rc,7H?KcWRW1NXcRX#MRh%pcRi%Yc#MRjg01]FRk/Xc'0p,6IO_imgPcP5O23W,VcPg1aI@RI1XgIRg1XkIRl%YI#MRm10glRn%pI10mnp,8XENV_imgPIP5O23URo3URp3WP7ChX6XPheC;O2W<X7JP0P7O1f_R0P7O1Rq5SL\2^7J1NkYR2P<P7PWPh1rc59Wij,VcPkPIAUglpP7ChX6XPheC;O2W<X7Jf`RpP7O19SLq\2^7JPN\ARNP7P5O1%Y7R2[^2ARqP@PYO1PZP7PWPhP@PcP5O2-0>c,VcPmPnPoP>PIP7O2H0=X6XPheC;O2W<X7JfaRh=67pRXeWIW>PX\q^>NPPPhP0O2PQP0O1RQfbP0O1RPPRP0O1RR15pSX1JRS,2JRN13pTX0JRT,2JRq1]0URX11pVX0KRV,2KRI'0Ro'0Rn'0Rm'0Rc'0RW'0p,7OUT_locPhPpP0PfP@O5PQPWp,7ERR_locPpP0PeP@O4PPPcP>PRPmp,7LIB_locPpP0PbP7O4PNPnPJPSP[P8PpP0P9%_[/=6P`P51795P5P9%_d/=6#g#AC4RdX2A17:7R`P7P:%RFRFC4R[1797RSP7P9%RGRGC4Rn17?7?K7URN17;7RbP7P;%R1RmC4RR'qRc'qRPg00;`#@Re#@#@#@RW#@#@#@#@RQ#ARf,<9Rh,>7RY,0SPnPSPYPSP5X2ARYPGO1RL,<9Rl,>7%PSPY1>75#PXUAX2ARSP7P7%D7RgPhPlPYPYPYPAPAg015[1<75H0<#DX?AXSARl1GA9PfPLPYPY%A5#DX2BRBPQPG%DGEbL0;GcE`P5CePng016?RQ#kRL&08QRQPA206A@P7&05AH04Rf&03ARh&02ARkPA1oA1R1g01201oA4R4Cm,FkRj1OAG9IA1,H4,Fk5LkRi%~DRDPiCJ1}kEREP5P@g00F_Rig00E_R<'G1|5@=Si<dg015=={A7CzR<b9b:b;X4AX5A1757RiP7P5PGC4177@RrP@P7PGC4[^4A^5AP5P>P9P7O3b8b=9[nc3CP2eX6dX2AO2FyC\PqPoPJPTP_P8PpP0P:%T_/=6P^P517:5P5P:%Ta/=6#g#AC4RaX2A%AWR^,<:R_,>7RT,0`P[P`PTP`PYPFO1RT,<:Ro,>7%P`PYPSP7P7PgP_PoPYPYPYPl1GA:P^PTPYPYPBPWPF%DFEbGxGcE`P5CeP[PLPQPfPhPk1OAF9IA1,H4,Fk9LkjRWPDPWCJPEP<b9b:b;X4AX5APiP7P5PFC4PrP@P7PFC4[^4A^5AP5P>P:P7O3b8b=9[[PP2eX6aX2AO2P=GnC\PXPIP8PpP0P?PUP\P517?5?K5URUX2APLPQPfPhPk1OAH9IA1,H4,Fk9LkjR\PDP\CJPEP<b9b:b;X4AX5APiP7P5PHC4PrP@P7PHC4[^4A^5AP5P@P?P7O3b89[NR9Cnc9C[PP2eX6UX2AO2P=GwPKPVP3P8PpP0P;%f3/=6PCP517;5P5P;%fZ/=6#g#AC4R6X2A%AeRZ,<;RC,>7R3,0bPRPbP3PbPYPmO1R3,<;R0,>7%PbPYPSP7P7PgPCP0PYPYPYPl1GA;PZP3PYPYPBPePm%DmEbL00GcE`P5CePRPLPQPfPhPk1OAm9IA1,H4,Fk9LkjRjPDPjCJPEP<b9b:b;X4AX5APiP7P5PmC4PrP@P7PmC4[^4A^5AP5P>P;P7O3b8b=9CNR9Cnc9C[PP2eX66X2AO2P=GnC\C;C;C;C;C;C;C;b@bCbBWNWMWAWJXQKP7P5O2n2001000000121100000W3WKP7P5O2n2001000000121000000W3WDX0JP7P5O2n2001000000121100000W3P7P5O2n2001000000121000000W3WLX1JP7P5O2n2001000000121100000W3P7P5O2n2001000000121000000W3WHP7P5O2n2001000000121000000W3XG]P7P5O2n2001000000121000000W3WFP7P5O2n2001000000121000000W3WEP7P5O2n2001000000121000000W3XRMX?MWTXPOWOo"). Qed.

Lemma CLX_xcall : forall so m m' lo hi,
  CLX OUT_rep ERR_rep XENV LIB so m -> munch ((lo, hi) :: XENV_FP) m m' -> wmono bsegs m m' -> SEGTOP_A <= lo -> XENV m' ->
  CLX OUT_rep ERR_rep XENV LIB so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["ClxX"] "h04__p1h14__p2h24__x1h34__x2h44__x3h51xh61Hh72H0h82Hnh92Hxh:2LOh;2MUh<2WMh=2X'h>7__arithh?4__ffh@8__varmaphA5__withB2hihC2lohD1mhE2m'hF2sop;1p;6p;2p;3p;4p;9p;7p;8g003mj14Tg00JFj1ATg00Jdj1>Tg00KGj1cTg01<:j6WTg00W4j2UTg005Pj35Tg01^ej3JTg01TTj3HTg00Wkj20Tg004Rj1FTg00XGj23Tg00NHR0j21Tg00LOj2=Tg00Moj17Tg01CKj2<Tg006Oj1ETg00[Yj2;Tg00\Bj3CTg00\kj2TTg0050j1OTg002hj1NTg00]Wj2MTg00^5j1LTg00^Sj4?Tg00_1j1KTg00_Oj1ITg00`:j29Tg00kGj48Tg00acj1GTg01`@j6PTg00bEj2QTg007Hj2RTg00bgj2STg006nj3bTg00cSj3aTg00d2j4`Tg01`dj3]Tg00T<j4\Tg01bQj6YTg01d3l9XTg00i\j4ZTg01eTj6[Tg00l2j7VTg00lVj7^Tg00m:j8_Tf0R1#4#4p=2g00:>R2P2f1R3P1CZp=6P3g012WR4g0136R5P5g013VR6P1E[p=@P3P4P5P5P6P1g0146FVp=:f2R7P4P5P5P6P3P1F^p=Df3R8P4P5P5P6P7P3P1G_p=Bg00G?g00;;R9#4R:#4R;#4R<#4#2R=#A#>%A<#>#c[R<p,7OUT_repp,7ERR_repp,4XENVR>p,3LIBf4R?P8EW1U22R@1673p,7XENV_FPRA35?J?8g00o:f5RB;H?g01[gRC/0?P>f6RDO1P>P>f9R>f8REf7RFP?16DB=5@APEPF%2=#2#2#2#2#FR=/01131C'11=A1#7'1RFX52P8P010=3133C'11=A3#716>E=5@A/<7P110=8138C'11=A?#7f<R?/0Bf;R>,3B'1#71<ABp-0R0g016?RGg00;`RH#ERI#E,;21;2I1;2H5C25C2g016k'T%OG35%NGP2P21M28P7%L2RGC?P3PGC?%K2%I2RG1@GBP2192:R:g014V192;R;C8,:G5DG%G5RHPGP2P;g0120R;1929R9C8,:GPHPGP4P5P5P6P2P9P;P:C8,:G1@GD5DGEPCBCB1QG6P1P7g00F_RGg00E_R6'R1S17=bG6dg015==a23C`b?b@bAX22X32X42X00W11337,1810831078/1Dg01f8[[[^22^32^42^00^10P113D?10=DPCPDf=P7PEO7b>A]AB1C\16?>=5@A/<BeW8W9P3P1O2n2001000000121000000X7FX52EYP7P1M9XW=W:W<W;W6XB2XC2XE<WDWFo"). Qed.

Definition agree_ximg (m m' : mem) : Prop := agree_on (fun x => 0x10000 <= x < SEGTOP_A /\ x <> IN_CB) m m'.

Lemma agree_ximg_of_munch : forall W m m', munch W m m' -> (forall x, 0x10000 <= x < SEGTOP_A -> x <> IN_CB -> outside W x) ->
  agree_ximg m m'.
Proof.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["ClxX"] "h01xh11Hh22HWh32Hnh42Hxh52MUh61Wh71mh82m'p;1p;3p;2p;6g002hj1?Tg003mj11Tg00JFj17Tg00Jdj18Tg00KGj1<Tg01^ej3;Tg004Rj1:Tg00Wkj24Tg00XGj25Tg00NHR0j22Tg00Moj16Tg01CKj29Tg01bQj6>Tg006nj3=Tf0R1#1#1p=0g00:>R2g010V7=1p=3g01fU#?g00;;#1#0R3#1#0R4#7#8%73#8#<[R3f2R5f1R6;;1%04#0#0#0#0#:R4/41g01[gR7,51'2R8%36#6R9f6R:/95[[^02f4R;f3R<P5%31#6,28R8X02P6P014461567'2P9f7/95P1144<15<7'2%3;#6P:f5P6P1O3W3W4P6P1O2n2001000000120000000X18X02E>W2W5X83W7W6o"). Qed.

Lemma agree_xs_of_ximg : forall m m', agree_ximg m m' -> agree_xs XENV_FP m m'.
Proof using XENV_img.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["ClxX"] "h02AGh11Hh22Hah32Hnh41ah51mh62m'p;1p;2p;3p;4g003mj15Tg00JFj18Tg00Jdj19Tg00KGj1ETg01gnj2>Tg00SRj22Tg00LOj26Tg00Moj11Tg00NHR0j24Tg006nj37Tg004Rj1;Tg00Wkj2DTg00XGj2CTg01@Jj1BTg01Anj1=Tg01CKj2:Tg01Dhj3?Tg01ECj2<Tg00T<j4@Tg017Wj3ATf0R1#5#5p=0g00:>g010V771p=3g00;;#5#0R2#5#0R3#8R4#9R5%82#9#ER2[R6f1R7/>1p,7XENV_FPR81241R9'6%39#1'4P01247R0,68%30#1f4R0f2R9O1f5R:P9O1572P1f3,24,681240#3#1f6P:%03#0#0#0#0#;124:R:'Dg01[g,C:'4%3:#1%B:%=:#1p,5IO_FP/::g01]F/::'4'4p,8XENV_imgP:P7O23?,<:P1C@O2W3W2P7P1O2n2001000000120000000W1X45AA897eW0X66W5o"). Qed.

Lemma CLX_susp : forall so m m' v,
  CLX OUT_rep ERR_rep XENV LIB so m -> agree_ximg m m' -> wmono bsegs m m' -> rw_cells bsegs m' IN_CB [C1 v] ->
  CLX OUT_rep ERR_rep (XSUSP XENV XENV_FP) LIB so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["ClxX"] "h02H0h11mh21vh32m'h41xh52AGh61Eh71Hh82Hah92Hnh:2ICh;4INFPh<2WMh=2_Hh>3_H0h?3_H1h@1ahA1ghB2sohC1zp;1p;6p;2p;3p;4p;9g003mj19Tg00JFj1@Tg00Jdj1?Tg00KGj1VTg01<:j68Tg01gnj2PTg01TTj3MTg00fcj1<Tg0050j1GTg005Pj36Tg01iOj2CTg00Haj2UTg00Kij2TTg00LOj27Tg006nj3=Tg00Moj12Tg00NHR0j20Tg00Ncj3BTg00Q\j2OTg004Rj1NTg00SRj23Tg00Wkj25Tg00XGj24Tg001^j6LTg00T<j4KTg01=Rj1ITg01Q^j4HTg00S8j2;Tg01>nj1JTg00h?j4:Tg00VWj2FTg01S;j4ETg01Fjj3ATg01Dhj3DTg01jlj3QTg01lSl9RTg01d3l9STf0R1#9#9p=1g00o:R2f1R3g010VR4P1C:p=>g00G?g00;;#9#1R5#9#1R6#@R7#?R8%@5R5#?R9#VR:[R;p,7OUT_repR<p,7ERR_repR=p,4XENVR>p,3LIBR?f3R@f2RAE81P@Af4RB=M2@g00m^RC%<@%GCRD36,>Bp,3XTRREp,7XENV_FPRF,C>P01U>FRGP>P1O1g015=,T5#<=6CDR5,>3[^1;RHP>P3O1g00:>RI17F1RJA=I14#2'0W4?BA31>A5P>P@O1[[[^3;^1;R517F4RK'0RL'0RMP<P=1O>FRNP?f9f7ROE8P1P0PHPLP<P=PNP?f=RPf;E8P1P0P5PKP<P=PNP?fARQf?RRE8P1P>PNfDRNfCRSfBRTf@RU%16#1#1#1#1#NR61371RV'5g01[gRW,4V'017FV#2'0P01373R0,56140W'017F0#2fER0PAO1fFPAO15=:P1137@R@,5614@W'0137B,7F#2P0f5R01370R0,56140W'0A=I04R0#2RBP3P3PIP4PJXCIPOf6,37P1ELO1X60PBeCKO2W9W8P3P1O2n2001000000120000000W0X@81561141W'0%2J'0X4I?BSTef>P>PFPEPSPTPQP>PSO1R>P?PSO1P2PNg01Uo%I1=6CDCHXA8,;8P2PNg01WN%J1=6CDC:X28,;8P2PSg01ZFR81F86CEP2PNg01Xj%<1=6CDC:X29,;9'0'0'0'0RDP=PSO1R=10>DRDP<PNPSO210=D;AU3A3DAQSTRPPM9RM9SX;KX?5P3P1O2n2001000000121000000X0LX>HP3P1O2n2001000000121000000X0MX=GP3P1O2n2001000000121000000b0W:W<W5W7X29X3;W1WBo"). Qed.

Lemma CLX_resume : forall so m m',
  CLX OUT_rep ERR_rep (XSUSP XENV XENV_FP) LIB so m -> agree_ximg m m' -> wmono bsegs m m' ->
  rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 0)] -> CLX OUT_rep ERR_rep XENV LIB so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["ClxX"] "h02H0h11mh22m'h31vh41xh52AGh61Eh71Hh82Hah92Hnh:2ICh;4INFPh<2WMh=2_Hh>3_H0h?3_H1h@1ahA1ghB2sohC1zp;1p;2p;6p;3p;4p;8p;9g003mj18Tg00JFj1@Tg00Jdj1>Tg00KGj1WTg00Q\j2Rj3JTg01<:j67Tg01gnj2NTg01TTj3MTg00Kij2GTg00fcj1?Tg0050j1DTg005Pj39Tg01iOj2VTg00Haj2UTg00LOj24Tg006nj3<Tg00Moj13Tg00NHR0j20Tg00Ncj3ATg004Rj1PTg00SRj22Tg00Wkj25Tg00XGj26Tg001^j6LTg00T<j4KTg01=Rj1HTg01Q^j4ITg00S8j2:Tg01>nj1FTg00h?j4;Tg00VWj2ETg01S;j4OTg01Fjj3BTg01Dhj3QTg01jlj3CTg01n8j8STg01d3l9TTf0R1#8#8p=1g00o:R2f1R3g010VR4P1C;p==g00G?g00;;#8#1R5#8#1R6#@R7#>R8%@5R5#>R9#WR:[R;p,7OUT_repR<p,7ERR_repR=p,4XENVR>p,7XENV_FPR?'RR@p,3LIBRAf2RBP3E71NB3f3RC=M2Bg00m^RDg015=,G5#?%DDR539RE,=Cp,3XTRRF1V>?P01U>?RGP>P1O11=3E[^1;RHP>P3O1g00:>RI14?1RJA<I14#3'0W4?AB31=BEP>PCO1[[[^2;^1;RE14?4RK'0RL'0RMP<P=P>PAf8f6RNE7P1P0PHPLP<P=P>PAf<f:E7P1P0PEPKP<P=P>PAf@ROf>RPE7P1P@P>fCR@fBRQfARRPO%16#1#1#1#1#PR61271RS'5g01[gRT,6S'014?S#3'0P01273R0,56160T'014?0#3fDPBO1fER0PBO15<:P1127CRC,5616CT'0f4,27,4?#3P0f5R01270R0,56160T'0A<I04R0#3RCP3P3PIP4PJXCIf7127NP1ELO1X60PCeCKO2W9W8P3P1O2n2001000000120000000W0X@81561161T'0%3J'0X4I?AQRePPP>P?PFPQPRAJ>?QR?PAPQO1P2P@g01Uo%H1=9D5CIXA8,:8P2P@g01WN%F1=9D5C;X38,:8P2PQg01ZFR81E86COP2P@g01Xj%?1=9D5C;X39,:9'0'0'0'0R9P=PQO1R=10?9R9P<P@PQO210=9;BO3B3Qf?9CQRf=GSM9TX;KX?EP3P1O2n2001000000121000000X0LX>HP3P1O2n2001000000121000000X0MX=GP3P1O2n2001000000121000000b0W:W<W5W7X2;W1WBo"). Qed.

Lemma XSUSP_loc' : fp_local XENV_FP (XSUSP XENV XENV_FP).
Proof using XTR.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["ClxX"] "p;3g01o\j30Tp,4XENVp,7XENV_FPp,3XTR30o"). Qed.
End ClxX.

Section TrDefs.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable fs : Fs.

Definition TCTX (XE : mem -> Prop) (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned : Z) (payload : list byte)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 : word) (m : mem) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ CLX OUT_rep ERR_rep XE LIB so m
  /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 /\ tr_frame m (usp - 80) (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7
  /\ stk bsegs m (rt_sp0 RT Σ - ASTK) (usp - 160)
  /\ usp mod 16 = 0 /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ /\ 0x7fff80000000 <= rt_sp0 RT Σ
  /\ (exists lk, rt_live RT Σ = lk ++ tr_live plen owned buf cap /\ forall p n, In (p, n) lk -> 0 < n) /\ rt_frames RT Σ = []
  /\ plen = Z.of_nat (length payload) /\ plen < 2^26 /\ bytes_at bsegs m d payload
  /\ (plen = 0 -> d = TR_EMPTY /\ owned = 0) /\ (0 < plen -> d = owned) /\ 0 < cap /\ usp + 16 <= USTACK_TOP.

Definition TLOOP (M : list Z) (k : Z) (so : stdout_st) (usp buf cap : Z) (x0 x1 x2 x3 x4 x5 x6 x7 : word) (c : config) : Prop :=
  exists (Σ : rts RT) (plen d owned : Z) (payload : list byte)
         (gp t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (entry_st (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
             (Z_to_bv 64 d) (Z_to_bv 64 plen) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fuzz m)) c
    /\ TCTX (XSUSP XENV XENV_FP) Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m
    /\ 1 <= k <= 4 /\ k * FUZZ_COST <= rt_credit RT Σ
    /\ Z.of_nat (length (rt_live RT Σ)) + FUZZ_LEAK * k <= 10
    /\ M = harness_msg (map bv_unsigned payload).

Definition TFREE (so : stdout_st) (usp buf cap : Z) (x0 x1 x2 x3 x4 x5 x6 x7 : word) (c : config) : Prop :=
  exists (Σ : rts RT) (plen d owned : Z) (payload : list byte)
         (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (entry_st (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
             (Z_to_bv 64 owned) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)) c
    /\ TCTX XENV Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m.

Definition TRET (so : stdout_st) (usp buf cap : Z) (x0 x1 x2 x3 x4 x5 : word) (c : config) : Prop :=
  exists (Σ : rts RT) (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (MS (mkR (Z_to_bv 64 0x849b8) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1 (Z_to_bv 64 0)
                   a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x849b8) fc None m (seg_rom bsegs))) c
    /\ ART RT Σ m /\ mem_inv bsegs m /\ CLX OUT_rep ERR_rep XENV LIB so m
    /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 /\ stk bsegs m (rt_sp0 RT Σ - ASTK) (usp - 80)
    /\ usp mod 16 = 0 /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ /\ 0x7fff80000000 <= rt_sp0 RT Σ
    /\ In (buf, cap) (rt_live RT Σ) /\ rt_frames RT Σ = [] /\ usp + 16 <= USTACK_TOP.

Lemma TCTX_in_owned : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTX XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m -> plen <> 0 ->
  In (owned, plen) (rt_live RT Σ).
Proof.
  intros until m. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (lk & LV & _) & _) NZ.
  rewrite LV. apply in_or_app. right. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity.
Qed.

Lemma TCTX_in_buf : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTX XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m -> In (buf, cap) (rt_live RT Σ).
Proof.
  intros until m. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (lk & LV & _) & _).
  rewrite LV. apply in_or_app. right. unfold tr_live. apply in_or_app. right. left. reflexivity.
Qed.

Lemma TCTX_live_pos : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTX XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  forall p n, In (p, n) (rt_live RT Σ) -> 0 < n.
Proof.
  intros until m. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (lk & LV & LKP) & _ & PL & _ & _ & _ & _ & CAP0 & _) p n Hin.
  rewrite LV in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (LKP p n Hin)|].
  unfold tr_live in Hin. destruct (Z.eqb_spec plen 0) as [E|E]; cbn [app In] in Hin.
  - destruct Hin as [Hin|[]]. injection Hin as <- <-. exact CAP0.
  - destruct Hin as [Hin|[Hin|[]]]; injection Hin as <- <-; [| exact CAP0]. pose proof (Zle_0_nat (length payload)). lia.
Qed.

End TrDefs.

Section TrTransport.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable LIB : mem -> Prop.
Hypothesis AF : art_facts RT.

Lemma tr_frame_agree : forall m m' sp ra x0 x1 x2 x3 x4 x5 x6 x7, tr_frame m sp ra x0 x1 x2 x3 x4 x5 x6 x7 ->
  agree_on (fun x => sp - 80 <= x < sp) m m' -> wmono bsegs m m' -> tr_frame m' sp ra x0 x1 x2 x3 x4 x5 x6 x7.
Proof.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["TrTransport"] "p'0h01xi001xh14junkh24__x1h34__x2h41mh52AGh62FRh71Hh82Hxh93Hx0h:2WMh;7__arithh<4__ffh=8__varmaph>5__with?2m'h@1nhA2rahB2sphC2x0hD2x1hE2x2hF2x3hG2x4hH2x5hI2x6hJ2x7hK1yp;1p;;p;2p;4p;3p;<p;6p;8p;Bp;7g003mj12Tg00JFj1NTg00Jdj1FTg00KGj1XTg028bl;LTg002hj1JTg003Hj1_Tg004Rj1[Tg028Ej23Tg02M\j2<Tg01=Rj11Tg0050j1CTg00h?j4=Tg00Wkj27Tg00Ncj3ITg01TTj3GTg00TWj1\Tg00V7R0j1>Tg00VWR1j28Tg00XGR2j2:Tg00NHj2ETg00Xcj1HTg007Hj29Tg00YAj4ZTg00Ydl<VTg00ZIj6UTg00[2j4RTg00]Wj2QTg00^5j1PTg00^Sj4OTg00_1j1STg00_Oj1TTg00`:j2MTg00`]j2nTg02O8j3mTg00kGj4ATg00a@j3lTg00acj1kTg00m:j8jTg00bEj2gTg00bgj2fTg006nj3eTg00cSj3cTg00d2j4bTg02O[j6aTg01N_j8`Tg00ddj4dTg006Oj10Tg005Pj36Tg00j<l<^Tg00jalBhTg00l2j7]Tg00lVj7iTf0R3#0#0#0#0#0#0#0#0p=Dg00m^R4f2R5f1R6=64336p=Bf4R7f3R8A64639645564564p=41:63,E5p=5A6463p=?%03#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=;g00:\R9g00:>R:P:P:P0P0f5R0P7P8P5P6P3M<^p=YP:P:P:P:P:P:P1P3P6P5P1P8P7P0f6R1f7R;f8R<f9R=MBhp=WP6g012WR>g0136R?P?g013VR@P3g0146F]p=@P5P>P?P?P@P6P3Fip=Kg00;;RA#2RB#2#2RC#2#2#2#N#FRD%NC#FRC#X[REf;RFP=P<P;P1P0P7P8P5P6P3M;Lg00S8%JCRCg00o:RGf=RH%_B#2#2#2#2#[RI,3Fg00;`#DRJ/<3RK%15%18%17RL%10RM%11RN%1;RO%1<RP%1=RQf:RR#1RS%C4R43BD4D4C=X1Cf<RT/3I/73?53TX0:?IHTf>RU=GGHPUPHPTPFPRP=P<P;P1P0P7M;L[[P3PGf?R013HIPKPLPMPNPOPPPQPS%1FRF%1TRT;B4D4D4C=130I/73?530X0:f@RN;I0fARM=GGNPCPGfBRL13MIR1PPPQPSPFPT%1HRH%1URU%10R0%1N/?4D4D4R;,?KC=X1CP8PGPLPM13NI1<J8POPPPQPSPFPTPHABU04D4D4P51713R0?53MX0:1<J7/?;#\#>,819503R0X0:PLPMP613LIRL/76RM%DJ#;#;#;#;RJ#>R1,8LR;,:6R7'E18LI95M6RUPMP7PMP3X0:R7PIO1R4,8LRH,:6%HMP:P:P2P7P21:63#HXK:X0:P6P619:6P;PHP7P7P7P:P:g015[1863CZ,9:X4:X@:PLPL19:LP1P4P7P7%>3,9:X09PJPI19:IEYM:WM<VEUP3CRPUg016?RU#C%JUP:1Q:5P6%P:CO%S:%T:RUP>P?P?P@P:1M:ARA1n:IR>5m:RJg01201M:BRBCA,@UR9P:PBg014VR7Al:J>CA,@U5KU%k?P:PBP7PACA,@U9KU9Gj1gU@P3P5g00F_RUg00E_R@'91f35=eU@dg015==c:6Cbb<b=b>X2:X3:133IR@/7618@I756136I/75?556[^2:^3:P3P8fDP6O3b;b9fCR8/3I/73?538X0:P6O1eX80X0:EaP3G`CdW:W5W6X1CP6P3O2n2001000000121100000W7XJDXIDXHDXGDXFDXEDXDDXCDXADXB:X?EW4o"). Qed.

Lemma tr_frame_agree_nw : forall m m' sp ra x0 x1 x2 x3 x4 x5 x6 x7, tr_frame m sp ra x0 x1 x2 x3 x4 x5 x6 x7 ->
  agree_on (fun x => sp - 80 <= x < sp) m m' -> tr_frame m' sp ra x0 x1 x2 x3 x4 x5 x6 x7.
Proof.
ltac2:(KReplay.run1 (kr_t_D_trdefs ()) ["TrTransport"] "p'0h01xi001xh14junkh24__x1h34__x2h41mh52AGh62FRh71Hh82Hxh93Hx0h:7__arithh;4__ffh<8__varmaph=5__with>2m'h?1nh@2rahA2sphB2x0hC2x1hD2x2hE2x3hF2x4hG2x5hH2x6hI2x7hJ1yp;1p;;p;2p;4p;3p;<p;6p;8p;7p;Bg003mj12Tg00JFj1MTg00Jdj1GTg00KGj1VTg028bl;LTg002hj1ITg003Hj1]Tg004Rj1ZTg028Ej23Tg02M\j2=Tg01=Rj11Tg0050j1CTg00h?j4@Tg00Wkj27Tg00Ncj3KTg00TWj1[Tg00V7R0j1<Tg00VWR1j28Tg00XGR2j2;Tg00NHj2FTg00Xcj1HTg007Hj29Tg00YAj4YTg00Ydl<UTg00ZIj6TTg00[2j4STg00]Wj2OTg00^5j1PTg00^Sj4QTg00_1j1NTg00_Oj1RTg00`:j2DTg00`]j2mTg02O8j3lTg00kGj4BTg00a@j3kTg00acj1jTg00m:j8iTg00bEj2eTg00bgj2dTg006nj3cTg00cSj3bTg00d2j4_Tg02O[j6`Tg00e>j7aTg00ddj4^Tg006Oj10Tg005Pj36Tg00j<l<\Tg00jalBfTg00l2j7gTg00lVj7hTf0R3#0#0#0#0#0#0#0#0p=Eg00m^R4f2R5f1R6=64336p=>f4R7f3R8A64639645564564p=41;63,F5p=5A6463p=?%03#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=:g00:\R9g00:>R:P:P:P0P0f5R0P7P8P5P6P3M<\p=XP:P:P:P:P:P:P1P3P6P5P1P8P7P0f6R1f7R;f8R<f9R=MBfp=WP6g012WR>g0136R?P?g013VR@P3g0146Fgp=AP5P>P?P?P@P6P3Fhp=Jg00;;RA#2RB#2#2RC#2#2#2#M#GRD%MC#GRC#V[REf;RFP=P<P;P1P0P7P8P5P6P3M;Lg00S8%ICRCg00o:RGf=RH%]B#2#2#2#2#ZRI,3Fg00;`#ERJ/=3RK%15%18%17RL%10RM%11RN%1;RO%1<RP%1=RQf:RR#1RS%C4R43>D4D4C@X1Cf<RT/3I/73?53TX0:?KHTPHPTPFPRP=P<P;P1P0P7P8M;L[P3PGf?R713HIPKPLPMPNPOPPPQPS%1FRF%1TRT;>4D4D4C@137IRM/73?537X0:f@RL;K7PCPGfAR013LIR1POPPPQPSPFPT%1HRHf>#1R;%17/?4D4D4R7,?KC@X1CP5PGP0PLPM1=J5PNPOPPPQPSPFPTA>H;4D4D4P61713R;?53LX0:1=J8/?7#[#<,8195;3R;X0:P0PLP3130IR0/76RL%EJ#:#:#:#:RJ#<R1,80R7,;6RH'F180I95L6R4PLPHPLP3X0:RHPIO1RT,80RF,;6%HLP:P:P2PHP21;63#HXJ:X0:P6P619:6P7PFPHPHPHP:P:g015[1863CY,9:X4:X?:P0P019:0P1PTPHPH%<3,9:X09PJPI19:IEXM:WM<UETP3CSP4g016?R4#C%I4P:1O:5P6%P:CQ%N:%R:R4P>P?P?P@P:1D:ARA1m:IR>5l:RJg01201D:BRBCB,A4R9P:PBg014VRHAk:J>CB,A45J4%j?P:PBPHPACB,A49J49Gi1e4@P3P5g00F_R4g00E_R@'91d35=c4@dg015==b:6C_b;b<b=X2:X3:133IR@/7618@I756136I/75?556[^2:^3:P3P8fCP6O3b:b9fBR8/3I/73?538X0:P6O1eX8;X0:E`FaC^W5W6X1CP6P3O2n2001000000121100000W7XIDXHDXGDXFDXEDXDDXCDXBDX@DXA:X>EW4o"). Qed.

Lemma TCTX_agree : forall XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m',
  TCTX RT OUT_rep ERR_rep LIB XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  ART RT Σ' m' -> mem_inv bsegs m' -> wmono bsegs m m' -> stk bsegs m' (rt_sp0 RT Σ - ASTK) (usp - 160) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_live RT Σ' = rt_live RT Σ -> rt_frames RT Σ' = [] ->
  CLX OUT_rep ERR_rep XE' LIB so' m' ->
  agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' ->
  agree_on (fun x => d <= x < d + plen) m m' ->
  TCTX RT OUT_rep ERR_rep LIB XE' Σ' so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m'.
Proof using AF.
  intros XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m'
    (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0)
    ART1 MI1 WM ST1 ESP ELV EFR CLX1 AGS AGD.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (main_frame_agree m m' usp _ _ _ _ _ _ _ _ FR0); [eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia| exact WM]|].
  split; [apply (tr_frame_agree m m' _ _ _ _ _ _ _ _ _ _ TF0); [eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia| exact WM]|].
  rewrite ESP, ELV, EFR. split; [exact ST1|].
  split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [exact LV|]. split; [reflexivity|].
  split; [exact PL|]. split; [exact PB|].
  split; [apply (bytes_at_agree bsegs m m' _ _ BD); rewrite <- PL; exact AGD|].
  split; [assumption|]. split; [assumption|]. split; assumption.
Qed.

Lemma TCTX_leak_nw : forall XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m' leaked,
  TCTX RT OUT_rep ERR_rep LIB XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  ART RT Σ' m' -> mem_inv bsegs m' -> stk bsegs m' (rt_sp0 RT Σ - ASTK) (usp - 160) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_live RT Σ' = leaked ++ rt_live RT Σ -> (forall p n, In (p, n) leaked -> 0 < n) -> rt_frames RT Σ' = [] ->
  CLX OUT_rep ERR_rep XE' LIB so' m' ->
  agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' ->
  agree_on (fun x => d <= x < d + plen) m m' ->
  TCTX RT OUT_rep ERR_rep LIB XE' Σ' so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m'.
Proof using AF.
  intros XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m' leaked
    (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & (lk & LV & LKP) & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0)
    ART1 MI1 ST1 ESP ELV LKP1 EFR CLX1 AGS AGD.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia|].
  split; [apply (tr_frame_agree_nw m m' _ _ _ _ _ _ _ _ _ _ TF0); eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia|].
  rewrite ESP, EFR. split; [exact ST1|].
  split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|].
  split. { exists (leaked ++ lk). split; [rewrite ELV, LV, app_assoc; reflexivity|]. intros p n Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (LKP1 p n Hin)| exact (LKP p n Hin)]. }
  split; [reflexivity|].
  split; [exact PL|]. split; [exact PB|].
  split; [apply (bytes_at_agree bsegs m m' _ _ BD); rewrite <- PL; exact AGD|].
  split; [assumption|]. split; [assumption|]. split; assumption.
Qed.

End TrTransport.

Section TrLoop.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable fs : Fs.
Hypothesis AF : art_facts RT.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage in *; lia.

Lemma tr_enter_loop : forall (M : list Z) (k : Z) (so : stdout_st) (Σ : rts RT) (usp buf cap plen d owned : Z) (payload : list byte)
    (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (T : TSet) (c : config),
  TCTX RT OUT_rep ERR_rep LIB XENV Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  1 <= k <= 4 -> k * FUZZ_COST <= rt_credit RT Σ -> Z.of_nat (length (rt_live RT Σ)) + FUZZ_LEAK * k <= 10 ->
  M = harness_msg (map bv_unsigned payload) ->
  ASTA RT Σ (PMfd fds0 fs)
    (eq (MS (mkR ra (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs))) c ->
  (forall c', TLOOP RT OUT_rep ERR_rep XENV XENV_FP LIB fs M k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c' -> rz bsegs c' T) ->
  rz bsegs c T.
Proof using AF OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR.
  
  intros M k so Σ usp buf cap plen d owned payload ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 F fc m T c HT Hk HCR HLK HM HA Hkont.
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof XTR as (_ & XINCB & _ & INFP).
  pose proof (XINCB m (proj1 (proj2 (proj2 CLX0)))) as IC0.
  pose proof (tr_loop_top (usp - 160) ra gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a0 a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3 t4 t5 t6 (Z_to_bv 8 0) F fc m IC0 MI0) as W.
  lazymatch type of W with evt bsegs _ ?X =>
    assert (W' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W) end.
  clear W.
  apply (cps_realizes bsegs _ _ _ c (asta_evt RT AF Σ _ fs _ _ W') HA).
  intros cf1 Hc1. apply Hkont.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & IC1) & Hc1').
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 160) ART0); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [| exact I]. intros Hin. apply Ha. right; left.
    replace (bv_unsigned a) with IN_CB by lia. exact CSI. }
  assert (AGX : agree_ximg m m1) by (apply (agree_ximg_of_munch _ _ _ MU1); intros x Hx Hn; cbn [outside]; split; [lia| exact I]).
  assert (CLX1 : CLX OUT_rep ERR_rep (XSUSP XENV XENV_FP) LIB so m1)
    by exact (CLX_susp OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR so m m1 _ CLX0 AGX WM1 IC1).
  assert (AGS : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [ul| exact I]. }
  assert (AGD : agree_on (fun x => d <= x < d + plen) m m1).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; lia|].
    assert (IN : In (owned, plen) (rt_live RT Σ)) by (eapply TCTX_in_owned; [exact HT| exact NZ]).
    pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & R2 & R3). rewrite (P1 ltac:(lia)) in *.
    apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I]. ul. }
  assert (ST1 : stk bsegs m1 (rt_sp0 RT Σ - ASTK) (usp - 160)).
  { apply (stk_agree bsegs m m1 _ _ ST0); [| exact WM1]. apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I]. ul. }
  exists Σ, plen, d, owned, payload, gp, t0, t1, t2, a2, a3, a4, a5, a6, a7, s3, s8, s9, s10, s11.
  exists t3, t4, t5, t6, c0, c1, c2, c3, c4, c5, c6, c7, F, fc, m1.
  split; [exact Hc1'|].
  split; [| split; [exact Hk| split; [exact HCR| split; [exact HLK| exact HM]]]].
  exact (TCTX_agree RT OUT_rep ERR_rep LIB AF XENV (XSUSP XENV XENV_FP) Σ Σ so so usp buf cap plen d owned payload
           c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m1 HT ART1 MI1 WM1 ST1 eq_refl eq_refl FRS CLX1 AGS AGD).
Qed.

End TrLoop.
