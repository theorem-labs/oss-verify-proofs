
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface R_sizeclass R_cache_defs R_prim_defs R_glue_defs R_m2s
  R_thread R_poison R_prim_kit R_depot_defs R_quar_defs R_cdealloc R_return R_return_T R_return_A R_prim_lists RT_freeA
  RT_state RT_rep RT_frame RT_trans RT_sep RT_freelift RT_geo0 RT_fkit RT_freestate RT_maltail RT_freeA2
  RT_drain_defs RT_drain_pure RT_drain_kit RT_drain_art RT_drain_art3 RT_drain_geo RT_drain_cdk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_drain_cfast () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC46Stdlib5Lists4List8map_consC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI35stdpp4base5NoDup00C35stdpp4base6ElemOfI35stdpp4base<list_elem_of00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs7ri_tailC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z02K99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell02K99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell04K47Corelib4Init9Datatypes3nat02K99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedK47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsK47Corelib4Init9Datatypes3nat01C45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05I47Corelib4Init5Logic4True00K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5batchC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_defs:cdeal_fullC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state7r_muserC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_defs6dh_mfaC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4r_stC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4r_flC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_defs7dh_keepC47Corelib5Lists7ListDef5skipnK99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5regst01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_defs9cdeal_regc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast6dh_regI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5regst00C47Corelib5Lists7ListDef6firstnC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_defs8cdeal_caI47Corelib4Init9Datatypes3nat00K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_sizeclass>MaxCount_rangeC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_sizeclass8MaxCountC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6to_natC47Corelib4Init3Nat3addK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z7div_posK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1ZBdiv_le_upper_boundK47Corelib4Init5Logic3and01C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith4Znat5Z2Nat2idC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega;ZifyClasses;rew_iff_revK46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_quar_defs?firstn_upd_snocC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state3layC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4l_SBC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs6RIS_ofC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs5rinfoC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs7ri_lockC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state2prC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_sizeclass9ClassSizeC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs7ri_coreI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs6fl_arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep3cpwC47Corelib5Lists7ListDef3mapC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep7reg_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5r_mfaC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs2rbC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Shadow4shadC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_glue_defs5farunC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep7shw_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_kit5dk_rbC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5l_PRBC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs2faC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_kit6dk_geoC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state7l_ACEILC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A7RT_geo06geo_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state9layout_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state7regs_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state6sec_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5fs_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state6reg_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state2caC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state7ca_initC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_sizeclass7rz_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_sizeclass6neededC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_sizeclass7ClassIDC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_sizeclass?ClassSize_rangeC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1ZAmul_nonneg_nonnegC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk<dk_stk_wmonoC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;RT_freelift:farun_lenZC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5FrameBbytes_at_transportC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_frame=shw_rep_wmonoI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4ckst00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state6kFaCapC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state8kUserCapC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Layout@K_HIGH_SHADOW_hiC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4reg0K99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4ckst01K47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5kUMapC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs;img_hull_hiC46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1ZDmul_le_mono_nonneg_rK46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega5Tauto8GFormula01C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk6cd_geoC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state3l_TC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs4T_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs5SB_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5l_TCXC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs4tsepC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_defs4recpC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk8cd_postDC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk6cd_msDC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk7cd_slotC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state6p_abegc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast:dh_keep_eqC56Stdlib6ZArith6BinInt1ZBdiv_le_lower_boundC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_defs6set_stC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep:consts_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep8prim_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep9cache_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep9chunk_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep7sec_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep8quar_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state3depC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep7dep_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep6fs_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep6ia_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep:shadow_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state9rtA_allowC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep7vis_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_geo9dg_constsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs:inst_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs9mm_gcellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_thread<thread_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_poison8ps_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_prim_kit7rwc_appC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk5cd_pcC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs7pc_addrC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs8pc_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs;cstat_allocC46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk=dk_stk_withinC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A9RT_freeA2<fl_c8_of_stkC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk6cd_regc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast<ri_tail_normC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_kit8dk_auserC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdeallocEcdealloc_drain_A_postC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs6cacheTC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdeallocEcdealloc_drain_A_specC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs6cstatsI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses8or_morphC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Arr@u32arr_transportK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega:ZMicromega;ZArithProof04C47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_return5dest2C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_return_T<rta_ret_postc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast:bv64_rangeC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_return_A=rta_fast_specC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_return_T:rta_tail_WC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdealloc=cdealloc_postC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdeallocEcdealloc_drain_B_specC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdealloc:compact_ofC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk4W_CDC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4liveC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state6framesC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_iface7rt_presC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame7outsideC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame;munch_transC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_return<dest2_lengthC47Corelib4Init3Nat3subC46Stdlib5Lists4List<length_skipnC46Stdlib5Lists4List:length_appC56Stdlib6ZArith6BinInt1Z7compareC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;RT_freelift8shad_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A7RT_fkit;fk_shad_le2C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A7RT_fkit<fk_shad_monoC56Stdlib6ZArith6BinInt1Z5max_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_defs4uregC56Stdlib6ZArith6BinInt1Z8ltb_specC56Stdlib6ZArith6BinInt1Z3ltbI47Corelib4Init9Datatypes8BoolSpec00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs8round_faC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Arr3updI47Corelib4Init5Peano2le00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk<dest2_prefixc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast<cd_reg_drainC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_art3=reg_rep_ureg'C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk<cd_full_truec99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast>cdeal_reg_fullC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep:pclass_repC46Stdlib5Lists4List@firstn_length_leC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Arr:upd_lengthC56Stdlib6ZArith4Znat5Nat2Z3injC46Stdlib5Lists4List7map_appC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk;cpw_compactC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk:cache_keepC47Corelib4Init5Peano2ltC56Stdlib5Arith8PeanoNat3Nat7add_1_rc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast=cdeal_ca_fullC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_art36set_rcC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_freestate4ARTcC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk5TZ_CDC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk5cd_TZC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk6cd_TZdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<RT_drain_cdk7cd_certC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_pure<cdeal_reg_stC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_art37artc_rcC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_art39client_rcC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_art3?set_st_pr_same'C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A=RT_drain_art3;recp_set_rcC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib4Exec8evt_monoC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Arr6u32arrK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6eq_iffc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast6zal_exC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs:i_spacebegC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs;i_premappedI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init5Logic4True01C46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A5R_m2s>kHighShadowEndC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs;img_hull_loI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_thread3tpAC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs4INSTC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdealloc>cdealloc_entryC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdealloc>drainhalf_retBC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdealloc9rta_entryC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A:R_cdealloc=cdealloc_retDc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A>RT_drain_cfast8cf_smallI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4rtsA00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_drain_cfast ()) [] "h04__x1h11rh21Hh32Hkh47__arithh54__ffh66__sat0h78__varmaph85__with91kh:1qh;1xp;2p;3p;1p;4p;6p;8p;7p-1R0p10000p4p710p8P0p1000QR1p4p710p8P0P1p4p7210p8p1000np4p7210p1001Kp4p710p8g001ij28Tg002Ej22Tg002ej30Tg003?j23Tg003\j27Tg0049j25Tg004Vj2CTg005Gj21Tg005cj1=Tg006Cj1<Tg006cj2;Tg007Aj1:Tg007_j19Tg008Jj2LTg008mj2KTg009Pj44Tg00:;j1JTg00:]j6ITg00;Aj8BTg00;ej2@Tg00<Gj2ATg00<aj2?Tg00=Mj3>Tg00=lj4DTg00>^j3ETg00??j6FTg00?[j4GTg00@5j7HTf1R1g00@YR0g00A8R2P2g00AXR3f0R4g00B8FHp=6g00BXR5g00C6R6f2R7'8f3R8,27=051P5f4R9f5R:/34/78505X:51589P51289159:,3:/749059X151C891168116:f6R;,2:,16[[g00CTR:#=%<:1;51%:5%95R:P0P2P2P3P51L56R<g00D@g00Dg,K5R=C4,6:%J2P:P0P2P2P3P5P=g00ELP<C4,6:EIGB1@:3P4P7g00F3R:g00FSR3'A1?47=0:3dA>561CDb5b7b8X051864A0516g00G3[[^05P4P;P8O2b4b69E89P7P4EFCGW2W3X15X;5W9o"). Qed.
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
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.

Lemma ri_tail_norm : forall (m : mem) R rand exh pad nal nfr r0 r1 r2 r3, ri_tail m R rand exh pad nal nfr r0 r1 r2 r3 ->
  ri_tail m R rand exh pad (bv_unsigned (Z_to_bv 64 nal)) (bv_unsigned (Z_to_bv 64 nfr)) (bv_unsigned (Z_to_bv 64 r0))
    (bv_unsigned (Z_to_bv 64 r1)) (bv_unsigned (Z_to_bv 64 r2)) (bv_unsigned (Z_to_bv 64 r3)).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_drain_cfast ()) [] "h01bh11Rh23exhh31mh43nalh53nfrh63padh72r0h82r1h92r2h:2r3h;4randp;1p;;p;2p;6p;3p;4p100GPp4p7210g001KR0p4p710p8p100H<p4p710R1p100HQR2p4p710p8P1P2p4p7210p8P1p100Hep4p710p8g00IAj18Tg00Ifj1>Tg00JDj1=Tg00Jgj1ATg006Cj1GTg00KIl;<Tg00L_j20Tg00MEj1ETg003\j2CTg00Mcj1BTg00O4j1@Tg00PEj1:Tg00Pdj2?Tg00R5j11Tg00SFj29Tg005cj1FTg00T0j17TP0j66Tg00UOj34Tg00Uoj4DTg00WAR0f1R1f0R234p=2f4R3f3R4f2R5A4012540540540p=3g00XRP5P1P2CDp=5A40129405p=;g00Dg#8#8#8R6#8#8#8R7#>R8#=R9%>6#=R6#A[g00BXR:%G6f:R;f9R<f8R=f7R>f6R?f5R@P3P4P5P1P2M;<P9108?R?f<RAf;RB%E7'CR7%B;RC%@<RDg00Yc#:#:#:/?=RE%12RF198?RG,08RH#1108@R@,98RI,08RJ#11083R3,98RK,08RL#11084R4,98RM,08RN#11085R5,98RO,08RP#1%F0R0'2RQ'2RR'2RS'2RT'2D335X09P9P@PCPDPE108>#1RU12FTD395A7X09P9P3PCPDPEPU%1?RT?;FSD395A7X09P9P4PCPDPEPU%1@RS12FR5;TD395A7X09P9P5PCPDPEPUPTPS%13RRPFPQD3D395A7X09P91081R1PCPDPEPUPTPSPR%1412F0D3D395A7X09P21981R2,08%71E6PP%75E6PN%74E6PL%73E6PJ%7@E6PH%7?E6PBP;P<P=P>PGPIPKPMPOP2M;<eUX::X9:X8:X7:X5:X4:W6X26X;9W1W3o"). Qed.

Lemma bv64_range : forall z, 0 <= bv_unsigned (Z_to_bv 64 z) < 2 ^ 64.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_drain_cfast ()) [] "h02Hah14__x1h21Xh37__arithh44__ffh56__sat0h66__sat1h78__varmaph85__with91zp;1p;2p;3p;4p;7p;8g00IAj11Tg00Ifj1QTg00L_j27Tg00ZBj2=Tg00SFj29Tg00[5j1CTg001ij22Tg00[^j23Tg00MEj18Tg00\9j2<Tg00\aj2;Tg00]>j3:Tg005cj1PTg006Cj1OTg006cj2NTg007Aj1FTg007_j1ETg008Jj24Tg008mj2BTg009Pj45Tg00]bj3ATg00^Ej7@Tg00:;j1DTg00;Aj8?Tg00;ej2GTg00<Gj2HTg00<aj2>Tg002ej3ITg00=Mj3JTg00=lj4KTg005Gj2LTg00@5j7MTg00C6R0f0R1'Lp=0f1R2g00@YR3g00A8R4P4g00AXR5P1g00B8FMp=6g00BXR6g00DgR7#1R8#1#1#1#1#1R9#QR:17:1R;'=19:;R;#0%C:,2;'3%88R8%89R9'<1208%091;89R;,20[[%08R<g00^iR=A:892UW0%0;\=^0<g00CTR<#P%O<1N62%F6%E6R<P3P4P4P5P<P3P4P4P5P61460g00_E1B67R7C5,6<P6P7g00D@1468=A6:C5,6<F@R8%D4P8G?1G<5P1f2R<g00F3R5g00FSR8'H1>1<=I58dAJ602CKb4b7b8X16%01121;'3%02122;'3[^16P1f4,7:,9:f3O2b3b5b6b2W9o"). Qed.

Definition dh_reg (c : Z) (r : regst) (l : list Z) (mfa' : Z) : regst :=
  mkReg (r_muser r) mfa' (r_st r) (r_fl r ++ skipn (dh_keep c) l).

Lemma cdeal_reg_full : forall c r l, cdeal_full c l = true -> cdeal_reg c r l = dh_reg c r l (dh_mfa c r).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_drain_cfast ()) [] "h01Hh11bh21ch31lh41rp;1p;2p;3p;4p;6p100_lp4p70R0g001KR1p4p710p8P0g00a=R0p4p710p8g006Cj1>Tg00aZj28Tg002ej30Tg00c5j17Tg00dHj29Tg00e_j14Tg00foj13Tg00h?j12Tg00iWj35TP0j36Tg00j5j41Tg00<Gj2;TP1j6:Tg00kHj3=Tg00lbj4<Tg00BXR1g00n:R0%>1g00F3R2f2R3f0R4'8g00FSR530P2P5P2P0P4f3R5#7f4R6/95%45%35%26=513561C1R6P5n0100000020000=006X12%731953R2%43%33%25f1R6551561C1,;01856P4E:A=536P5P3P6P2C<500eW0W3W4W2o"). Qed.
Lemma cdeal_ca_full : forall c i l, cdeal_full c l = true -> cdeal_ca c i l = firstn (dh_keep c) l ++ [Z.of_nat i].
Proof.
ltac2:(KReplay.run1 (kr_t_RT_drain_cfast ()) [] "h01Hh11bh21ch31ih41lp;1p;2p;3p;6g006Cj1;Tg00aZj23Tg002ej31Tg00h?j15Tg00oMj36Tg00olj14Tg005cj1:Tg00UOj32Tg00a=j30Tg00<Gj28Tg001Kj67Tg010Lj39Tg00BXR0g011e%;0R1g00F3R2f2R3f0R4'3g00FSR531P2P5P2P1P4f4#5=603R5P3n0100000020000f3R6#4%:0R7520R8500A0058511X12%56f1R2560%43=207500R0,811362P4E7A9632=110eW0W4W3W2o"). Qed.

Lemma dh_keep_eq : forall c, 1 <= c <= 31 -> Z.of_nat (dh_keep c) = MaxCount c - MaxCount c / 2 /\ (dh_keep c + Z.to_nat (MaxCount c / 2) = Z.to_nat (MaxCount c))%nat.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_drain_cfast ()) [] "h04__p1h14__x1h27__arithh34__ffh48__varmaph55__with66__sat3h74__x2h81xh91Hh:4__p2h;4__p3h<4__p4h=4__p5h>4__p6h?4__x3h@4__x4hA4__x5hB2H3hC2H4hD2H5hE2HchF2M1hG2M2hH6__sat4hI6__sat6hJ6__sat7hK1chL1yhM1zhN2z3hO2z4hP2z5p&0p;1p;2p;3p;4p;5p;6p;<p;7p;8p;Bg00MEj1PTg012Dj1KTg005Gj24Tg012ik206Tg00IAj1OTg014Fj10Tg002Ej2GTg00[^R0j22Tg00h?j1ZTg00olR1j1ITg0049j2<Tg015]j2:Tg016:R2j1DTg016Zj2WTg002ej3Aj1^Tg004Vj2VTg005cj1tTg006Cj1rTg006cj2NTg007Aj1pTg007_j1nTg008Jj2]Tg008mj2JTg00:;j1hTg00;ej2gTg00<Gj2LTg00<aj2fTg00=Mj3eTg00=lj4dTg0171j1cTg009Pj4QTg017Ok405Tg0180k304Tg003?k203Tg018Sk502Tg019?j4bTg019Zj2aTg01:Kj4XTg01:ij3`Tg01;Lk200Tg001Kj6~Tg003\R3j2_Tg01;jj2{Tg01<Mj3yTg01<jl<uTg01=Oj2STg01>1j2FTg00PEj1CTg01>Kj1sTg01>ij2qTg01?Jj3MTg01@3j2\Tg01@\j3oTg01A?j4vTg00@5j7[Tg01Ajj6wTg00^Ej7mTg00;Aj8lTg001ij2zTg01BNj2kTg01Bkl<|Tg01CPlB}Tg01D6j3YTg01D_j2jTg00UOk301Tg01EKj7iTf2R4f1R5'4f0R6'2p=7g00BXR7g00C6R87A6p=9AA756p=51486p=1P4g00@YR9g00A8R:P:g00AXR;P7P5g00_EP6CQg00B8R<F[p=3P5P9P:P:P;P6Ewp=>P4P9P:P:P;P5P6Fmp=8f3R=P9P:P:P;P4P5P6Glp=6P5P9P:P:P;P6P<F[p=E1z86p=B1k86p==P7g011eR<P7P7P2f4R2P1P=g01EoP4P5P6M<|p=RP<P<P<P7P7P7g01F\P1P1P1P3g01G<f5R3P2P=P4P5P6MB}p=x1\76p=@AY7569Y74p=;AY756p=Ug00CTR>g01G_,j5<016p=?P7P5g00ELP6CQp=HP4P9P:P:P;P5P6Fip=Tg00DgR9#P%K9R?#KR@#K#K#P,4677620656%O9RA#PRB%05RC%OA#O#O#PRD,4C371GCB#9'2P0%04R0140D57B1G0B#9%Z=R0#I%0=RC1<CBRE':'5%DE,W0%DC5A<'2P6%02RC14CD57B%03/GB#9f6RC#0R0/<BRE#1RF14E0RGP0PB1V0BRH%10%1BRIf8RJ#0RK/GB#1[[RLp-0RM%t>RN%r>R>1N75RO%p7RP%n7RQ1]7BRR1J79RS53Q1>Q=58QRT%h:R:1]78RU=3QSC61gQ;R;P6P4g00F3RVg00FSRW'L1f64=AVWdAe785CdRWb3b4b5X17W0A7B65RV%15[^17^0MP614KDPKP=O3RXb2b6PHPLPNP>%c7RYPPP7PUg00D@PRCQ,EQP;PWb3b4b5%BBP6b2b6RZH05P0PBP0PZPHPLPNP>POPPPQPTP:B047RS93QSC6P;PWb3b4b5X17X0M203B5,45\V^17^0MPXb2b6I02Cb12FGf7RG#0RF1<FBRX':RV#DRT#IRO/5V%DXRL,WTRH%DFRZ5A<R[P7PV1<KB,:K,56XM71L7VR\PO1VFB%1Ff9RO#0R]/GB#1\I[1aKB%1Kf:R^#0R_/<BR`#1Ra\I[PNP>P71N74RbP5PYCXPPPQ1>Q21J7ARY=3QS58QP:A`7SY93QUC6P;PWb3b4b5X17X77X0M1456,241:54#1[^17^77^0MP6PaP`P_P=O4b2b6bH-00VE~P[%=VR[%=XR_'_Ra%=FR4'5P<P7%^<P1%^7%I5%I6'5AA<561{563yXL<X8<PHPaPTP[P6X87R[%=6X87RTPVPVP\DRPLP_P[PTPXPX1L7XDRExPZP4P[PTPFPF1L7FDRM<u1S8F%BF154F'2%9497F8'F%=KP71<]BR],S8%B]%=]RK/5]'2%9K97]8'F%=`P7f;R`#0R]1<]B':R],S8%B]%=]RK/5]'2%9K97]8'Ff<R]#0RK1<KB':#=P7f=RK#0RF/VB%1Ff?RF#0/GB#1\I[f>#0R4/aB%14f@#0R4/<BRT#1R[\I[g00YcRZ#CRX#CR_#CRL#CR\#CRV#CRa#@RH%@\R\%s9,q7R9%@LRL5M7R1%@XRX1\7ZRZ3;3;%Ca#@Ra%@VRV;;XAM79VAM79\?;LZRL'URX,UH%@_=;1Z9;V\A;\1ZRZ,UVAM79H?;VLA;aHZ/?N'?,?X'?'?'?'?'?P>P7PbP5P71N72P=1N73CXCXPPPQPQ%KA,J7RA93QUP:PQA3QURP:1J7@R@93QUC6C6P:PQ1>QGA`7A@RP,HS,EQ58QA3QPU1HSU,EQ58Q5TQP:PQ1>QJ1HY@,EQ58QA3Q@U1HYU,EQ58Q5TQP:PQ1>QO1J7?R?/HA,EQ58QA3QAU1>Q^58Q5TQP:PQ1>Q`A3Q@A58QP:PQA3QRA1>Q]58QP:Ao7SY/H?,EQC6C6C6C6C6C6P;PWb3b4b5X17X77X?7X@7XA7X0MX:MX;MX<MX=MX>M%1=%1C\I[1:23RI,55,2C%9597I8'F15=C,2J14C8R8%9='2'F153C,2^128`'F14JG,2KA7BJF1_CG/5J[[[[[[^17^77^?7^@7^A7^0M^:M^;M^<M^=M^>MP6144DP[%9G%B4%BT1:4T#BPTP4PGP3P=P5P2PCPJPOP`OAb2bIbJbPbDbObCbNbBCvCbb9%ZCRC#I1:0E'5%DE,WC%D05A<'2eWGWFP5P6O2n2001000000121000000b9WEXK7o"). Qed.

Section RegDrain.
Variables (Σ : rtsA) (m m' : mem) (c : Z) (W : list ivl) (mfa' : Z) (ws' : list word).
Hypothesis HG : geo_ok Σ.
Hypothesis Hc : 1 <= c <= 31.
Hypothesis HR0 : reg_rep (l_SB (lay Σ)) c (pr Σ c) m.
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono asegs m m'.
Hypothesis HWs : disjoint_from W (shad (rb (l_SB (lay Σ)) c + ClassSize c * Z.of_nat (length (r_st (pr Σ c)))))
                   ((r_muser (pr Σ c) - ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) / 8).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation R := (rinfo (RIS_of (l_SB (lay Σ))) c).
#[local] Notation r := (pr Σ c).
#[local] Notation au := (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))).

Lemma cd_reg_drain : forall (l : list Z),
  ri_lock m' R 0 -> ri_core m' R (Z.of_nat (length (r_fl r ++ skipn (dh_keep c) l))) mfa' au (r_muser r) ->
  (exists rand exh pad nal nfr r0 r1 r2 r3, ri_tail m' R rand exh pad nal nfr r0 r1 r2 r3) ->
  fl_arr m' SB c ws' -> 4 * Z.of_nat (length ws') = mfa' -> firstn (length (r_fl r ++ skipn (dh_keep c) l)) ws' = map (cpw c) (r_fl r ++ skipn (dh_keep c) l) ->
  reg_rep SB c (dh_reg c r l mfa') m'.
Proof using HG Hc HR0 MU WM HWs.
ltac2:(KReplay.run1 (kr_t_RT_drain_cfast ()) ["RegDrain"] "p'0h01Hh12Hah24__x1h31ch47__arithh54__ffh67__sat10h77__sat11h87__sat12h97__sat13h:7__sat14h;7__sat15h<7__sat16h=7__sat17h>6__sat9h?8__varmaph@5__withA4__x2hB4__x3hC4cstrhD5cstr0hE2_HhF3_H0hG1ihH2wshI3_H1hJ4__p1hK4__p2hL4__x4hM4__x5hN3exhhO3nalhP3nfrhQ3padhR2r0hS2r1hT2r2hU2r3hV4randhW3AU0hX2B1hY2B2hZ2B3h[2B4h\2FLh]2G1h^2G2h_2G3h`2G4ha2G5hb2G6hc2G7hd2G8he2HRhf3Hfwhg3Hwshh2LKhi2RChj2RThk3SHUhl4STSHhm3STUhn2W1ho2W3hp3_H2hq7__sat18hr1lhs2sti002stht1zi011np%0p&0p;1p;2p;3p;6p;;p;4p;7p;9p;8p101HKp4p710g001KR0p4p710p8g006Cj1LTg01Iik10dTg01K8k10FTg01LHk103Tg01M]k20cTg01O1j3oTg01PGj2JTg00foj1OTg00h?k10>Tg00iWj3STg00olj19Tg01QUk10bTg00e_j1XTg01Rmj2BTg003?j2@Tg00c5j1pTg01SMj6WTg00IAj1:Tg00Ifj1lTg00JDj1jTg00KIl;iTg01Tcj2<Tg01U=j4]Tg00MEj18Tg00oMj3ITg01VRk104Tg01W_j4MTg002ej34Tg01X;j4sTg01YLj1dTg01Z]j2|Tg003\j26Tg01[nj4aTg01]<j1uTg015]j2eTg0049j2wTg01^Jj1vTg01_^j4bTg01`oj3qTg00[^R1j20Tg01b@k40XTg01cUk10WTg005Gj21Tg00\aj2KTg012Dj15Tg01dfk20UTg01f7k20TTg01gMk10STg01h`k10PTg01j1k10OTg01kFk10NTg01lYk10MTg01mkk10ITg01o<j2mTg001ij2GTg01>1k20HTg020Nj2`Tg014Fk10GTg00H<j2kTg00Jgk10ETg016:k10DTg021\j3cTg022:k20CTg0000j3_Tg022\k10?Tg005cj1ZTg023ok30=Tg002Ej2^Tg024Fk10<Tg025\k10;Tg0271k10:Tg028Gk209Tg029ej1gTg019Zk208Tg00\9j2RTg00]>j3QTg004Vk206Tg006cj2PTg007Ak105Tg007_k107Tg008Jj2TTg008mj2HTg00:;k102Tg00;ek201Tg00<Gk20@Tg00<ak200Tg00=Mk30ATg00=lk40BTg02:Jj4~Tg019?j4?Tg00?[j4}Tg00PEj1YTg01@3j2UTg01D6j3\Tg01D_k20JTg00UOk30KTg0171k10LTg01:Kj4VTg0180j3{Tg01@\j3zTg02;5j7yTg02<Qk30QTg01:ik30RTg009Pj4nTg017Ok40VTg02=ik20aTP0k60`Tg02?Bm90_Tg02@_k60^Tg00j5j4rTg00a=k30]Tg00lbk40[Tg00@5j7tTg01Ajk60\Tg00^Ek70ZTg00;Ak80YTg00BXR0f1R2f0R340]p=E1B03p=A%:3#:p=N1<03p=;A4023p=Ff2R41023'0p=7f6R5f5R6f4R7f3R8P4P2H0[P3Csp=3g00C6R9/G3p=C%:3#:#:#:p==1193p=2A4039p=[P4g00@YR:g00A8R;P;g00AXR<P0P2g00_EP3Cng00B8R=Ftp=>P2P:P;P;P<P3J0\p=fP4P:P;P;P<P2P3K0Zp=hP8P:P;P;P<P4P2P3L0Yp=DP2P:P;P;P<P3P=Ftp=x%L0R=p,2m'R:p,2ΣR>$0dR?$0FR@$03p,1cRA+0cRB;o9S00P:PB1J>ARC#ORD&0>ARE=S02'E#A#9p,4mfa'RF&0bARGg02B8RH%XCRI'BRJ#9RK'@RL%pCRMEWg00DgRN#:RO#:RP#:RQ#NRR#:RS#l#jRT%lQ#jRU%LURVP:PBf8RWf7RXP5P6P7P8P4P2P3M;iXU0#;XT0#;XS0#;XR0#;XP0#;XO0#;XQV'<XNU'<XVT'<RYP:P@PAp,3ws'RZC]S01%8PR[1BTZR\#9R]'@/FFS02%LTR^AS0E6,EDR_#A=ITZP0PT&04AR`P_CM34p,3HR0P@PAPCp,1mR_CsP1Ao_B9S03P_PB%ADRa#9Rb%dCRcPLPMEWS04P_PBPWPXP5P6P7P8P4P2P3M;iXU0#;XT0#;XS0#;XR0#;XP0#;XO0#;XQV,<VXNU,<UXVT,<TS05P_P@PAP3C]1BT3#9,@[RV/FcAITa3P0PTP`PDCM54^37XH^,<^S06g00XRRaP_1|@ARX/6LRd16XMS07CaS08PaP_%udRe1eMLRf%8QRQ'wRg#vRhCbS09Aq@A_S0:'0S0;'0S0<'0S0='0S0>'0S0?P@PAPAPCPWPFP:F3P3Q03Q0?P1Q04Q0>P@PAPAPCf<S0@PFP:F3P3Q04Q0>P1Q05Q0=P@PAPAPCf@PFP:F3P3Q05Q0=P1Q06Q0<P@PAPAPCfDPFP:F3P3Q06Q0<P1Q08Q0;P@PAPAPCfHPFP:F3P3Q08Q0;P1Q09Q0:P@PAPAPCfLPFP:F3P3Q09Q0:P>p,2HGRWPAp,2HcRiH0X&0W?Rj/1XS0A%8ORk%8RRR'KRl,6XRm%5P#:#5#8RP,KkRn,6@Ro'1S0B20U@ARpg02CJRq'6/1mS0Cg02D\Rm,6X/FpS0D'0S0E'0S0F'0P1Q0AQ0FP@PAPAPCfQPFP:F3P3Q0AQ0FP1Q0BQ0EP@PAPAPCfUPFP:F3P3Q0BQ0EP1Q0CQ0DP@PAPAPCfYPFP:F3P3Q0CQ0D20T>W%5O#5Rp#N#8Rr,KkRsg02F0'6&0S?Rt'1S0G%5p#5S0H#8Rp,KkRu,1tS0I%CjS0J%NS#=RS#=Rv#=#5#:#N#5#=#=#=#8,6jRw/1tS0Kg02G=/1jS0L11j@S0M%8S,6o/1wS0Ng02HQ/1jS0O'0S0P'0S0Q'0S0R'0S0S'0S0T'0S0U'0P1Q0GQ0UP@PAPAPCf^PFP:F3P3Q0GQ0UP1Q0IQ0TP@PAPAPCfbPFP:F3P3Q0IQ0TP1Q0JQ0SP@PAPAPCffPFP:F3P3Q0JQ0SP1Q0KQ0RP@PAPAPCfjPFP:F3P3Q0KQ0RP1Q0LQ0QP@PAPAPCfnPFP:F3P3Q0LQ0QP1Q0MQ0PP@PAPAPCfrPFP:F3P3Q0MQ0PP1Q0NQ0OP@PAPAPCfvS0VPFP:F3P3Q0NQ0OPW&0P>P1&0O?S0W&0N>S0X&0M>&0I>'0R?'0S0YP@PAPAPCf{PFP:F3P3Q0WQ0YP1Q0XP?P@PAPAPCp+01@PFP:F3P3Q0XP1%8NRW/13Rw%5NS0Z#5S0[#5S0\#5#8Ro,13'0RS1J>2Rt,m2[^30S0]1G3W1Go3+0Hg00n:g02Ik74t[^301`>2Rx#A#9&0G2'1%Ot,Ex,k0%23Rt1J>4#XRy,BH#9,G3'0&0EHRz&0D3R{9cHyg02K;-0CHR|34'0XG0=_0x37\S^30g00F3RS&0?>g02LM34Rx1`>3%Z054=^30[g011e11W2112o'0AcHy2=4z|%941`>81J>8#O'E60=0[[]G^30%LH1J>3#X%ZH34^30\x3737S0^P@PAPAPCp+01DPFP:F3\?P3Q0]Q0^P4PAPiO21mACP1%2M11Mm'0S0_g02LmRm,^M#[S0`11LMRx16LG,GM%2c11cq'01^cm#[1@[b/1c1k0D1G3K,0tAcHI{=4z|'0XG0=_0DPHp-0R|P3g00^iRz&0<3/63/1G&0;3$0:,FA57wRwPwPzn01100000400101011010100XsH=_HI1Kko,1L'0373737Ro'0Rw'0S0aP@PAPAPCp+01IPFP:F3P3Q0_Q0aP1Q0`PwP@PAPAPCp+01MPFP:F3P3Q0`P1PxPoP@PAPAPCp+01QS0bPFP:F3P3PGPK209Ai11RG%8v,1GS0c'01^GRRv#[S0d'0%g\R\%2]R]%gJRJ%2KRi208fQR1%2f%2Q%2g[[R{1RkPRt%CkRc%2P%Cn[[Rb%2kR[AQkP2VzW1RP%2n\z^1[Rn1RkpRm%2p%Cu[\cRqAQkp2VzX1[Rp%2u\z^1[Ru1RkrR>%2r%Cs[\cRyAQkr2VzX1[Rr%2s\z^1[Rs1RkRRW%2RR=%Cl[\cRcAQkR2VzX1[Rk%2l\z^1[R[206GR%2G%2v\=[g00CTR=#ZRv%L=Rz1P02&050Rl&070R}1T0R1H0NRN5>}1f}85h}1f}75h}&02;R;1T09R~=>}NCD201}<R<P3P4g00FSS0e-0@S20034Q0e54SdB0A092H0BR9b5b?b@X20XJ|XK|11R3/02/04%22[^20^J|^K|P3Q0dQ0cPGf=O4b4b>b6b7b8b9b:b;b<b=bqbDbCb0PJC~%2LQ00P:PBp+01US0c9S0E,EDR|#ARR#9PFPLPMEWS0dP:P@PAP3C]RL1FVFp+01V9S0E,EDRD#A=IT3P0PTP`PDCM54^37XH^S0e,<^S0fPaP:PdQ07CaS0gPaP:PePhCbS0hAq@A:RE'0S0i'0S0j'0S0k,0YRS'0p+01TQ0dPSp+01SPYQ0kp+01RQ0fQ0jP^Q0ePZQ01Q02AITRZP0PTP`P|CM54^RR'0Q0bQ02PRp+01Pp+01OC?C?C}Q0gQ0iP_P:PdQ07fzp,2WMS07P\P]PJPiP1P{PtPbPPPnPmPqPpPuP>PyPrPsPWPcPkP[g00YcRR#YRZ#YRS#Y#Y,U01U0S1U0Z1U0R5\05\05\0g01G_+0J>0K=vPzP01P04S0iP2P0&0L0R=P8P0P=P71P06CVCVCVPlP}1H0OQ0Z,H05{0RO9>}~P;P}Q0\,H09>}OP;P}Q0H#5#5#N#5#=#=#=Tg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg012Dg00IAg012Dg012Dg012Dg012Dg012Dg012Dg00IAg00DgO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Tg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg00IAg012Dg00IAg012Dg012Dg00IAg00IAg00IAg00IAg012Dg00DgO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#8RR,T0RZQ0[,H0RS5>}P;P}A>}SNP;Az0NO9>}ZCDCDCDCDP<P9b5b?b@X20XA0XB0XL0XM01@24RZ#21@48R4/1611R611581@65,67,1R[[[[^20^A0^B0^L0^M0P3PMPjPKPGPXQ0@f>Rjf`f}O9b4b>b6b7b8b9b:b;b<b=bDbCg02N>/1deFyQ0hPEPap,1WRdP_P:PePhQ0Vp,2MUP0PgB0Qde3Xt0p,3HWs1BUh#9PfPQP\P]PJPiP1P{PtPbPPPnPmPqPpPuP>PyPrPsPWPcPkP[PvPzP0Q0iP21P08CVPlP}A>}ONP;B0R0NO9>}~CDP<P9b5b?b@X20XA0XB011Z31e24#2[^20^A0^B0P3PKPGPMPjO4b4b>b6b7b8b9b:b;b<b=bDbCP\P]PJPiP1P{PtPbPPPnPmPqPpPuP>PyPrPsPWPcPkP[PvPzP=PlP0P~g00D@1T0QCn,x}P<P9b5b?b@%CQP3b4b>b6b7b8b9b:b;b<b=bDbCH0V-0agJ0`N90_P_P:P@PAfuQ07J0^C?C?C?C?C?C?Q00P:PBPMPFPIP|CrR|#O#A#9%d|%X|,BH#9,@GRG%p|R|EWPMPFPIPDCrRD#d,FV%ODRD#A=IT3P0PTP`PDCM54^57LXH^,<^PaP:16XGR^16X|CaPaP:%u^1e|G/wQ#vCb;7E57Y37eP@PAPAPCQ0cPFP:F3ebWXFoXoxP2P3O2n2001000000121000000X0wWEP2P3O2n2011000000121000000W0WnP2P3O2n2011000000121000000b0XI?WFWeP2P3O2n2001000000121000000W0P2P3O2n2001000000121000000W0WEP2P3O2n2001000000121000000b0WdWcP2P3O2n2001000000121000000W0WbP2P3O2n2001000000121000000W0WaP2P3O2n2001000000121000000W0W`P2P3O2n2001000000121000000W0W_P2P3O2n2001000000121000000W0W^P2P3O2n2001000000121000000W0W]P2P3O2n2011000000121000000b0W[WZP2P3O2n2001000000121000000W0WYP2P3O2n2001000000121000000W0WXP2P3O2n2001000000121000000b0WlWkP2P3O2n2001000000121000000W0WmP2P3O2n2001000000121000000W0WpP2P3O2n2001000000121000000W0WIP2P3O2n2011000000121000000W0WFP2P3O2n2011000000121000000W0WEP2P3O2n2011000000121000000b0WfWgW\WjWiWhWro"). Qed.

End RegDrain.

Section CFast.
Variables (Σ : rtsA) (m : mem) (c : Z) (i : nat) (st : ckst) (lo : Z)
  (ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis HG : geo_ok Σ.
Hypothesis HA : ARTc (set_st Σ c i CkIdle) m.
Hypothesis Hc : 1 <= c <= 31.
Hypothesis Hi : nth_error (r_st (pr Σ c)) i = Some st.
Hypothesis Hinit : ca_init Σ = true.
Hypothesis HRW : reg_wf c (pr Σ c).
Hypothesis Hcl : Forall (fun x => 0 <= x < Z.of_nat (length (r_st (pr Σ c)))) (ca Σ c).
Hypothesis ST : stk asegs m lo (bv_unsigned sp).
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLO2 : lo + 0x400 <= bv_unsigned sp.
Hypothesis HSP : bv_unsigned sp <= 2 ^ 47.
Hypothesis MI : mem_inv asegs m.
Hypothesis Hlive : live_wf Σ.
Hypothesis Hdep : depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ)).
Hypothesis HQB : Forall (fun b => exists j, nth_error (r_st (pr Σ 24)) j = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σ)) 24 j) (ql Σ ++ qg Σ).
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation AB := (p_abeg (l_SB (lay Σ)) c i).
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation P := (pc_addr (l_T (lay Σ)) c).
#[local] Notation R := (rinfo (RIS_of (l_SB (lay Σ))) c).
#[local] Notation r := (pr Σ c).
#[local] Notation mc := (MaxCount c).
#[local] Notation nf := (Z.of_nat (length (r_fl (pr Σ c)))).
#[local] Notation cd_ms := (cd_msD Σ c i ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
#[local] Notation cd_post := (cd_postD Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc).

Lemma cf_small : forall x, In x (ca Σ c) -> 0 <= x * ClassSize c / 16 < 2 ^ 31.
Proof using Hc HRW Hcl.
ltac2:(KReplay.run1 (kr_t_RT_drain_cfast ()) ["CFast"] "p'0h01Hh14__x1h24__x2h37__arithh44__ffh57__sat12h67__sat13h78__varmaph85__with94cstrh:4__x3h;4__x4h<1xh=2Hah>2_Hh?3CS1h@3CS2hA2HxhB3W11hC2W3hD2X1hE2X2hF3_H0hG3_H1hH3_H2hI3_H3hJ3_H4hK3_H5hL3_H6hM3_H7hN1ihO2sti002sti011np%0p&0p;2p;3p;1p;6p;4p;5p;7p;8g020Nk20?Tg023ok30>Tg01PGj2tTg00e_j1iTg01Rmj2`Tg00olj1[Tg0000j3OTg02OYj3pTg02P;j6mTg001ij26Tg01QUj1dTg00IAj19Tg00MEj1;Tg012Dj1ATg00\ak201Tg01o<j2zTg00c5j1vTg005Gj20Tg002Ej2MTg003?j22Tg003\j2ZTg01YLj1nTg00foj1lTg00H<j2kTg00Jgj1jTg016:j1hTg021\j3gTg022:j2fTg002ej3CTg00[^R0j21Tg024Fj1eTg025\j1cTg0271j1bTg028Gj2aTg015]j2RTg029ek10=Tg00\9k20<Tg00]>k30;Tg005ck10:Tg006Ck109Tg006cj2LTg007Ak108Tg007_k103Tg008Jj2@Tg008mj2KTg00:;k102Tg00;ek200Tg00<Gj2~Tg00<aj2{Tg00=Mj3yTg00=lj4xTg0171j1wTg01:Kj4GTg01:ij3YTg02PVj5uTg01>ij2XTg02QDj4sTg02Qej3rTg02RFj2qTg00PEj1>Tg01@3j2VTg02Roj2ETg01D_j2STg00UOj3TTg02SXj5oTg00Ifj1|Tg00]bj3}Tg0180j3BTg0049j2_Tg017Ok405Tg02T<k506Tg019?k407Tg009Pj4\Tg00@5j7]Tg00;Aj8QTg02Thj3HTg01D6j3DTg00C6R1f2R2'0f1R3f0R4'6'1p=31014p=:%94#9p=^1223/_4p=51013/14p=Wg00BXR5?C41p=N%94#9#9#9p=?P2g00@YR6g00A8R7P7g00AXR8P5P3g00_EP4C\g00B8R9F]p=7f3R:P6P7P7P8P2P3P4GQp=JP5P3g00D@P4C\p=IP3P6P7P7P8P4P9F]p=F1V54p=<AH534p=8AH5349H52p=PAH523=D54p=4AD5349D52p=Uf6R9P6P7P7P8f5R;f4R<P:P6P7P7P8P2P3P4GQGQp==AD534p>04p,2ΣR=p,1cR>+0?R?:0>54R@g02B8RA1t=>R=#iRB'`RC#[RD9344REX<5RF=O5?RGPFP3O1RH\@^<5R@[PG\@Ap5F?p,3HclP3P4EmPHP0%:2S00162D%d>RHg00DgRF#9R?#9R@#^RG#;RI55:RJ%;?RK%AF#A#A#AS01#;RL+01RM73JP4%:<S0216;Dp,3HRW1z>=P0%v=RJg02D\,0J'WS03g02LmRN,MJ#NRO12HDRP/0JRQ1ZPH,6JRR%n=RSg02CJ,0S'WRT1MSN#NRN%;@%l=R=,`5#['2/0SRS1k5=RU%jA%h49gABg02K;,fA3C,1EXN5=O5=R=PAp-0P4g00^iRE%;FRV/04%e4/Z4/0H%c4#b9C5>'1'1RWPWPEn01100000400101011010100XOA=OABRB10PMRP'1RA'1RW'1RX'1RY'1RZ'1R['1R\'1R]'1S04f8S05?5HIR^?3^MP4Q03Q04P0POP]f<?5HIR^?3^MP4P0PQP\f@?5HIR^?3^MP4P0PRP[fD?5HIR^?3^MP4P0PTPZfH?5HIR^?3^MP4P0PNPYfL?5HIR^?3^MP4P0PSPXfP?5HIR^?3^MP4P0PUPWfT?5HIR^?3^MP4P0P=PAfX?5HIR^?3^MP4P0PBPPf\?5HIR^?3^MP4p,2Hc,a>%9GRG#;R>/0HR^%9GRG#^#?#?S06#;,0HR_'1R`1MH>#NRa'1P0P`Pafa?5HIRb?3bMP4P0P^P_fe?5HIR0?30M\aP4fhR01RDVRbPH&0=CRC%:DRc20<KLRd161K%:L161M[[Re%:KRfB0;KL3VEW=RL%:M\ES07^=fREg00CTRg$0:Rh&09gRi1L53&085Rj&035Rk1@5>S081K5FRl57k&027Rm1@51Rn=7klS09CJ200k8RoP4P2g00F3Rpg00FSRq'~1{42=CpqdAy513CxRqb4b7b8X1510>4%:3[^15P4PHP9O2b3b5b6b9PCPcPdPePLPEPhPiP51L52P3%w5RpCGS0:PjPk1K5?Rr,Il,FkPm1@5VRs9Y5r97klCJPoPqb4b7b8X15X2516431R2V,03[^15^25P4PDflffO3b3b5b6b9Du120HRt12bH'0PCPcPdPePLPEP51X5VPF1X51Cs9r5@,q5RFg00YcRb#>Ru#>Rv#>Rw#>Rx#<Ry%<wRw%<vRv1V5bRb,8FRz%;G,E5RG%>xRx#>#<R{;Py18{w18{b1E5>R{18vvR|%<uRu%<xRx18{xR}54w'8AP{uu54G3454G54G3U54F54F34g01G_RG'S=TghPiP5P51L5:P2PpCGP3P51L5<P<PpCGCGS0;PjPkPk1@5KR~97knPmPkPkP6P7P7P8DoPmQ01#|9}5~R~97knF=PmPk1K5@R@97knS01PmPkAB5lrRlAY5@s=B5r57kPmPkQ08=7krRsPmPkAB5r@R@=7k~RrPmPk%A?,K597k@R@Pm1Il~,FkS08F=F=F=PoPqb4b7b8X15X25X:5X;5Q07\f%::122:1R<V/2:'010><12;9RV/0Mf7Rf,29R?Q05'016?M[[[[[[^15^25^:5^;5P4PJPDPHfmR?P3P:P<Pff>R8f[R7O:b3b5b6b9b016tMfi/2HRt/_IR6#:166MPtPIPCPcPdPePLPEQ06#?#?#?#?#;,E5R618{u94yuRu/8w18ww1E5KA4yx},8vAP6bw-04|345Uz94Fu34/SG=TghPiQ0;PjPkQ01PmPkPsPmPkPrPmPkP@PmPkQ09PmA7knlCJF=F=PoPqb4b7b8X15X25X:5X;5Q0010>212:</0M12<;/09Q02%:V[[[[[^15^25^:5^;5P4PJPDPHP?P:PfP8P7P0O9b3b5b6b9PCPcPdPePLPEPhPiPpPj1@5IRp,In,FkPoPqb4b7b8161IP4b3b5b6b9R1H05PtPIPMP1PCPcPdPePLPEPhPiQ0:PjPkQ08PmAB5p~,Il,FkCJPoPqb4b7b8X15X251243/6M123212IM'6[^15^25P4PHP?P<O3b3b5b6b9I06H07b0X>aX@_X?^P3P4O2n2001000000121000000X0`P3P4O2n2001000000121000000b0XBPXMBP3P4O2n2001000000121000000X0AXL=P3P4O2n2001000000121000000X0WXKUP3P4O2n2001000000121000000X0XXJSP3P4O2n2001000000121000000X0YXINP3P4O2n2001000000121000000X0ZXHTP3P4O2n2001000000121000000X0[XGRP3P4O2n2001000000121000000X0\XCQP3P4O2n2001000000121000000X0]XFOP3P4O2n2011000000121000000W0W>P3P4O2n2011000000121000000b0WEWDP3P4O2n2001000000121000000b0WAX<5o"). Qed.

Theorem cd_fast_evt : Z.of_nat (length (ca Σ c)) = mc -> 4 * (nf + mc / 2) <= r_mfa r -> evt asegs (cd_post (recp Σ c i)) cd_ms.
Proof using HG HA Hc Hi Hinit HRW Hcl ST HLO HLO2 HSP MI Hlive Hdep HQB.
  intros Hfull Hfast.
  pose proof (cd_geo Σ HG) as (HT & HSB & TSEP & G1 & G2 & G3 & G4). unfold SHB in G1. unfold kHighShadowEnd in G4.
  pose proof (cd_slot Σ c i st HG Hc Hi) as (P1 & P2 & P3).
  pose proof (MaxCount_range c Hc) as (MC1 & MC2). pose proof (ClassSize_range c Hc) as ((CS1 & CS2) & CS3).
  pose proof (dh_keep_eq c Hc) as (KP1 & KP2).
  assert (Hmc2 : 1 <= mc / 2 /\ mc / 2 <= 8 /\ mc - mc / 2 + mc / 2 = mc).
  { clear - MC1 MC2. split; [apply Z.div_le_lower_bound; lia|]. split; [apply Z.div_le_upper_bound; lia | lia]. }
  pose proof HRW as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11). unfold kFaCap, kUMap, kUserCap in *.
  pose proof (dg_consts L m (proj1 HA)) as (IC & MMG & TC & PS & STS & UB).
  pose proof IC as (IC1 & IC2).
  apply (proj1 (rwc_app asegs m _ [C8 (Z_to_bv 64 SB)] [C8 (Z_to_bv 64 0xffffffff); C8 (Z_to_bv 64 (RIS_of SB))])) in IC1.
  destruct IC1 as (SBC & _). cbn [cells_size csize Nat.add Z.of_nat] in SBC.
  pose proof (cd_pc Σ m c i HA Hc Hinit) as (chs & PC & CHS & Hchs & Hfch). rewrite Hfull in PC.
  destruct (fl_c8_of_stk m (cstat_alloc T) ltac:(apply (dk_stk_within m _ _ _ _ STS); unfold cstat_alloc; [lia | lia | pose proof HT as (X & _); lia]))
    as (stj & STJ).
  pose proof (cd_reg Σ m c i HA Hc) as (LK & RC & (rand & exh & pad & nal & nfr & q0 & q1 & q2 & q3 & RT) & (ws & FL & Hws & Hfw) & STU & SHU & STSH).
  apply ri_tail_norm in RT.
  pose proof (dk_rb Σ HG c Hc) as (B1 & B2 & B3 & B4).
  pose proof (dk_auser Σ HG c Hc) as AU.
  assert (HTT : T + 4096 <= SB \/ SB + 2 ^ 37 + 4096 <= T) by (destruct TSEP as (_ & _ & _ & _ & X & _); exact X).
  pose proof HT as (T1 & T2 & T3 & T4 & T5). unfold img_hull_lo, img_hull_hi in T5.
  assert (HTS : T + 4096 <= SHB \/ 2 ^ 44 + SHB <= T) by (destruct TSEP as (_ & _ & _ & _ & _ & _ & _ & X & _); unfold kHighShadowEnd, SHB in *; lia).
  unfold cd_msD.

  eapply evt_cut; [apply (cdealloc_drain_A_spec ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             F fc m (l_ACEIL L) T c AB mc (ClassSize c) lo)|].
  1: exact Hc. 1: exact PC. 1: lia. 1: lia. 1: exact HT. 1: exact ST. 1: exact HLO. 1: clear - G3 G4 HLO; unfold kHighShadowEnd in *; lia.
  1: clear - HLO2; lia. 1: exact HSP. 1: clear - P1 P3 G3 G2 Hc; lia. 1: exact MI.
  intros ms1 (t0a & t1a & t2a & a6a & a7a & t3a & t4a & t5a & t6a & m1 & junk & -> & MU1 & WM1 & MI1 & PC1 & FR1 & FR2 & ST1).
  assert (Esp1 : bv_unsigned (Z_to_bv 64 (usp - 112)) = usp - 112) by (apply unsigned_lit; lia).

  assert (DJ1 : forall a n, 0 <= n -> (a + n <= P \/ P + 4 <= a) -> (a + n <= usp - 112 \/ usp <= a) -> disjoint_from [(P, P + 4); (usp - 112, usp)] a n).
  { intros a n Hn X1 X2. cbn [disjoint_from]. first [ clear - Hn X1 X2; repeat split; lia | split; [lia|]; split; [lia | exact I] ]. }
  assert (Hsp48 : lo <= usp - 1024) by lia.
  pose proof (rw_cells_transport asegs _ m m1 _ _ LK MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)) as LK1.
  pose proof (rw_cells_transport asegs _ m m1 _ _ RC MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)) as RC1.
  pose proof (rw_cells_transport asegs _ m m1 _ _ RT MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)) as RT1.
  pose proof (u32arr_transport asegs _ m m1 _ _ FL MU1 WM1 ltac:(apply DJ1; [lia | unfold pc_addr, fa, rb in *; lia | unfold fa, rb in *; lia])) as FL1.
  pose proof (u32arr_transport asegs _ m m1 _ _ CHS MU1 WM1 ltac:(apply DJ1; [lia | rewrite Hchs; cbn; lia | unfold pc_addr in *; rewrite Hchs; cbn; lia])) as CHS1.
  pose proof (rw_cells_transport asegs _ m m1 _ _ STJ MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr, cstat_alloc in *; lia)) as STJ1.
  pose proof (rw_cells_transport asegs _ m m1 _ _ (proj1 IC) MU1 WM1 ltac:(apply DJ1; cbn; unfold i_spacebeg, g_instance, pc_addr in *; lia)) as IC11.
  pose proof (rw_cells_transport asegs _ m m1 _ _ (proj2 IC) MU1 WM1 ltac:(apply DJ1; cbn; unfold i_premapped, g_instance, pc_addr in *; lia)) as IC21.
  pose proof (rw_cells_transport asegs _ m m1 _ _ SBC MU1 WM1 ltac:(apply DJ1; cbn; unfold i_spacebeg, g_instance, pc_addr in *; lia)) as SBC1.
  assert (MMG1 : mm_gcells m1).
  { destruct MMG as (X1 & X2 & X3 & X4 & X5).
    split; [exact (rw_cells_transport asegs _ m m1 _ _ X1 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia))|].
    split; [exact (rw_cells_transport asegs _ m m1 _ _ X2 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia))|].
    split; [exact (rw_cells_transport asegs _ m m1 _ _ X3 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia))|].
    split; [exact (rw_cells_transport asegs _ m m1 _ _ X4 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia))|].
    exact (rw_cells_transport asegs _ m m1 _ _ X5 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia)). }

  eapply evt_cut; [apply (rta_fast_spec (Z_to_bv 64 drainhalf_retB) (Z_to_bv 64 (usp - 112)) gp (Z_to_bv 64 tpA) t0a t1a t2a (Z_to_bv 64 P)
                             (Z_to_bv 64 (cacheT T)) a6a a7a (Z_to_bv 64 INST) (Z_to_bv 64 c) (Z_to_bv 64 AB) s5 s6 s7 s8 s9 s10 s11
                             t3a t4a t5a t6a F fc m1 (l_ACEIL L) SB c R (usp - 104) (cstats T) (P + 16) (mc - mc / 2) (mc / 2) nf (r_mfa r)
                             (ClassSize c * Z.of_nat (length (r_st r))) (r_muser r) ws chs rand exh pad (bv_unsigned (Z_to_bv 64 nal))
                             (bv_unsigned (Z_to_bv 64 nfr)) (bv_unsigned (Z_to_bv 64 q0)) (bv_unsigned (Z_to_bv 64 q1))
                             (bv_unsigned (Z_to_bv 64 q2)) (bv_unsigned (Z_to_bv 64 q3)) lo)|].
  1: exact HSB. 1: exact Hc. 1: reflexivity. 1: lia. 1: lia. 1: lia. 1: exact Hfast. 1: exact Hws. 1: lia. 1: exact Hchs.
  1: unfold pc_addr in *; lia.
  1: pose proof (bv64_range nfr); pose proof (bv64_range q0); lia.
  1: exact (conj IC11 IC21). 1: exact MMG1. 1: exact LK1. 1: exact RC1. 1: exact RT1. 1: exact FL1. 1: exact CHS1.
  1: rewrite Esp1; exact ST1. 1: exact HLO. 1: clear - G3 G4 HLO; unfold kHighShadowEnd in *; lia. 1: rewrite Esp1; lia.
  1: rewrite Esp1; lia. 1: exact MI1.
  intros ms2 (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & m2 & -> & MU2 & WM2 & MI2
              & LK2 & RC2 & RT2 & FL2 & ST2).
  rewrite Esp1 in ST2.
  rewrite (ret_pc_even drainhalf_retB); [| unfold drainhalf_retB; lia | reflexivity].

  assert (DJ2 : forall a n, 0 <= n -> (a + n <= R \/ R + 128 <= a) -> (a + n <= fa SB c \/ fa SB c + kFaCap <= a) ->
            (a + n <= usp - 320 \/ usp - 112 <= a) -> disjoint_from (rta_tail_W (Z_to_bv 64 (usp - 112)) SB c R nf (mc / 2)) a n).
  { intros a n Hn X1 X2 X3. unfold rta_tail_W. rewrite Esp1. cbn [disjoint_from].
    assert (4 * (nf + mc / 2) <= kFaCap) by (unfold kFaCap; lia). unfold kFaCap in *.
    first [ clear - Hn X1 X2 X3; repeat split; lia | split; [lia|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia | exact I] ]. }
  assert (HPT : P + 80 <= R \/ R + 128 <= P) by (unfold pc_addr, rinfo, RIS_of in *; lia).
  assert (HPF : P + 80 <= fa SB c \/ fa SB c + kFaCap <= P) by (unfold pc_addr, fa, rb, kFaCap in *; lia).
  pose proof (rw_cells_transport asegs _ m1 m2 _ _ PC1 MU2 WM2 ltac:(apply DJ2; cbn; unfold pc_addr, rinfo, RIS_of, fa, rb, kFaCap in *; lia)) as PC2.
  pose proof (u32arr_transport asegs _ m1 m2 _ _ CHS1 MU2 WM2 ltac:(apply DJ2; rewrite ?Hchs; cbn; unfold pc_addr, rinfo, RIS_of, fa, rb, kFaCap in *; lia)) as CHS2.
  pose proof (rw_cells_transport asegs _ m1 m2 _ _ STJ1 MU2 WM2 ltac:(apply DJ2; cbn; unfold cstat_alloc, rinfo, RIS_of, fa, rb, kFaCap in *; lia)) as STJ2.
  pose proof (rw_cells_transport asegs _ m1 m2 _ _ SBC1 MU2 WM2 ltac:(apply DJ2; cbn; unfold i_spacebeg, g_instance, rinfo, RIS_of, fa, rb, kFaCap in *; lia)) as SBC2.
  pose proof (rw_cells_transport asegs _ m1 m2 _ _ FR1 MU2 WM2 ltac:(apply DJ2; cbn; unfold rinfo, RIS_of, fa, rb, kFaCap in *; lia)) as FR12.
  pose proof (rw_cells_transport asegs _ m1 m2 _ _ FR2 MU2 WM2 ltac:(apply DJ2; cbn; unfold rinfo, RIS_of, fa, rb, kFaCap in *; lia)) as FR22.

  eapply evt_mono; [apply (cdealloc_drain_B_spec sp gp (Z_to_bv 64 tpA) t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b s5 s6 s7 s8 s9 s10 s11
                             t3b t4b t5b t6b F fc m2 s0 s1 s2 s3 s4 ra junk (l_ACEIL L) T SB c AB (mc - mc / 2) mc (ClassSize c) lo chs stj)|].
  1: exact Hc. 1: exact P1. 1: exact P2. 1: exact SBC2. 1: exact PC2. 1: lia. 1: lia. 1: lia. 1: exact CHS2. 1: exact Hchs. 1: exact STJ2.
  1: exact HT. 1: exact HSB. 1: exact FR12. 1: exact FR22. 1: exact ST2. 1: exact HLO. 1: clear - G3 G4 HLO; unfold kHighShadowEnd in *; lia.
  1: clear - HLO2; lia. 1: exact HSP. 1: exact MI2.
  intros ms3 (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & stj' & -> & MU3 & WM3 & MI3
              & PC3 & CHS3 & _ & _ & ST3).
  unfold cd_postD. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m3. split; [reflexivity|].

  assert (MU : munch (W_CD T SB c usp) m m3).
  { apply (munch_trans _ m m1 m3); [eapply munch_weaken; [|exact MU1] | apply (munch_trans _ m1 m2 m3); eapply munch_weaken; [|exact MU2| |exact MU3]].
    - unfold sub_fp, W_CD. cbn [outside]. intros x Hx. clear - Hx HLO2. repeat split; lia.
    - unfold sub_fp, W_CD, rta_tail_W. rewrite Esp1. cbn [outside]. intros x Hx.
      assert (4 * (nf + mc / 2) <= kFaCap) by (unfold kFaCap; lia). clear - Hx HLO2 H. unfold kFaCap in *. repeat split; lia.
    - unfold sub_fp, W_CD, cstat_alloc. cbn [outside]. intros x Hx. clear - Hx HLO2. repeat split; lia. }
  assert (WM : wmono asegs m m3) by exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 WM3)).
  assert (DJ3 : forall a n, 0 <= n -> (a + n <= P \/ P + 80 <= a) -> (a + n <= T + 2768 \/ T + 3168 <= a) ->
            (a + n <= usp - 160 \/ usp <= a) ->
            disjoint_from [(P, P + 4); (P + 16, P + 80); (cstat_alloc T, cstat_alloc T + 8); (usp - 160, usp)] a n).
  { intros a n Hn X1 X2 X3. cbn [disjoint_from]. unfold cstat_alloc.
    first [ clear - Hn X1 X2 X3; repeat split; lia | split; [lia|]; split; [lia|]; split; [lia|]; split; [lia | exact I] ]. }
  assert (HTR : T + 4096 <= R \/ R + 128 <= T) by (unfold rinfo, RIS_of in *; lia).
  assert (HTF : T + 4096 <= fa SB c \/ fa SB c + kFaCap <= T) by (unfold fa, rb, kFaCap in *; lia).
  pose proof (rw_cells_transport asegs _ m2 m3 _ _ LK2 MU3 WM3 ltac:(apply DJ3; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)) as LK3.
  pose proof (rw_cells_transport asegs _ m2 m3 _ _ RC2 MU3 WM3 ltac:(apply DJ3; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)) as RC3.
  pose proof (rw_cells_transport asegs _ m2 m3 _ _ RT2 MU3 WM3 ltac:(apply DJ3; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)) as RT3.
  pose proof (u32arr_transport asegs _ m2 m3 _ _ FL2 MU3 WM3 ltac:(apply DJ3; rewrite ?dest2_length, ?Hws; unfold pc_addr, fa, rb in *; lia)) as FL3.

  assert (Hk : (dh_keep c + Z.to_nat (mc / 2) = length (ca Σ c))%nat) by (rewrite KP2; lia).
  assert (Hfl : length (r_fl r ++ skipn (dh_keep c) (ca Σ c)) = (length (r_fl r) + Z.to_nat (mc / 2))%nat) by (rewrite length_app, length_skipn; lia).
  zhide.
  assert (HWs : disjoint_from (W_CD T SB c usp) (shad (rb SB c + ClassSize c * Z.of_nat (length (r_st r))))
                 ((r_muser r - ClassSize c * Z.of_nat (length (r_st r))) / 8)).
  { pose proof (shad_len (rb SB c + ClassSize c * Z.of_nat (length (r_st r))) (r_muser r - ClassSize c * Z.of_nat (length (r_st r)))
                  ltac:(unfold rb in *; lia) ltac:(lia) ltac:(unfold rb in *; lia)) as (SL1 & SL2).
    pose proof (fk_shad_le2 (rb SB c + ClassSize c * Z.of_nat (length (r_st r))) (r_muser r - ClassSize c * Z.of_nat (length (r_st r)))
                  ltac:(unfold rb in *; lia) ltac:(lia)) as SL3.
    pose proof (fk_shad_mono (rb SB c + ClassSize c * Z.of_nat (length (r_st r)) + (r_muser r - ClassSize c * Z.of_nat (length (r_st r))))
                  (rb SB c + kUserCap) ltac:(unfold kUserCap; lia)) as SL4.
    assert (Z.max 0 ((r_muser r - ClassSize c * Z.of_nat (length (r_st r))) / 8) = (r_muser r - ClassSize c * Z.of_nat (length (r_st r))) / 8)
      by (apply Z.max_r; apply Z.div_pos; lia).
    unfold W_CD. cbn [disjoint_from]. unfold pc_addr, rinfo, RIS_of, fa, rb, kFaCap, kUserCap, SHB in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia | exact I]. }
  assert (RR : reg_rep SB c (cdeal_reg c (ureg r i CkIdle) (ca Σ c)) m3).
  { rewrite (cdeal_reg_full c _ (ca Σ c) (cd_full_true c (ca Σ c) Hfull)).
    assert (Edh : dh_mfa c (ureg r i CkIdle) = r_mfa r).
    { unfold dh_mfa, dh_grow, dh_nf, ureg. cbn [r_mfa r_fl].
      destruct (Z.ltb_spec (r_mfa r) (4 * (Z.of_nat (length (r_fl r)) + MaxCount c / 2))); [lia | reflexivity]. }
    rewrite Edh. refine (reg_rep_ureg' _ c (dh_reg c r (ca Σ c) (r_mfa r)) i CkIdle m3 _).
    apply (cd_reg_drain Σ m m3 c (W_CD T SB c usp) (r_mfa r) (dest2 ws chs nf (mc - mc / 2) (Z.to_nat (mc / 2))) HG Hc
             (cd_reg Σ m c i HA Hc) MU WM HWs (ca Σ c)).
    - exact LK3.
    - rewrite Hfl. replace (Z.of_nat (length (r_fl r) + Z.to_nat (mc / 2))) with (nf + mc / 2) by lia. exact RC3.
    - exists rand, exh, pad, (bv_unsigned (Z_to_bv 64 nal)), (bv_unsigned (Z_to_bv 64 nfr) + mc / 2), (bv_unsigned (Z_to_bv 64 q0)),
        (bv_unsigned (Z_to_bv 64 q1)), (bv_unsigned (Z_to_bv 64 q2)), (bv_unsigned (Z_to_bv 64 q3)). exact RT3.
    - exact FL3.
    - rewrite dest2_length. exact Hws.
    - rewrite Hfl. rewrite <- KP1. apply (dest2_prefix (r_fl r) (ca Σ c) ws chs c (dh_keep c) (Z.to_nat (mc / 2)) Hfw Hfch Hk).
      + apply (Nat2Z.inj_le). rewrite Nat2Z.inj_add, Z2Nat.id by lia. lia.
      + exact cf_small. }
  assert (HP : pclass_rep T c (ca_init Σ) (cdeal_ca c i (ca Σ c)) m3).
  { rewrite Hinit. rewrite (cdeal_ca_full c i (ca Σ c) (cd_full_true c (ca Σ c) Hfull)). split.
    - rewrite length_app, firstn_length_le by lia. cbn [length]. replace (Z.of_nat (dh_keep c + 1)) with (mc - mc / 2 + 1) by lia. exact PC3.
    - exists (upd chs (Z.to_nat (mc - mc / 2)) (Z_to_bv 64 (compact_of SB c AB))). split; [exact CHS3|]. split; [rewrite upd_length; exact Hchs|].
      rewrite length_app, firstn_length_le by lia. cbn [length]. rewrite Nat.add_1_r.
      replace (Z.to_nat (mc - mc / 2)) with (dh_keep c) by (apply Nat2Z.inj; rewrite KP1, Z2Nat.id by lia; reflexivity).
      rewrite firstn_upd_snoc by lia. rewrite (cache_keep (ca Σ c) chs c (dh_keep c) Hfch ltac:(lia)), cpw_compact, map_app. reflexivity. }
  rewrite recp_set_rc, set_st_pr_same'.
  split; [exact (artc_rc Σ m m3 (W_CD T SB c usp) c i st (TZ_CD T c) lo usp HG Hc Hi (cd_TZ T c Hc) (cd_TZd T c Hc) HLO
                  (cd_cert Σ c lo sp HG Hc HLO2) HA Hdep HQB MU WM (cdeal_reg c (ureg r i CkIdle) (ca Σ c)) (cdeal_ca c i (ca Σ c))
                  ltac:(rewrite cdeal_reg_st; reflexivity) RR HP)|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact ST3|].
  exact (client_rc Σ m m3 (W_CD T SB c usp) c (TZ_CD T c) lo usp HG Hc (cd_TZ T c Hc) HLO ltac:(lia) (cd_cert Σ c lo sp HG Hc HLO2) Hlive MU).
Qed.

End CFast.
