(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZG_dview ZGp_drep ZA_kit ZAp_env Zp_dimgA ZGp_dkit Zp_defl_iface Zp_slowA_defs Zgp_defl_iface2A Zgp_defl_iface3A Zgp_rleA_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KRzUD.
Ltac2 kr_t_Zgp_rleA_kit () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<Zgp_rleA_kit5RINVAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:Zlib_iface7za_sameK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env5denvA00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_framesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zp_defl_iface6slow_WC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:rt_pres_fpc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<Zgp_rleA_kit4FRMAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep4dl_SC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState:cs_out_revC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Peano2le00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P;Zp_slow_kit3Box00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6ZA_kit7wclientI47Corelib4Init9Datatypes4prod00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_creditC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep7dchunksC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env7de_liveC47Corelib4Init5Logic6eq_indK47Corelib4Init9Datatypes4prod01K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7fs_sizeI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env8de_frameC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env6de_topC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A=Zp_slowA_defs=slowA_wclientC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep3DSTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep=zs_call_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4doutC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep3dinK46Stdlib9micromega5Tauto8GFormula04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8Zp_dimgA3haII47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:USTACK_TOPI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env6de_artC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env6de_lowc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<Zgp_rleA_kit=RINVA_wclientC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6ZA_kit<ART_of_munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6ZA_kit3zshC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep<dlayA_rangesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_wsC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_ApC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AhC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_hsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_AbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_lbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep6di_topC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_dkit;dlayA_sizesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep:dlay_belowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_zsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep8sh_apartC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_zwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_zpC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_zhC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_zbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_zSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7zlengthC56Stdlib6ZArith6BinInt1Z6of_natI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep7dio_sep00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_NIC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_NOC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5apartC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6ZA_kit:shad_rangeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadK46Stdlib9micromega6VarMap1t01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<Zgp_rleA_kit8RINVA_AMK47Corelib4Init5Logic3and01K46Stdlib9micromega7EnvRing5PExpr04C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7aclientC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9in_rangesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env<LIB_FP_rangeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4la_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4la_wC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4la_pC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4la_hC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4la_bC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env9denvA_retC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep3zb8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview8agree_ivC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>agree_iv_munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep:zb8_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>bytes_at_agreeI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Layout@K_HIGH_SHADOW_hiK46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_libiface6LIB_FPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8SEGTOP_AK47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8rt_afterC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>agree_iv_of_pwc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<Zgp_rleA_kit=za_same_transC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Zh_kit<aclient_monoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z4landC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z6shiftrC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=client_staticC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7in_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9in_fframeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface@in_fframe_shadowC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview>rw_cells_agreeC46Stdlib5Lists4List3revC47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep4outvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:Zlib_iface8in_chunkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waK47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P;Zp_slow_kit5unboxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep;outv_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZG_dview;u8arr_agreeC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C46Stdlib9micromega8ZifyInst7Inj_Z_Zc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<Zgp_rleA_kit5WINVRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env5de_miC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env6de_stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7ZAp_env6de_zshc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A<Zgp_rleA_kit:RINVA_walk".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Zp_slow_kit.Box.
Notation unbox := P.Zp_slow_kit.unbox.

Section KIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).

Definition FRMA (v0 v120 : word) : list cell := rleA_slots L flush v0 v120 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition RINVA (Σc : rts RT) (k : Z) (X : deflate_state) (m : mem) (v0 v120 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  za_same RT Σ0 Σc k /\ denvA RT Σc m L (sp_ + -256) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L rest0 lo sp_) me m /\ wmono asegs me m
  /\ rw_cells asegs m (sp_ + -256) (FRMA v0 v120)
  /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat /\ din asegs m L inp.

Definition RKA (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (v0 v120 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRA L sp_ gp (wz TP_A) x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 (RX29 L) x31) F (wz pc) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition RKI (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (v0 v120 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRA L sp_ gp (wz TP_A) x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 (RX18 L) (RX29 L) x31) F (wz pc) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition RKJ (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (v0 v120 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRA L sp_ gp (wz TP_A) x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 (RX18 L) x29 x31) F (wz pc) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition RKAret (T : TSet) (Σc : rts RT) (k : Z) (code : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (v0 v120 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -256)) gp (wz TP_A) x5 x6 x7 x8 x9 (wz code) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz RA_EPI) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Hypothesis LO : lo + ZA_RLE_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Lemma RINVA_wclient : forall Σc k X m v0 v120 zp1 zp2 zp3 zresv,
  RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv -> wclient (slow_W L rest0 lo sp_) (rt_live RT Σc) (rt_frames RT Σc) lo.
Proof.
intros until zresv. intros ((EL & EF & _ & _) & ENV & _). rewrite EL, EF.
  apply (slowA_wclient RT Σ0 L rest0 lo sp_).
  - intros c Hc. rewrite <- EL. exact (de_live _ _ _ _ _ _ ENV c Hc).
  - rewrite <- EF. exact (de_frame _ _ _ _ _ _ ENV).
  - exact ONO.
  - pose proof (de_top _ _ _ _ _ _ ENV). unfold USTACK_TOP in *. lia.
Qed.

Lemma RINVA_AM : forall Σc k X m v0 v120 zp1 zp2 zp3 zresv,
  RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv -> forall m', munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> ART RT Σc m'.
Proof.
intros until zresv. intros SI m' MU WM. pose proof SI as (_ & ENV & _).
  exact (ART_of_munch RT AF Σc m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM (RINVA_wclient _ _ _ _ _ _ _ _ _ _ SI)).
Qed.

Lemma RINVA_walk : forall Σc k X X' m m' v0 v120 v0' v120' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv ->
  munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (sp_ + -256) -> zsh asegs m' (dl_S L) 14 ->
  rw_cells asegs m' (sp_ + -256) (FRMA v0' v120') -> DST haI asegs m' L X' ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> dout asegs m' L rest0 (ds_strm X') ->
  Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  RINVA Σc k X' m' v0' v120' zq1 zq2 zq3 zqv.
Proof.
intros until zqv. intros SI MU WM MI STK ZSH FR ST ZS OUT ROOM. pose proof SI as (SAME & ENV & PRES & WMe & _ & _ & _ & _ & _ & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof IO as IO'. destruct IO' as [NI0 NO0 IMG _ _ _ _ _ _ _ _ _ _ _ _ _ SEPzo _]. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  split; [exact SAME|]. split.
  { apply (denvA_ret RT AF Σc Σc m m' L (sp_ + -256) lo 0 (slow_W L rest0 lo sp_) ENV ltac:(lia)).
    - split; [exact (RINVA_AM _ _ _ _ _ _ _ _ _ _ SI m' MU WM)| split; [exact MI| split; [exact WM| exact STK]]].
    - split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]].
    - intros a Ha Ho. apply MU. exact Ho.
    - intros x Hx. clear - Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (la_s _ _ LAY) as (_ & _ & _ & Is). pose proof (la_w _ _ LAY) as (_ & _ & _ & Iw). pose proof (la_p _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (la_h _ _ LAY) as (_ & _ & _ & Ih). pose proof (la_b _ _ LAY) as (_ & _ & _ & Ib). cbn [di_top haI] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split; [intros a Ha Ho; rewrite (MU a Ho); exact (PRES a Ha Ho)|].
  split; [exact (wmono_trans _ _ _ _ WMe WM)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT|]. split; [exact ROOM|].
  unfold din in *. pose proof IO as IO'. destruct IO' as [NI0' _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _ _].
  apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  eapply agree_iv_munch; [exact MU| lia| lia|]. clear - SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0'. unfold apart in *. unfold slow_W. cbn [disjoint_from]. lia.
Qed.
Lemma za_same_trans : forall (Σ1 Σ2 Σ3 : rts RT) a b, za_same RT Σ1 Σ2 a -> za_same RT Σ2 Σ3 b -> za_same RT Σ1 Σ3 (a + b).
Proof. intros Σ1 Σ2 Σ3 a b (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4). split; [congruence|]. split; [congruence|]. split; [congruence| lia]. Qed.

Lemma RINVA_call : forall Σc Σ' k k' X X' (m m' : mem) v0 v120 zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv (Wc : list (Z * Z)),
  RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv ->
  rt_after RT Σ' (sp_ + -256) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -256) Wc m m' ->
  (forall x, outside (slow_W L rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -256 <= x < sp_ -> outside Wc x) ->
  (forall x, dl_NO L <= x < dl_NO L + Z.of_nat (length rest0) -> outside Wc x) ->
  DST haI asegs m' L X' -> rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> cs_out_rev (ds_strm X') = cs_out_rev (ds_strm X) ->
  RINVA Σ' (k + k') X' m' v0 v120 zq1 zq2 zq3 zqv.
Proof.
intros until Wc. intros SI RA SAME' PRESc W1 W2 W3 ST ZS EO. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof IO as IO'. destruct IO' as [NI0 NO0 IMG SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ SEPzo _]. unfold sh_apart in SEPzo. unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (de_top _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -256) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -256) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (za_same_trans _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvA_ret RT AF Σc Σ' m m' L (sp_ + -256) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
    - intros x Hx. apply W1. clear - Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. apply W1. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (la_s _ _ LAY) as (_ & _ & _ & Is). pose proof (la_w _ _ LAY) as (_ & _ & _ & Iw). pose proof (la_p _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (la_h _ _ LAY) as (_ & _ & _ & Ih). pose proof (la_b _ _ LAY) as (_ & _ & _ & Ib). cbn [di_top haI] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split.
  { intros a Ha Ho. rewrite (PRESc a); [exact (PRES a Ha Ho)| |].
    - rewrite EL, EF. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp_); [exact Ha| auto| auto| lia].
    - apply W1. exact Ho. }
  split; [exact (wmono_trans _ _ _ _ WMe WM')|]. split.
  { apply (rw_cells_agree asegs m m' _ _ FR). apply AGc; [lia| |].
    - unfold FRMA, rleA_slots, slowA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRMA, rleA_slots, slowA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split.
  { unfold dout. unfold dout in OUT.
    assert (E : outv rest0 (ds_strm X') = outv rest0 (ds_strm X)) by (unfold outv; rewrite EO; reflexivity). rewrite E.
    apply (u8arr_agree asegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    destruct ONO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0; cbn; intros a Ha; lia|].
    apply AGc; [lia| lia|]. intros x Hx. split; [right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia]| apply W3; exact Hx]. }
  split; [rewrite EO; exact ROOM|].
  unfold din in *. apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct INO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia|].
  apply AGc; [lia| lia|]. intros x Hx. split; [right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia]| apply W1].
  clear - Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS. unfold slow_W. cbn [outside]. lia.
Qed.

Definition WINVR (mb : mem) (X : deflate_state) (m : mem) (v0 v120 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  munch (slow_W L rest0 lo sp_) mb m /\ wmono asegs mb m /\ mem_inv asegs m /\ stk asegs m lo (sp_ + -256) /\ zsh asegs m (dl_S L) 14
  /\ rw_cells asegs m (sp_ + -256) (FRMA v0 v120) /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.

Lemma WINVR_refl : forall Σc k X m v0 v120 zp1 zp2 zp3 zresv,
  RINVA Σc k X m v0 v120 zp1 zp2 zp3 zresv -> WINVR m X m v0 v120 zp1 zp2 zp3 zresv.
Proof.
intros until zresv. intros (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact (de_mi _ _ _ _ _ _ ENV)|]. split; [exact (de_stk _ _ _ _ _ _ ENV)|].
  split; [exact (de_zsh _ _ _ _ _ _ ENV)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT| exact ROOM].
Qed.

Lemma RINVA_of_WINVR : forall Σc k X X' mb m v0 v120 v0' v120' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  RINVA Σc k X mb v0 v120 zp1 zp2 zp3 zresv -> WINVR mb X' m v0' v120' zq1 zq2 zq3 zqv -> RINVA Σc k X' m v0' v120' zq1 zq2 zq3 zqv.
Proof.
intros until zqv. intros SI (MU & WM & MI & STK & ZSH & FR & ST & ZS & OUT & ROOM).
  exact (RINVA_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI MU WM MI STK ZSH FR ST ZS OUT ROOM).
Qed.
End KIT.
