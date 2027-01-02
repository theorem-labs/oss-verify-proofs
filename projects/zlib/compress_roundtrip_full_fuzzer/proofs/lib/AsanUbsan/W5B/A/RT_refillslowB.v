(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_refillslowB.v, from W5A md5                                  *)
(* w5a-carry (            ): A/RT_refillslowB.v, source md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* [comment removed for export] *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_leaves.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_setshadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_intalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_refill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_refill_ic.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_getfrom.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_getfrom_A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_popfree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_popfree_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_popfree_T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_mmapfixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_lists.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_getfrom_B1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malstate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_refillstmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_refillst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_refillwf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rfkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_refillart.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rfbytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_refillrun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_refillslow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_refillnew.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_refillslowB () := "K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib7Numbers7BinNums1Z02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rI35stdpp4base5NoDup00C35stdpp4base6ElemOfI35stdpp4base<list_elem_of00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew7rn_numsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass9ClassSizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7r_muserC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass8MaxCountC56Stdlib6ZArith6BinInt1Z3divC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_flC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst7rf_newcC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst6rf_mszC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst6rf_mfaC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew8rn_regwfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillwf9rf_reg_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt:refill_regC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6reg_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst7rf_slowC56Stdlib6ZArith6BinInt1Z6to_natC47Corelib5Lists7ListDef6repeatC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst5rf_flC47Corelib4Init3Nat3subC47Corelib5Lists7ListDef6firstnK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt9refill_caC47Corelib5Lists7ListDef5skipnC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5r_mfaI47Corelib4Init9Datatypes6option00C46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01I47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7ClassIDC47Corelib4Init3Nat3addC46Stdlib5Lists4List:length_appC46Stdlib5Lists4List=repeat_lengthC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Z2Nat2idC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass?ClassSize_rangeC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz04K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init5Logic3and01K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega3Op201c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowB7rsb_c31I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst00K:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8kUserCapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5kUMapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6kFaCapI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes3nat00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow7rr_svc1K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2rbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed9rmap_regsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState5MSsvcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_rfkit3W_RC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6RIS_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs5rinfoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2faC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs7pc_addrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs6cstatsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree:pfa_cells1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_tailC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3cpwC47Corelib5Lists7ListDef3mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5farunC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2caI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun7rf_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_lockC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_coreC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7shw_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6fl_arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun4rr_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4T_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun5rr_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs5SB_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun5rr_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun7rr_tsepC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs4tsepC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun6rr_uspC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun6rr_geoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow<rr_slow_numsC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst5rf_nfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs8round_faC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_geC47Corelib4Init5Logic5proj2C56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2<fl_c8_of_stkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2=stk_two_wordsK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew9shad_add8C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow<rr_slow_uwinC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew:shad_mono'C56Stdlib6ZArith6BinInt1Z7div_posC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7shad_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7shad_hiC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z8max_specC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_carveI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_getfrom_B1;gfa_B1_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree9umap_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState<unsigned_litC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_getfrom_B1;gfa_B1_specC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3mkRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState2MSC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_popfree_B8pfa_newcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_getfrom_B18gfa_B1_WC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_popfree_T5carveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_getfrom4destC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison3PCPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsI47Corelib4Init9Datatypes4prod00C46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses8or_morphC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBrw_cells_transportK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell02C46Stdlib6ZArith:ZArith_dec;Z_lt_ge_decC56Stdlib6ZArith6BinInt1Z2geI47Corelib4Init6Specif7sumbool00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans<pclass_avoidC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_transDpclass_rep_transportC56Stdlib6ZArith6BinInt1Z5max_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans9farun_lenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBbytes_at_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame9stk_wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame?stk_of_rw_cellsC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib5Arith8PeanoNat3Nat7add_0_rI46Stdlib;setoid_ring<Ring_polynom5PExpr00K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr05I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_mergeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_rfbytesAbytes_farun_splitC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_rfbytes>farun_of_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame=shw_rep_wmonoK47Corelib4Init5Logic2ex01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew9rr_newregC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7reg_repI47Corelib4Init5Peano2le00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6pchunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst<carve_prefixC47Corelib5Lists7ListDef3seqC46Stdlib5Lists4List3revC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst9rf_fl_lenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_getfrom;dest_lengthC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib5Lists4List9in_app_orC46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1K46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega5Tauto8GFormula01C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC46Stdlib5Lists4List6in_revC46Stdlib5Lists4List2InC46Stdlib5Lists4List:in_map_iffC47Corelib4Init5Peano2ltC46Stdlib5Lists4List6in_seqC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega=RingMicromega5Psatz01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst;dest_prefixC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit;all_coveredC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit>sub_fp_coveredC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;wmono_transC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun9rr_finishC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell05C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:pclass_repC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs8pc_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr6u32arrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS5nretAC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtK46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega;ZifyClasses5mkrelC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_splitK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula06K47Corelib4Init9Datatypes4prod01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC46Stdlib;setoid_ring<Ring_polynom:norm_substC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowB7rr_eff1C46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremC46Stdlib;setoid_ring8Ring_tac@ring_subst_niterC56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree9pfa_retB1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree>str_regiondataC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed=mmap_ecall_pcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_A8gfa_retPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_refill;refill_retBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s>kHighShadowEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hic:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowB7rb_numsK47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7USERWINC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison8PCP_stmtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison:PCP_framedK46Stdlib9micromega=RingMicromega3Op204I46Stdlib;setoid_ring<Ring_polynom3Mon00C46Stdlib5Lists4List8map_cons".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma rsb_idx_ok : forall (xi xs xl xk : Z), 0 <= xi < xl + xk -> 0 <= xs -> 0 <= xk -> xs * (xl + xk) <= 2 ^ 31 ->
  0 <= xi * xs / 16 < 2 ^ 31.
Proof.
intros xi xs xl xk Hi HS Hk HB.
assert (H1 : 0 <= xi * xs) by (apply Z.mul_nonneg_nonneg; lia).
assert (H2 : xi * xs <= (xl + xk) * xs) by (apply Z.mul_le_mono_nonneg_r; lia).
rewrite (Z.mul_comm xs (xl + xk)) in HB.
split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; lia.
Qed.

Section RfSlowB.
Variables (Σ : rtsA) (m : mem) (c lo : Z) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis HW0 : rt_wf0 Σ.
Hypothesis HA : ARTc Σ m.
Hypothesis Hc : 1 <= c <= 30.
Hypothesis Hca : ca Σ c = [].
Hypothesis HROOM : refill_room Σ c.
Hypothesis MI : mem_inv asegs m.
Hypothesis ST : stk asegs m lo (bv_unsigned sp).
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLO2 : lo + 0x400 <= bv_unsigned sp.
Hypothesis HSP : bv_unsigned sp <= 2 ^ 47.
Hypothesis Hslow : Z.of_nat (length (r_fl (pr Σ c))) < MaxCount c / 2.
(* road (c) step 4 (          ): the refill reveal at entry makes the post-refill class shadow visible *)
Hypothesis HGV : rf_vis Σ c m.
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation TCX := (l_TCX (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation R := (rinfo (RIS_of (l_SB (lay Σ))) c).
#[local] Notation r := (pr Σ c).
#[local] Notation S := (ClassSize c).
#[local] Notation au := (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))).
#[local] Notation mu := (r_muser (pr Σ c)).
#[local] Notation nf := (Z.of_nat (length (r_fl (pr Σ c)))).
#[local] Notation n := (MaxCount c / 2).
#[local] Notation P := (pc_addr (l_T (lay Σ)) c).
#[local] Notation msz := (rf_msz (pr Σ c) c).
#[local] Notation newc := (rf_newc (pr Σ c) c).
#[local] Notation WR := (W_R (l_T (lay Σ)) (l_SB (lay Σ)) c (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) (bv_unsigned sp)).

Lemma rsb_c31 : 1 <= c <= 31.
Proof using Hc.
ltac2:(KReplay.run1 (kr_t_RT_refillslowB ()) ["RfSlowB"] "h04__x1h17__arithh24__ffh38__varmaph45__witp;1p;2p;8p;3p;4p;7g0000j1ITg000Pj1HTg0010j2<Tg001Nj18Tg001lj1GTg002Wj14Tg0035j23Tg003Xj2;Tg004;j11Tg004`j19Tg005Ej1FTg005gj8ETg006Kj2BTg006mj2@Tg007Gj2?Tg0083j3>Tg008Mj3=Tg008lj4ATg009^j20Tg00::j27Tg00:Uj4CTg00;@j7DTg00;dj7:Tg00<HR0f1R1g00<ff0R2CCp=5P1g00=MR3g00=lR4P4g00>LR5P2g00>lFDp=2f2R6P3P4P4P5P1P2F:p=6g00?LR7#I%H71<01%80%G0R7P3P4P4P5g00@8R3#4R8,301;03R9'5,27R:%13#1#1R3#9#4R;,30,59,27567%F4%13#4R3,30,59,27967:GE1B75P2P6g00@]R7g00A=R5'@1?26=>75dg00A]==01CAb2b3b4X001082102;'710811013'7[^00P2p,1cp,2HcO2b1o"). Qed.

Definition rr_eff1 : SyscallEffect :=
  mkEffect (Z_to_bv 64 (rb (l_SB (lay Σ)) c + r_muser (pr Σ c))) []
    [(Z_to_bv 64 (rb (l_SB (lay Σ)) c + r_muser (pr Σ c)), Z_to_bv 64 (rf_msz (pr Σ c) c))].

Lemma rb_nums : 0 <= au /\ au <= mu /\ n <= nf + newc /\ 0 <= newc /\ newc * S <= mu + msz - au
  /\ 4 * (nf + newc) <= rf_mfa r c /\ S mod 8 = 0 /\ mu mod 8 = 0 /\ msz mod 8 = 0 /\ 1 <= n <= 8 /\ 32 <= S
  /\ au mod 8 = 0 /\ S * (Z.of_nat (length (r_st r)) + newc) <= 2 ^ 31 /\ S <= 65536.
Proof using HW0 Hc HROOM Hslow.
ltac2:(KReplay.run1 (kr_t_RT_refillslowB ()) ["RfSlowB"] "p'0h01Hh13W11h22_Hh33HWRh43_H0h54__x1h64__x2h74__x3h84__x4h94__x5h:4__x6h;1ni001nh<1zh=3CS2h>2E1h?2H0h@2H1hA2H2hB2H3hC2H4hD4Hc31hE2K1hF3K10hG3K11hH2K2hI2K3hJ2K4hK2K5hL2K6hM2K7hN2K8hO2K9hP3_H1hQ3_H2hR3_H3hS3_H4hT3_H5hU3_H6hV3_H7hW3_H8hX7__arithhY4__ffhZ6__sat8h[6__sat9h\8__varmaph]5__with^1ah_4cstrh`1iha1rhb2sti012stp%0p&0p;1p;2p;5p;4p;3p;6p;7p;8p100B;p4p7210p100Bgp4p710p8g00CER0p4p710R1p100CZR2p4p710p8P1P2p4p7210p8P1p100Cnp4p710p8g002Wj1>Tg009^j21Tg004;j1HTg00::R1j20Tg00DJk50ITg00F2k10=Tg00GWk200Tg00I6j1]Tg00JWj2<Tg00K7j16Tg00KWj28Tg00L4j1TTg00MXk10HTg004`j1=Tg00O<j2STg00OYj1cTg00Q:k20:Tg00Raj23Tg00S>j2~Tg00Tdj2yTg00UAj2wTg00Vgj29Tg00WGj2sTg00Wdj4aTg00YMj5qTg00[6j2pTg00\bj2OTg00^Ej5oTg00_lj1MTg00`Lj3kTg00`kj3jTg00aHj2hTg00bmj2gTg00cDj3fTg00ccj4eTg0083j35Tg000Pj1dTg00eGk20GTg00g2k30FTg00gPj6ITg00glj2ATg00hHk10DTP0k20BTg00ijk10ATg00jLk30@Tg00jjk20<Tg00kLj3bTg00kmk10;Tg00mPk109Tg00o2k108Tg010Uj2KTg010lk307Tg011Kk306Tg011mk203Tg012Pj2}Tg012nj2|Tg014Yj1{Tg015>j2_Tg015oj2UTg016Pj1xTg006mj2^Tg016ij3[Tg017Pj2WTg0195j2LTg019Vj4\Tg01:7j3YTg01:Xj1ETg01;7j3FTg01;`j1vTg01<>j2ZTg01<gj2uTg01=Sj2`Tg0000j1tTg01>?j3zTg0010j2JTg01>_j4NTg01?=j1rTg001Nk101Tg001lk102Tg0035j2XTg01?[k604Tg005Ek105Tg003Xj2CTg01@?j3QTg01@bj3VTg00:Uj4PTg00;dj7nTg006Kj2mTg007Gj2lTg008Mk30>Tg008lk40?Tg01AEj4RTg01A`k30CTg00;@j7iTg005gk80ETg00A]R0f0R2'1p=2f2R3f1R4'8/12p=4g00<HR5?520p=7%=2#=p=?1Z52p=@B0C542p=;P5P4g01BIP2CPp=GP4g00=MR6g00=lR7P7g00>LR8P2g00>lFip=:f3R9P6P7P7P8P3P4P2L0Ep=Bf6R:f5R;f4R<P9P3P4P2CRCRp=Dg01C0g00@8R=#>R>p,1cR?'1%H=R@#H#H#H#>RA,1?'0p,2ΣRBP?p,3HW0RCP2p,5HslowRDI0I&0=?REg01DZRF200B?RG#]RH'<RI#6RJ'8RK#2RL%TGRM,1KRN&0H?%==RO#>RP'SRQ%cG,<5#620:G?RR'3RS'1RT%2RRU1~G?RV,3MRW/yK94RERX%=ORY#>RZ1wG?R[74SRS%=YR\#>R],9ER^#7R_19M]#7RM19V]#7RV11>Q11Q]'0R`%?\R\#>Ra/1ERb'0Rc'0Rd'0Re'0Rf'0Rg'0Rh'0Ri'0Rj'0Rk'0P1PLPk19K]Rl#7S0013JR1sPARP54ES01%=\#?#?#?#?#?#>,1ER\'0S02'0S03,0bS04,0`S05,0VS06,0MS07,0_S08,0SS09,0XS0:,0US0;,0TS0<,0NS0=,0LRAP2P1PNPjPAP2P1PTPiPAP2P1PUPhPAP2P1PXPgPAP2P1PSPfPAP2P1P_PePAP2P1PMPdPAP2P1PVPcPAP2P1P`PbPAP2PGP?fYRmPBP?PCPmCap,5HROOMDq1pG?Rm,O?PGP?fZRnPBP?PCPnCaPDDog01F=RDPWP[g01GaR[%MRRW5kFRn9jFHRC1hG?RB,<5%MQ'gRQ=f5BCeRo75mRp%d520GG?B0F5QB35RQ'0P1PpPQPAP2PDPm1O?2XaDP;PoP4EI1O?oRDP2PDP1%ToRD#2g01ID,1D'0S0>g01JiRm,9D#7RB%]oRG,<F#6Rq,8ERr/1DRs13rE,ADRD&0DoRt#2g01LK,1t'0Ru19tm#7Rm%coRo,<5#6=4ZtRt20B5oRZ%221A2q'0&0AF%M2:0@FG20<F[35'0X`5=b5oRoPFp-0P2g01MnRq11>2&0;2/32/1E&092$08955?'0'0RvPvPqn01101000400101001010000XbF=bFGRG11rPRr'0Rq'0Rv'0Rw'0Rx'0Ry'0Rz'0R{'0R|'0R}PAP2Q0>P1PBP|PAP2P1PsP{PAP2P1PDPzPAP2P1PuPyPAP2P1PmPxPAP2P1PtPwPAP2P1PZPvPAP2P1PoPqPAP2P1PGPrPAP2g01NJR~1<FC%62=4EPX;~P21<FnS0?,KIRCB07FHnEI%6C=4EPP~Q0?1KI2#6=4EPX;~P2PWB06F[WEI1KIW#6R[=4EPP5P[A4E2PX<5P2%6WR[,3JRF203IWEIA4EFPP5P[13J2=4EPX<5P2PRf|,}REIQ01p+01N,|?10b\R?19Ea#7Ra'0P1P?PaPAP2P1PbP\PA\aP2PLQ0=p+01SPNQ0<p+01OPTQ0;p+01KPUQ0:p+01GPXQ09p+01CPSQ08f~P_Q07fzPMQ06fvPVQ05frP`Q04fnPbQ03fmQ00Q02%{I%2J1_K]%2]RI%2lRA[\L1_E]%2E%2^R1\I[1UK]%7]RI#xRR1SK]RP,8]/3l955K[g01Nig01OO'^1A0]eR[9[K]1Al],0Ag01P5RA1WK]RKePK1UE]1SE]RK,8]/3^955E\RA[E][1A^],01PA1WE]RAePAg00?LRAP51L5>P=1L50R>C\9Y5OR1g01PQR[#ERR#ERF#ERW#ER~#ERC#@5F5%v=,L5Rn%@FRF5F5%@RRR9F511Z5[R[';';';P5PnP=P>C\9Y5OR>%EC#@5F5%@~%@WAF5>F';';';1;R[g01Q0'u'`'`%tA3z%dAP5P51J5<P31J5:CNP4P51J5;P9%r5CNCN&015&025RAPAPAP6P7P7P81X5]R[1X50RR'G,:AJ04R>&057RF1C5YRY%=@,C59Q5[1C5ORW5V5'G,:ACBPFPAPAP6P7P7P8P5PRg00<f1C5=R=CP,:AP5P=g01Q\P[CP,:AFnPFPAPAP>PF1C5@9Q5Y%HO,C59Q5[=V5='G,:ACBPFPA1GWR,:APF1G=R,:ACBCBCBCB1mA8P2P3g00@]RAg00A=R8'^1l23=5A8dB0>504H0?bYb\b]X55X65X75X85X95X:5g01RC\IRI18]:/33955<[%241A4]'018:;f7,8]/39555\I%7<R<P<[[[[^55^65^75^85^95^:5P2PKPPPEPJP^PlP9P;P:p+01EO:bXQ00ebCbBbAb@b?b0bZb[b_Q01P\f9P4CRFDFDFDFDFDFDX4aX=\X2bP4P2O2n2001000010121000000X0?P4P2O2n2001000010121000000b0b1b1b1b1X1rXWGP4P2O2n2001000010121000000X0qXVoP4P2O2n2001000010121000000X0vXUZP4P2O2n2011000010121000000X0wXTtP4P2O2n2011000010121000000X0xXSmP4P2O2n2011000010121000000X0yXRuP4P2O2n2011000010121000000X0zXQDP4P2O2n2011000010121000000X0{XPsP4P2O2n2011000010121000000X0|X4BP4P2O2n2011000010121000000X0}W2P4P2O2n2011000010121000000b0b3X2QX>pP4P2O2n2001000010121000000b^b3XGbXF`P4P2O2n2001000010121000000X0cXOVP4P2O2n2001000010121000000X0dXNMP4P2O2n2001000010121000000X0eXM_P4P2O2n2001000010121000000X0fXLSP4P2O2n2001000010121000000X0gXKXP4P2O2n2001000010121000000X0hXJUP4P2O2n2001000010121000000X0iXITP4P2O2n2001000010121000000X0jXHNP4P2O2n2001000010121000000X0kXELP4P2O2n2001000010121000000b0bDo"). Qed.

Lemma rr_slowB1 : 4 * (nf + newc) <= r_mfa r -> forall ms, rr_svc1 Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc ms ->
  evt asegs (rf_post Σ c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m) (nretA ms rr_eff1).
Proof using HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP Hslow HGV.
intros Hmfa ms Hsvc.
pose proof rsb_c31 as Hc31.
pose proof (rr_slow_nums _ _ HW0 Hc HROOM Hslow) as (S1&S2&S3&S4&S5&S6&S7&S8&S9&S10&S11).
pose proof (rr_slow_uwin _ _ HW0 Hc HROOM Hslow) as UW.
pose proof (rr_SB _ HW0) as HSB.
pose proof (rr_geo _ HW0) as (G1&G2&G3&G4&G5&G6&G7&G8&G9&G10&G11&G12&G13). pose proof (rr_T _ HW0) as HT. pose proof (rr_tsep _ HW0) as HTS.
pose proof (rr_lo _ _ HW0 HLO) as HLOH.
pose proof (rr_usp _ _ _ HW0 HLO HLO2 HSP) as (U1&U2&U3).
pose proof (rr_regwf _ _ HW0 Hc) as HWF.
pose proof rb_nums as (N1&N2&N3&N4&N5&N6&N7&N8&N9&N10&N11&N12&N13&N14).
destruct Hsvc as (t0'&t1'&t2'&a6'&t3'&t4'&t5'&t6'&m1&gjunk&junk&ws&chs1&rand&exh&pad&nal&nfr&q0&q1&q2&q3&Ems&MU&WM&MI1&PF&RWC&LK&CORE&TAIL&(Hna1&Hna2)&Hpad&FL&Hws&Hpre&CHS&Hchl&IC&TC&PS&ST1&SHW&STU&BYT&RWF&PCC&PCJ).
subst ms.
assert (Esp : bv_unsigned (Z_to_bv 64 (usp - 32)) = usp - 32).
{ apply unsigned_lit. pose proof (bv_unsigned_in_range 64 sp) as Hr. unfold bv_modulus in Hr. cbn [Z.of_N] in Hr. lia. }
pose proof (rf_slow (pr Σ c) c Hc31 HWF Hslow) as [Hrr _].
assert (Rmu : r_muser (refill_reg (pr Σ c) c) = mu + msz) by (rewrite Hrr; reflexivity).
pose proof SHW as SHW0.
destruct SHW as [SHW1 SHW2].
rewrite Rmu in SHW1. rewrite Z.min_l in SHW1 by (unfold USERWIN in *; lia).
assert (Esh : shad (rb SB c + (mu + msz)) = shad (rb SB c + mu) + msz / 8).
{ replace (rb SB c + (mu + msz)) with ((rb SB c + mu) + 8 * (msz / 8)) by lia. apply shad_add8. }
assert (SHa : stk asegs m1 (shad (rb SB c + mu)) (shad (rb SB c + mu) + msz / 8)).
{ rewrite <- Esh. eapply stk_sub; [exact SHW1 | apply shad_mono'; lia | lia]. }
destruct (stk_carve asegs m1 _ _ (Z.to_nat (msz / 8)) SHa ltac:(lia)) as [_ (shj & SHJ)].
replace (shad (rb SB c + mu) + msz / 8 - Z.of_nat (Z.to_nat (msz / 8))) with (shad (rb SB c + mu)) in SHJ by lia.
assert (W0 : exists w0, rw_cells asegs m1 (T + 2792) [C8 w0]).
{ apply fl_c8_of_stk. eapply stk_sub; [exact ST1 | lia | lia]. }
destruct W0 as [w0 W0].
assert (W1 : exists mm0 md0, rw_cells asegs m1 (T + 2872) [C8 mm0; C8 md0]).
{ apply stk_two_words. eapply stk_sub; [exact ST1 | lia | lia]. }
destruct W1 as (mm0 & md0 & W1).
eapply evt_cut.
{ eapply (gfa_B1_spec PCP PCP_stmt PCP_framed (Z_to_bv 64 refill_retB) (Z_to_bv 64 (usp - 32)) gp t0' t1' t2' a6'
    (Z_to_bv 64 P) (Z_to_bv 64 n) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1 (l_ACEIL L) SB c R (P + 16) n nf
    (r_mfa r) au mu msz (shad (rb SB c + mu)) (msz / 8) T TCX mm0 md0 w0 shj ws chs1 rand exh pad nal nfr q0 q1 q2 q3 lo gjunk).
  all: rewrite ?Esp.
  all: try assumption.
  all: try reflexivity.
  all: try (unfold pc_addr; lia).
  all: try (split; assumption).
  all: try (exact Hmfa).
}
intros ms' PO.
destruct PO as (t0b&t1b&t2b&a1b&a2b&a3b&a4b&a5b&a6b&a7b&t3b&t4b&t5b&t6b&m2&->&MU2&WM2&MI2&LK2&CORE2&TAIL2&FL2&CHS2&RZ&SA2&TT2&(w2&W2)&MMG&TC2&PCP2&ST2).
unfold gfa_B1_W in MU2. rewrite Esp in MU2. rewrite Esp in ST2.
assert (WMt : wmono asegs m m2) by (eapply wmono_trans; [exact WM | exact WM2]).
assert (Emfa : rf_mfa (pr Σ c) c = r_mfa (pr Σ c)).
{ unfold rf_mfa. destruct (Z.ltb_spec (r_mfa (pr Σ c)) (4 * (rf_nf (pr Σ c) + rf_newc (pr Σ c) c))); [exfalso; unfold rf_nf in *; lia | reflexivity]. }
assert (SHR : forall x, 0 <= x -> x <= 2 ^ 47 -> SHB <= shad x /\ shad x <= 2 ^ 44 + SHB).
{ intros x H1 H2. split; [apply shad_lo; exact H1 | apply shad_hi; exact H2]. }
assert (Ebm : shad (rb SB c + mu) = shad (rb SB c + au) + (mu - au) / 8).
{ replace (rb SB c + mu) with ((rb SB c + au) + 8 * ((mu - au) / 8)) by lia. apply shad_add8. }
assert (SBpos : 0 <= SB) by (unfold K_HIGH_SHADOW_hi in *; lia).
assert (UW2 : USERWIN <= 2 ^ 32) by (unfold USERWIN; lia).
assert (Hfa : 4 * (nf + pfa_newc au mu msz S) <= 2 ^ 29) by (apply (Z.le_trans _ (r_mfa (pr Σ c))); [exact Hmfa | lia]).
assert (MW : munch WR m m2).
{ eapply munch_trans; [exact MU|]. eapply munch_weaken; [|exact MU2].
  pose proof (SHR (rb SB c + au) ltac:(unfold rb in *; lia) ltac:(unfold rb in *; lia)) as Q1.
  pose proof (SHR (rb SB c + (mu + msz)) ltac:(unfold rb in *; lia) ltac:(unfold rb in *; lia)) as Q2.
  pose proof (SHR (rb SB c + mu) ltac:(unfold rb in *; lia) ltac:(unfold rb in *; lia)) as Q3.
  pose proof (shad_mono' (rb SB c + mu) (rb SB c + (mu + msz)) ltac:(lia)) as Q4.
  pose proof (shad_mono' (rb SB c + au) (rb SB c + mu) ltac:(lia)) as Q5.
  pose proof (shad_mono' (rb SB c + (mu + msz)) (rb SB c + 2 ^ 32) ltac:(unfold rb in *; lia)) as Q6.
  unfold W_R, pc_addr, rinfo, RIS_of, fa, rb in *.
  unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB, kHighShadowEnd, USERWIN in *.
  solve_sub_fp. }
replace (ret_pc (Z_to_bv 64 refill_retB)) with (Z_to_bv 64 refill_retB) by (symmetry; apply ret_pc_even; unfold refill_retB; [lia | reflexivity]).
pose proof (rf_slow (pr Σ c) c Hc31 HWF Hslow) as [_ HcaEq].
destruct HWF as (V1&V2&V3&V4&V5&V6&V7&V8&V9&_).
assert (SHW' : shw_rep SB c (refill_reg (pr Σ c) c) m2) by (eapply shw_rep_wmono; [exact SHW0 | exact WM2]).
assert (STX : stk asegs m2 (rb SB c + au) (rb SB c + (mu + msz))).
{ eapply stk_merge with (mid := rb SB c + mu); [eapply stk_wmono; [exact STU | exact WM2] | | lia].
  pose proof (stk_of_rw_cells asegs _ _ _ RZ) as SR. simpl in SR.
  eapply stk_sub; [exact SR | lia | ]. rewrite ?Nat.add_0_r, Z2Nat.id by lia. lia. }
assert (BYX : bytes_at asegs m2 (shad (rb SB c + au)) (farun ((mu + msz - au) / 8))).
{ replace ((mu + msz - au) / 8) with ((mu - au) / 8 + msz / 8) by lia.
  apply bytes_farun_split; [lia | lia |]. split.
  - eapply bytes_at_transport; [exact BYT | exact MU2 |].
    unfold farun. rewrite repeat_length. rewrite Z2Nat.id by lia.
    pose proof (SHR (rb SB c + au) ltac:(unfold rb in *; lia) ltac:(unfold rb in *; lia)) as Q1.
    pose proof (SHR (rb SB c + mu) ltac:(unfold rb in *; lia) ltac:(unfold rb in *; lia)) as Q3.
    unfold pc_addr, rinfo, RIS_of, fa, rb in *. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB, kHighShadowEnd, USERWIN in *.
    dsolve_all.
  - rewrite <- Ebm. apply farun_of_cells; [lia | exact SA2]. }
destruct (rr_newreg _ _ HW0 Hc31 Hslow m2 ws LK2 ltac:(rewrite Emfa; exact CORE2)
   ltac:(exists rand, (Z_to_bv 8 0), pad, (nal + n), nfr, q0, q1, q2, q3; exact TAIL2) FL2 ltac:(rewrite Emfa; exact Hws) Hpre STX BYX SHW') as [REGX NEW].
assert (PCC2 : pc_cells m2 P 0 (MaxCount c) (ClassSize c)).
{ unfold pc_cells. eapply rw_cells_transport; [exact PCC | exact MU2 | exact WM2 |].
  unfold pc_addr, rinfo, RIS_of, fa, rb in *. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB, kHighShadowEnd, USERWIN in *.
  pose proof (SHR (SB + c * 2 ^ 32 + au) ltac:(lia) ltac:(lia)) as Q1.
  pose proof (SHR (SB + c * 2 ^ 32 + mu) ltac:(lia) ltac:(lia)) as Q3.
  pose proof (SHR (SB + c * 2 ^ 32 + (mu + msz)) ltac:(lia) ltac:(lia)) as Q2.
  dsolve_all. }
assert (PCJ2 : forall j, 1 <= j <= 31 -> j <> c -> pclass_rep T j true (ca Σ j) m2).
{ intros j Hj Hne. eapply pclass_rep_transport; [apply PCJ; assumption | exact MU2 | exact WM2 |].
  unfold pclass_avoid.
  unfold pc_addr, rinfo, RIS_of, fa, rb in *. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB, kHighShadowEnd, USERWIN in *.
  pose proof (SHR (SB + c * 2 ^ 32 + au) ltac:(lia) ltac:(lia)) as Q1.
  pose proof (SHR (SB + c * 2 ^ 32 + mu) ltac:(lia) ltac:(lia)) as Q3.
  pose proof (SHR (SB + c * 2 ^ 32 + (mu + msz)) ltac:(lia) ltac:(lia)) as Q2.
  destruct (Z_lt_ge_dec j c); dsolve_all. }
assert (RWF2 : rw_cells asegs m2 (usp - 32) [CB 8 junk; C8 s1; C8 s0; C8 ra]).
{ eapply rw_cells_transport; [exact RWF | exact MU2 | exact WM2 |].
  unfold pc_addr, rinfo, RIS_of, fa, rb in *. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB, kHighShadowEnd, USERWIN in *.
  pose proof (SHR (SB + c * 2 ^ 32 + au) ltac:(lia) ltac:(lia)) as Q1.
  dsolve_all. }
assert (Elen : length (rf_fl (pr Σ c) c) = (length (r_fl (pr Σ c)) + Z.to_nat newc)%nat)
  by (unfold rf_fl; rewrite length_app, length_rev, length_map, length_seq; reflexivity).
assert (Hcp : firstn (length (rf_fl (pr Σ c) c)) (carve ws (nf + newc) au S (Z.to_nat newc)) = map (cpw c) (rf_fl (pr Σ c) c)).
{ assert (HL : (length (r_fl (pr Σ c)) + Z.to_nat newc <= length ws)%nat) by lia.
  pose proof (carve_prefix (r_fl (pr Σ c)) ws (length (r_st (pr Σ c))) (Z.to_nat newc) c Hpre HL) as Hcp0.
  assert (Etot : Z.of_nat (length (r_fl (pr Σ c)) + Z.to_nat newc) = nf + newc) by lia.
  rewrite Etot in Hcp0. rewrite Elen. exact Hcp0. }
assert (CHX : exists chs', u32arr asegs m2 (P + 16) chs' /\ length chs' = 16%nat /\ firstn (Z.to_nat n) chs' = map (cpw c) (refill_ca (pr Σ c) c)).
{ eexists. split; [exact CHS2|]. split; [rewrite dest_length; exact Hchl|].
  rewrite HcaEq.
  assert (Ebase : nf + pfa_newc au mu msz S - n = Z.of_nat (length (rf_fl (pr Σ c) c) - Z.to_nat n))
    by (change (pfa_newc au mu msz S) with newc; lia).
  rewrite Ebase.
  apply (dest_prefix (rf_fl (pr Σ c) c) (carve ws (nf + newc) au S (Z.to_nat newc)) chs1 c _ (Z.to_nat n) Hcp).
  - lia.
  - lia.
  - intros i Hin. unfold rf_fl in Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + rewrite Forall_forall in V9. specialize (V9 i Hin) as (Vi & _).
      clear - Vi N4 N11 N13. apply (rsb_idx_ok i S (Z.of_nat (length (r_st r))) newc); lia.
    + rewrite <- in_rev, in_map_iff in Hin. destruct Hin as (j & Ej & Hj). rewrite in_seq in Hj.
      subst i. clear - Hj N4 N11 N13. apply (rsb_idx_ok _ S (Z.of_nat (length (r_st r))) newc); lia. }
eapply (rr_finish Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP
   t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b m2 junk MW WMt MI2 REGX CHX PCC2 PCJ2 NEW RWF2 ST2).
Qed.


End RfSlowB.
