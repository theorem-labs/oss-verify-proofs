(*                   (B 1.4): the GOT word slots         ->         and         ->         moved in its replayed proofs (kr_rowswap one-cell rows;        's map) *)
(*                   DEV draft: the 1.4 GOT-row swap        :5:2:        (               kr_rowswap, my copy) on the B copy md5           *)
(* w5b-carry (          ): A/RT_refillslow.v, from W5A md5                                  *)
(* kreplay_r: registers renamed (                ) *)
(* w5a-carry (            ): A/RT_refillslow.v, source md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)
(* [comment removed for export] *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_thread.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_leaves.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_poison.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_setshadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_sec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_tlsgetaddr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_intalloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_refill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_refill_ic.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_getfrom.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_getfrom_A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_popfree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_popfree_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_popfree_T.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_mmapfixed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_lists.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_allocate3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_trans.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_malstate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_geo0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillstmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillwf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rfkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rfbytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillrun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_refillslow () := "K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib7Numbers7BinNums1Z02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rI35stdpp4base5NoDup00C35stdpp4base6ElemOfI35stdpp4base<list_elem_of00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun8rr_regwfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6reg_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7r_muserC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass9ClassSizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5r_mfaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_flC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01I47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7ClassIDC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst6rf_mszC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass8MaxCountC56Stdlib6ZArith6BinInt1Z3divC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst<rf_msz_factsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst5rf_auC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst4rf_kC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst=MaxCount_halfC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass?ClassSize_rangeC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega=RingMicromega5Psatz03K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init5Logic3and01K46Stdlib9micromega=RingMicromega3Op205c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow6rs_c31C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8kUserCapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5kUMapI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6kFaCapK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst01I47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillwf9rf_reg_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt:refill_regC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst7rf_slowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst6rf_mfaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst7rf_newcC47Corelib5Lists7ListDef6repeatC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst5rf_flC47Corelib4Init3Nat3subC47Corelib5Lists7ListDef6firstnK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt9refill_caC47Corelib5Lists7ListDef5skipnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state<reg_wf_muserC47Corelib4Init5Logic6eq_indI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7USERWINI45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun4rr_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4T_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun5rr_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs5SB_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun5rr_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun6rr_uspC45stdpp9bitvector;definitions;bv_unsignedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt?refill_entry_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun6rr_geoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun7rr_reg0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7reg_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6RIS_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs5rinfoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_lockC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_coreC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_tailI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3cpwC47Corelib5Lists7ListDef3mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2rbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5farunC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7shw_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6fl_arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_freestate4ARTcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:consts_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8prim_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9cache_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9chunk_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7sec_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8quar_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7dep_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6fs_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6ia_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:shadow_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9rtA_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7vis_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s9m2s_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_leaves;stack_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=client_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:icells_repC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell03K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell02K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsI47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC47Corelib4Init5Logic5proj2C47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs7pc_addrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs6cacheTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs6cstatsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun4rr_KC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_refill=refill_A_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun8rr_frontC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3mkRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState2MSC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo0:geo_of_wf0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PABC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DTVC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_FSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DNBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_SSBC46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state>startup_grantsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo07g_grantC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8grant_okC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame=disjoint_fromC47Corelib4Init5Peano2ltC46Stdlib9micromega;ZifyClasses;rew_iff_revC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo07g_apartC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5apartI47Corelib4Init5Logic2or00C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphK47Corelib4Init5Logic2or01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2faC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr@u32arr_transportC46Stdlib9micromega;ZifyClasses6eq_iffC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBrw_cells_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2caC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs8pc_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MStateCZ_to_bv_bv_unsignedC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells;cells_bytesC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree9umap_sizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_A:gfa_A_postC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState<unsigned_litC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_A:gfa_A_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed9rmap_regsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState5MSsvcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree:pfa_cells1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_rfkit3W_RC47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit;all_coveredC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit>sub_fp_coveredC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;wmono_transC46Stdlib9micromega;ZifyClasses8or_morphK46Stdlib9micromega:ZMicromega;ZArithProof03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_allocate3Bthread_cells_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison?ps_cells_framedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame9stk_wmonoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame=shw_rep_wmonoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7shad_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7shad_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_fkit;fk_shad_le2I46Stdlib;setoid_ring<Ring_polynom5PExpr00K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr05K46Stdlib;setoid_ring<Ring_polynom5PExpr07K46Stdlib;setoid_ring<Ring_polynom5PExpr06I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z5max_rC56Stdlib6ZArith6BinInt1Z8max_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans9farun_lenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBbytes_at_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans<pclass_avoidC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_transDpclass_rep_transportC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem8bytes_atK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell04C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8ro_cellsK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoK47Corelib4Init5Logic2or02C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr6u32arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:pclass_repC46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC46Stdlib;setoid_ring<Ring_polynom:norm_substK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow7rr_svc1I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_ltK47Corelib4Init5Logic4True01C46Stdlib9micromega8ZifyInst7Inj_Z_ZC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs:i_spacebegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;i_premappedK46Stdlib9micromega=RingMicromega3Op201C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;img_hull_loC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremC46Stdlib;setoid_ring8Ring_tac@ring_subst_niterC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s>kHighShadowEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hic:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow<rr_slow_numsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout9g_MFHooksC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs7i_q_maxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout<g_asan_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;TopA_iodefs5io_rwC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;TopA_iodefs5io_roC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_refill;refill_retBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_refill9gfa_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree9pfa_retB1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree>str_regiondataC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed=mmap_ecall_pcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_A8gfa_retPI47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;img_hull_hiI46Stdlib;setoid_ring<Ring_polynom3Mon00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow7shw_oldc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow=shw_old_wmonoc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow8rr_svc1o".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section RfSlow.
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
#[local] Notation au := (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))).
#[local] Notation mu := (r_muser (pr Σ c)).
#[local] Notation nf := (Z.of_nat (length (r_fl (pr Σ c)))).
#[local] Notation n := (MaxCount c / 2).
#[local] Notation P := (pc_addr (l_T (lay Σ)) c).
#[local] Notation msz := (rf_msz (pr Σ c) c).
#[local] Notation newc := (rf_newc (pr Σ c) c).
#[local] Notation WR := (W_R (l_T (lay Σ)) (l_SB (lay Σ)) c (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) (bv_unsigned sp)).

Lemma rs_c31 : 1 <= c <= 31.
Proof using Hc.
ltac2:(KReplay.run1 (kr_t_RT_refillslow ()) ["RfSlow"] "h04__x1h17__arithh24__ffh38__varmaph45__witp;1p;2p;8p;3p;4p;7g0000j1ITg000Pj1HTg0010j2<Tg001Nj18Tg001lj1GTg002Wj14Tg0035j23Tg003Xj2;Tg004;j11Tg004`j19Tg005Ej1FTg005gj8ETg006Kj2BTg006mj2@Tg007Gj2?Tg0083j3>Tg008Mj3=Tg008lj4ATg009^j20Tg00::j27Tg00:Uj4CTg00;@j7DTg00;dj7:Tg00<HR0f1R1g00<ff0R2CCp=5P1g00=MR3g00=lR4P4g00>LR5P2g00>lFDp=2f2R6P3P4P4P5P1P2F:p=6g00?LR7#I%H71<01%80%G0R7P3P4P4P5g00@8R3#4R8,301;03R9'5,27R:%13#1#1R3#9#4R;,30,59,27567%F4%13#4R3,30,59,27967:GE1B75P2P6g00@]R7g00A=R5'@1?26=>75dg00A]==01CAb2b3b4X001082102;'710811013'7[^00P2p,1cp,2HcO2b1o"). Qed.

Definition rr_svc1 (ms : machine_state) : Prop :=
  exists (t0' t1' t2' a6' t3' t4' t5' t6' : word) (m1 : mem) (gjunk junk : list byte) (ws chs1 : list word) (rand : word) (exh : byte)
         (pad : list byte) (nal nfr q0 q1 q2 q3 : Z),
    ms = MSsvc (rmap_regs (Z_to_bv 64 pfa_retB1) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (usp - 32)) - 128)) - 64))
                         gp (Z_to_bv 64 tpA)
                         t0' t1' t2' a6' (rb SB c + mu) msz (Z_to_bv 64 str_regiondata) (Z_to_bv 64 (ClassSize c))
                         (Z_to_bv 64 INST) (Z_to_bv 64 1152921504606846976) (Z_to_bv 64 1500)
                         (Z_to_bv 64 16140901064495857663) s10 s11 t3' t4' t5' t6') F
                (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m1 (seg_rom asegs)
    /\ munch WR m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
    /\ pfa_cells1 m1 (Z_to_bv 64 (usp - 32 - 128)) (Z_to_bv 64 gfa_retP) (Z_to_bv 64 R) (Z_to_bv 64 INST)
         (Z_to_bv 64 (R + 8)) (Z_to_bv 64 2305843009213693952) (Z_to_bv 64 (fa SB c)) (Z_to_bv 64 (P + 16)) (Z_to_bv 64 n)
         R (cstats T) (rb SB c) mu msz lo
    /\ rw_cells asegs m1 (usp - 32 - 128)
         [CB 24 gjunk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 P);
          C8 (Z_to_bv 64 refill_retB)]
    /\ ri_lock m1 R 1152921504606846976
    /\ ri_core m1 R nf (r_mfa r) au mu /\ ri_tail m1 R rand exh pad nal nfr q0 q1 q2 q3 /\ 0 <= nal < 2 ^ 64 /\ length pad = 3%nat
    /\ fl_arr m1 SB c ws /\ 4 * Z.of_nat (length ws) = r_mfa r /\ firstn (length (r_fl r)) ws = map (cpw c) (r_fl r)
    /\ u32arr asegs m1 (P + 16) chs1 /\ length chs1 = 16%nat
    /\ inst_cells SB m1 /\ thread_cells TCX T m1 /\ ps_cells m1
    /\ stk asegs m1 (T + 2768) (T + 3168) /\ shw_rep SB c (refill_reg r c) m1
    /\ stk asegs m1 (rb SB c + au) (rb SB c + mu) /\ bytes_at asegs m1 (shad (rb SB c + au)) (farun ((mu - au) / 8))
    /\ rw_cells asegs m1 (usp - 32) [CB 8 junk; C8 s1; C8 s0; C8 ra] /\ pc_cells m1 P 0 (MaxCount c) (ClassSize c)
    /\ (forall j, 1 <= j <= 31 -> j <> c -> pclass_rep T j true (ca Σ j) m1).

Lemma rr_slow_nums : 0 < msz /\ msz mod 0x40000 = 0 /\ mu + msz <= 0xE0000000 /\ mu + msz < au + (n - nf) * ClassSize c + 0x40000
  /\ au + (n - nf) * ClassSize c <= mu + msz /\ 1 <= n <= 8 /\ 0 <= au <= mu /\ mu < au + (n - nf) * ClassSize c /\ mu mod 2 ^ 18 = 0
  /\ 0 <= r_mfa r <= 2 ^ 29 /\ r_mfa r mod 2 ^ 18 = 0.
Proof using HW0 Hc HROOM Hslow.
ltac2:(KReplay.run1 (kr_t_RT_refillslow ()) ["RfSlow"] "p'0h04__x1h14__x2h24__x3h34__x4h44__x5h54__x6h61Hh77__arithh84__ffh97__sat32h:7__sat33h;7__sat34h<7__sat35h=7__sat36h>7__sat37h?7__sat38h@7__sat39hA7__sat40hB8__varmaphC5__withD4cstrhE4__p1hF4__x7hG2HahH4__p2hI4__p3hJ3CS1hK3CS2hL2HNhM5HROOMhN3HWchO4Hc31hP2HkhQ2M1hR2M2hS2M3hT2M4hU2W1hV2W2hW2W3hX2W4hY2W5hZ2W6h[2_Hh\7__sat41h]7__sat42h^5cstr0h_1ih`2sti002sti011np%0p%1p&0p;1p;2p;4p;3p;5p;7p;8p;6p100B;p4p7210p100Bgp4p710p8g00CER0p4p710R1p100CZR2p4p710p8P1P2p4p7210p8P1p100Cnp4p710p8g002Wj1;Tg004;j11Tg009^j24Tg00DJk40bTg00F3k20\Tg00GRk20UTg00I5k10OTg00JYj2TTg00K9k10nTg00L^k10kTg00N?k20@Tg00N_k10>Tg00O?j2@Tg00O\k10[Tg004`j10Tg00Q>k10XTP0k20TTg00R_j2NTg00::R0j22Tg00S;k10NTg00S]k10LTg00T=k30JTg00T[k20ITg0083j3qTg00U=k302Tg00U^k10GTg00WAj29Tg00W^k10ETg00Y@k10DTg00Zcj2jTg00[@k20CTg00\fk10mTg00^Jk20jTg00^gk50iTg00`Sk20eTg00b8k20cTg00c\k20aTg00eIk20`Tg00g4k10=Tg00gYj2mTg00hJj2zTg00i2j3yTg00iVk20_Tg0000k10^Tg000Pk10]Tg001Nk10ZTg001lk10YTg0035k20<Tg003Xk20;Tg005Ek10WTg006Kk20VTg006mk20STg007Gk20RTg008Mk30QTg008lk40PTg00jGk207Tg00jhk40MTg00kIk306Tg00kjk205Tg00lSj17Tg00m2k204Tg00m[j2lTg00nGj3iTg00ngk10FTg00oEj3bTg00ohj2vTg010Ej1rTg010cj3wTg0010k20lTg00:Uj4pTg00;@j7^Tg005gj8_Tg011Fj2oTg011oj3=Tg012Xj3ETg013Ak40hTg00;dj7nTg013_k30fTg014Bk30dTg014ek60gTg015Ik40ATf0R1#1#1p=Uf2R2f1R3'4/21p=Dg00A]R4/41p=31431,22p=Hg00<HR5?q14p=Y1931,N2p=F1N41p=?%01#0p=J%01#0#0#0#0#0#0#0p=~%01#0#0#0#0#0#0#0#0#0#0#0p=a%01#;p=}1v23/@1p=S1@31,92p={20l51p=\P2g00=MR6g00=lR7P7g00>LR8P5P3g00<fR9P1Cpg00>lR:F^p=5f3R;P6P7P7P8P2P3P1G_p=e%11#0p>08%01#0#0#0p=K%01#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=`%;1,o5p=[20451p=:%01#0#;,o5p>0K%11#1#1#1p=V%01#1p=>%11#0#1#1p=W%11#1#1#1#1#1#1#1p=ZA=531p=X1o51p>03A=5319E52p>0HA=5319=52p=uA=5239=5;=E51p>09f6R<f5R=f4R>5=55=5A=5239=5;=E515E5p=<P5P2P3P1H0hp=820;51p=M20<51p=OP5P3P9P1Cpp=IP;P6P7P7P8P2P6P7P7P8P3P:F^P1Fnp=tB0f531p=6B0d531p=AP2P6P7P7P8P5P3g015dR9P1CpP:F^p=dP3P6P7P7P8P1J0gp=sP2P6P7P7P8P3P1Fnp>01P=P6P7P7P8P>P6P7P7P8P;P2FnP3P1G_p=GP>P6P7P7P8P;P6P7P7P8P2P:F^P3P1G_p=cP=P6P7P7P8P>P6P7P7P8P5P;P9P2CpP:F^P3P1G_p=PP<P6P7P7P8P=P>P;P6P7P7P8P2P3P1G_G_p=L1@23/91p=RAE531p>0BAE5319E52p>00A=523=E51p=kA=5>;A=523=E515E5p>0?P;P6P7P7P8P2P3P6P7P7P8P1P:F^Fnp>0:%11#1#0#0p=x%11#0#0#1p=C%01#0#1#1p=]%11#0#0#0p=B%01#0#0#0#0#0#;,o5p=Q%11#1#1#0p=f%01#0#1#0p=|%11#0#1#0p=hP<P=P>P;P2P3P1H0AH0Ap=gg016Kg00@8R:#;R6p,1cR9%1:R?#1R@#US00#;RA,493Dp,2ΣRBP9p,3HW0p,2HcH0b20\B9RB-0U9RCP1PCP0&0OBRC#3RDg01837HCS01g019XRE,TC#YS02&0n9RFg01;:RG&0kBRH+0@RI$0>RJ'@RK/4CS03AFCKFS04&0[BRL#3RMg01<]7HLS051TLE#YS06%0:RE#0RN#;&0XBRO-0@5RP$0>RQ'@20T5O%31S071N1J'2&0NG&0L1:0JGHg01>@-0IG3q'2X_5>025OPGp-0ROP1g01?cRR1461S08&0G1/91&0E1$0D9q597DF'2RSPSPRn01100000400101011010100X`G>02GH%;ERH/jARG7HK'2'27DLS09'2S0:'2S0;'2S0<'2S0='2S0>20CB9RS#?S0?%0NRT#JRU#0#J#~RV#JS0@#;RW,TSRX#YS0A19CSRY%0@RZ#aS0B#0#J#a#}R['4S0C&0m9R\00jHR]?SQFS0D,9KR^=FYWS0E14^YS0F%;TR_,4]S0G9D6]S0H%3KQ03'2S0I1NC^S0J%1NS0K#},jHR^,TC#YS0L%1ZS0M#;S0N,jHS0O9HMLS0P1TL^#YS0Q'2S0R'2S0S'2S0T'2S0U'2S0V'2S0W'2S0X'2S0Y'2S0Z'2R^P1Q01Q0>P0Q02Q0=P^P1Q02Q0=P0Q03Q0<P^P1Q03Q0<P0Q04Q0;P^P1Q04Q0;P0Q05Q0:P^P1Q05Q0:P0Q06Q09P^P1Q06Q09PBP9fJfIp,5HslowS0[I0iQ0?Q0A20eB920cB9;{FRB/4YS0\AFYBWS0]'2S0^'2S0_'2P0Q0?Q0_P^P1Q0?Q0_P0Q0AQ0^P^P1Q0AQ0^P0Q0\Q0]P^P1Q0\Q0]fWS0`-0a9Q0HfXS0a-0`9%;URU%;VRV,4FS0b7DFS0c1TFUR9#YS0d'2P0Q0cQ0dP^P1Q0cQ0dp,5HROOMQ0[O1%1ER0#0S0e#0S0f#;RB,jHRY,9K/4G&0=P%3QRP&0=IRI%3JRK1mLWRZ%3WR`1TLW#3[\MRM1mFURa%3F%3U%39[[R91zHBRb%?HS0g%3B%?Y[[Rc%3HRdAyHB3VRWGRB%3Y\R^GdRe20_\HRf%3\%3]\d[R\1mCWRg1TCW#3\`\DRD1zHARhQ0g%3A%?G[[RiAyHA3VRXGdRA%3G\R^GdRj1mSWRk%3S%3X\`[R`g00?LRX$0^Rl&0]XRm%\3S0h&0Z5Rn&0Y5Ro20<54Rp20;5:Rq55oS0i&0W7R7Q0iCe20Vo8R8P1P2g00@]Rrg00A=Rs+0S20R12=qrsdB0Q543H0PRsb8bBbCX05Q07%33S0j[^05P1PQf;RrO2b7b9b:b;b<b=b>b?b@bAb^bDPPPIPKPZPMPaP9PbPcPBPePfP\PgPDPhPiPAPjPkP`%0?RP#JS0k$08#K#`#`#`Rt#[RuP520756P:20754H0MS0l:065E-055S0mg01@?R4#7Rv#7S0n#7Rw#7Rx#7S0o#7Ry#7Rz#7R{#7S0p#7R|#7R}#7R~#:S0qPuQ0m%:{S0r%0t$0K%:}S0s%:|S0tPuQ0s20454R4%1P#VS0u#0#>#K#W#Z#Z#[RuQ0tQ0s%7~S0v#:R~'XS0w&03UR|<0H~R}PuQ0t%:wS0xPuQ0t%:vS0y&03[Rv%:yS0zQ0xPvQ0x%:zRzPvQ0xQ0x%10#Z#Z#[RyQ0n#:Ru%:xS0nPyQ0yQ0nPvQ0yP4Auv4}H09F<F<F<F<F<F<g01@^S0{'l=iXlPm%\<S0|f7Rv&0F5R}38%\vS0}?8=}782%\>S0~?8;}783S10PnPo%M0R095opS11P7Po%MERE95opS12P7PoPo%OUS13%M?R?55o%OVS1495o?P7PoPoPo%O6S15/Iq%O_S1695oqCtS17P7Po%MPRPQ0e#MS18'61A?0RyAb5qE/A?Rx'6%OWS19'65doP7PoQ189dopS1:P7Po%MT95opS1;f9RT,soS1<601oS1=P7PoPoPP16y?P7PoPo1IyPP7PoPoA5opP%O[S1>95oPP7Q16Q14'AS1?95oxEGDcEPFLFLEGFLP8Psb8bBbCX05X15X25X35X45X55XF5XEO%3;%32S1@14>V9DU>S1A14;_9D6;f8Rxf:Ry'91@<vS1B1v>=S1C;{<;FW%?r%3rf=Rw'2ARTyTS1D,Nr1@yrS1Ef<Rt'4S1F%3w?Hw[ASyrt1@_VS1G'4[[[[[[[[[[^05^15^25^35^45^55^F5^EOP1Q0@#J#~#}S0@,4LS1HPSPLPCPJPFPQP]PyPrf>R{fBfCS1IfLfUfYf]feOBb7b9b:b;b<b=b>b?b@bAbDQ0DQ1G'4Q0?Q0ZPIPKPZPMPaP9PbPcPBPePfP\PgPDPhPiPAPjPkP`PlPmQ0hPnPoAdopqS0ZP7Q0ZCeP8Psb8bBbCX05%?1%?3[^05P1PSfMS0ZO2b7b9b:b;b<b=b>b?b@bAbDQ0AQ0YP{Q0CQ0XPIPKPZPMPaP9PbPcPBPePfP\PgPDPhPiPAPjPkP`Q0o#:S0oQ0y00B4600zQ0{'l=iXlPm%\;%\=S0X782Q0}?8>}Q0|78v783PnPoPo%M@=b5P%MNRN'AR@Q1?'IP7PoPoQ13=5oNQ1<P7PoPo16qERz1AN0S0C/6@Q19'6P7PoPoPpPEP7PoPoQ0K#M95op1soyS0KP7PoPoQ0i1sorP7PoPoQ0C%OHS0YQ0f#r5w5S0f'6Q0YQ00#r5w5S00'IP7Q1>95ozDcEGEGEPEPEGDcP8Psb8bBbCX05X15X25X35X45X55XF5XEOXHOXIOAS=>2Q1G'4ADU;x192;ASv<>9R>=;FW%?>%3yS0C/2t%3=/2{ARxTY/4G19vx/4[[[[[[[[^05^15^25^35^45^55^F5^EO^HO^IOP114C[Q1HQ0bPLP]PQPJPFPSPCPrf?R@fDS0bQ0ZfVS0DffS1JPwOAb7b9b:b;b<b=b>b?b@bAbDQ0EQ0WPIPKPZPMPaP9PbPcPBPePfP\PgPDPhPiPAPjPkP`PlPmQ0~Q0|782Q0X?8;}S0X783S0~PnPo1A?NAb50P/A?'6Q19'69dozRzP7PzCeP8Psb8bBbCX05X15X25X35X45X551913Q1C/@2S1C9R2;;FW1932AS=<;9R;>;FW[^05^15^25^35^45^55P1PQP]PJPFPSPCQ0bO7b7b9b:b;b<b=b>b?b@bAbDQ0FQ0VPIPKPZPMPaP9PbPcPBPePfP\PgPDPhPiPAPjPkP`PlPmQ0~PnPo1AqERzAb5?N/Aq'6160P55oS0~P7Q0~CeP8Psb8bBbCX05X15X25X35X45X55AS2;19R1319>='4AS;>39R3219=<'4[^05^15^25^35^45^55P1PSPCPQP]PJPFfEO7b7b9b:b;b<b=b>b?b@bAbDQ0HQ0UPIPKPZPMPaP9PbPcPBPePfP\PgPDPhPiPAPjPkP`PlPmQ0hPnPoQ17P7Q17CeP8Psb8bBbCX05Q08?H1_143_9D63[^05P1P]Q1IO2b7b9b:b;b<b=b>b?b@bAbDQ0IQ0TPIPKPZPMPaP9PbPcPBPePfP\PgPDPhPiPAPjPkP`Q0mQ0tQ0qQ0q,X|3kS0qQ0mP4Q0p#:S0pPuQ0B#1#U#V#ZR;#0#[Q0q,XuQ0o%1;#[?uu45kuI0?I0?Q0{'l=iXlPmQ10PnPoQ12P7PoQ11P7PoPoQ13=5oqQ1495oqP7PoPoQ15=5oPQ1<P7PoQ1:P7PoQ1;Q0K601oP7PoPoP?16zqP7PoA5oz?R;P7PoPoA5op?S0KPoQ1>,I?H0:P7PoPoP0PPP7PoPo1IpzP;CtEPFLEPFLEGEGFLP8Psb8bBbCX05X15X25X35X45X55XF5XEOXHOQ0j%3>142V9DU2146vR6/2y%?yQ0C/2wQ1B=Fx<1@vx/4TQ0C?Hy[R[1NtwQ1E#3Q1F'2[[[[[[[[[[^05^15^25^35^45^55^F5^EO^HOP1Q1HQ0GPSPLP]PQPCPJPFPyPtP@Q1IQ0ZQ0DfZS0Gf^S1FQ1JQ0[OCb7b9b:b;b<b=b>b?b@bAbDQ0JQ0SPIPKPZPMPaP9PbPcPBPePfP\PgPDPhPiPAPjPkP`Q0u#1#xRU#0#U#C#J#K#]#B#a#QS0uQ0l:065:-055R:Q0tQ0e#1#>#WRV#0$08#B#f#C#CR;#1Rz#1Rp#1#|#B#h#W#|#]#C#x#`#QP:PuQ0k#0#V#C#x#>#U#BRu#0#>#B#B#a#QS0kP~Q0v#7R:#7#7#:RP1X|P5k~RPQ0uP~%::R:1X|:5k~Q0kP~Q0x%0p#V#K#W#|#]#V#C#B#B#a#QP~P4%BU#`#QRUQ0pQ0wQ0s,X|800~R~PUQ0rP~%>z#>#h#]#C#J#K#]#B#K#`#QQ0zQ0z%1V#U#f#h#C#U#>#V#Z#C#K#QRVQ0zQ0y%0;#h#f#W#C#>#>#>#C#h#a#>#U#K#QQ0oQ0z%Wu#>#J#f#V#]#f#K#B#>#[RuQ0oP4PVQ0nQ0zPuQ0xP4PuP4PPAuU4~H09F<F<F<F<F<F<F<Q0{'l=iXlPmQ0|?8>}Q0}?8v}782Q0X783PnPoQ0KP7PoAb5N0/AER2Q1?55oP7PoQ11P7PoPoPoQ13/IEQ1495oECtP7PoPoQ15=5oNQ1695oNP7PoPoQ18,6q1AE?R?/62R2Q19'6P7PoQ1:P7PoQ1=P7PoPoPq16?EP7PoPo1I?qP7PoPoQ0iQ1>95oqP7PoPoP0PNP7PoPoQ0f,6?Q00'IP7Adoq2DcEPEGDcEPFLEPEGFLFLP8Psb8bBbCX05X15X25X35X45X55XF5XEOQ1@Q1CQ1G'4%3<Q1AAH6v_19=rQ1B1vxT;{<;FW%?t%3t/2{Q1D,NxQ1E/4T1N@{ARw{Y/4G1@{@f@fA;S{5Fw[[\[[[[[[[[[[[^05^15^25^35^45^55^F5^EOP1Q1HPSPLPQP]PJPFPCPyPrPtP@Q1IQ0bQ0ZQ0DQ0GQ1FQ1JQ0[PwOEb7b9b:b;b<b=b>b?b@bAbDQ0LQ0RQ0`Q0PQ0QPIPKPZPMPaP9Q0N,zHQ0gQ0N#3Q0O#?[[Q0N=yH3VRXGdQ0O#3\R^GdPbPcPBPePfP\PgPDPhPiPAPjPkP`PlPmQ0hPnPoPoQ0iQ0@#O95oqP7PoQ0iPoQ0YQ0M#r5w5,IqH0:EGP8Psb8bBbCX05Q07Q0@7H1Q0jQ0O7H3[^05P1PLQ0aO2b7b9b:b;b<b=b>b?b@bAb\b]bDfGFgFgFgFgFgbPb6bMP^eWKWJP3P1O2n2001000010121000000b6bLWTWSP3P1O2n2001000010121000000W6WRP3P1O2n2001000010121000000W6WQP3P1O2n2001000010121000000b6W[WZP3P1O2n2001000010121000000W6WYP3P1O2n2001000010121000000W6WXP3P1O2n2001000010121000000W6WWP3P1O2n2001000010121000000W6WVP3P1O2n2011000010121000000W6WUP3P1O2n2011000010121000000b6bNbOo"). Qed.

Lemma rr_slow_uwin : mu + msz + 2 ^ 16 <= USERWIN.
Proof using HW0 Hc HROOM Hslow.
ltac2:(KReplay.run1 (kr_t_RT_refillslow ()) ["RfSlow"] "h01Mh12_Hh22E1h31Hh43HWRh53HWch64Hc31h71ah81rp;1p;2p;4p;5p;3p;6g002Wj14Tg009^j20Tg004;j12Tg00::R0j26Tg00DJj4QTg00F3j2LTg00GRj27Tg01AJj5@Tg01C3j2>Tg01D_j5=Tg00I5j13Tg00[@j2:Tg00WAj21Tg01FFj2PTg00L^j1OTg01Glj2NTg00S]j19Tg01ISj3KTg01J2j3GTg01JOj2CTg00N?j2BTg00\fj1ATg004`j15Tg00^Jj2?Tg01L4j2DTg01LKj3ETg01Ljj4FTg0083j38Tg000Pj1HTg01NNj2ITg01P9j3JTg00Zcj2<Tg01PWj4;Tg01R@j6MTg016Kg00@8R1#4p,1cR2'0%21#2#2#2#4,02'6p,2ΣR3P2p,3HW0p,2HcCQ1L32R3,72P3P2f1R4f0R5p,5HROOMD@1>32R6,72P3P2f2P4p,5HslowD=g01R\R7%331:32'1R81P32g01;:R9%O3g01>@1N32#95K93Gg00<HR91C32R:,B9%A2%51R1#4R;'?#9'DR<;E:CFR=786R>%H91I32AJ9<:38R<'6P0P>P<%51#5#5#4,<;R;,18g01T@R8'0R1P5P2P6f7f5C;g00A]%36R2'0R:112;/08R2'6P0P:P2P1P5P7P6%35/1;/08X87P5P=f6EM%3=/1;/08P5b0X02X1:P4P5O2n2001000000120000000b3X1<X2>P4P5O2n2001000000121000000b7b4b5b6o"). Qed.

Definition shw_old (SB c : Z) (m : mem) : Prop := shw_rep SB c (pr Σ c) m.
Lemma shw_old_wmono : forall (m0 m' : mem) SB c0, shw_old SB c0 m0 -> wmono asegs m0 m' -> shw_old SB c0 m'.
Proof using Σ. unfold shw_old. intros m0 m1 SB0 c0 H K. eapply shw_rep_wmono; eassumption. Qed.

Definition rr_svc1o (ms : machine_state) : Prop :=
  exists (t0' t1' t2' a6' t3' t4' t5' t6' : word) (m1 : mem) (gjunk junk : list byte) (ws chs1 : list word) (rand : word) (exh : byte)
         (pad : list byte) (nal nfr q0 q1 q2 q3 : Z),
    ms = MSsvc (rmap_regs (Z_to_bv 64 pfa_retB1) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (usp - 32)) - 128)) - 64))
                         gp (Z_to_bv 64 tpA)
                         t0' t1' t2' a6' (rb SB c + mu) msz (Z_to_bv 64 str_regiondata) (Z_to_bv 64 (ClassSize c))
                         (Z_to_bv 64 INST) (Z_to_bv 64 1152921504606846976) (Z_to_bv 64 1500)
                         (Z_to_bv 64 16140901064495857663) s10 s11 t3' t4' t5' t6') F
                (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m1 (seg_rom asegs)
    /\ munch WR m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
    /\ pfa_cells1 m1 (Z_to_bv 64 (usp - 32 - 128)) (Z_to_bv 64 gfa_retP) (Z_to_bv 64 R) (Z_to_bv 64 INST)
         (Z_to_bv 64 (R + 8)) (Z_to_bv 64 2305843009213693952) (Z_to_bv 64 (fa SB c)) (Z_to_bv 64 (P + 16)) (Z_to_bv 64 n)
         R (cstats T) (rb SB c) mu msz lo
    /\ rw_cells asegs m1 (usp - 32 - 128)
         [CB 24 gjunk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 P);
          C8 (Z_to_bv 64 refill_retB)]
    /\ ri_lock m1 R 1152921504606846976
    /\ ri_core m1 R nf (r_mfa r) au mu /\ ri_tail m1 R rand exh pad nal nfr q0 q1 q2 q3 /\ 0 <= nal < 2 ^ 64 /\ length pad = 3%nat
    /\ fl_arr m1 SB c ws /\ 4 * Z.of_nat (length ws) = r_mfa r /\ firstn (length (r_fl r)) ws = map (cpw c) (r_fl r)
    /\ u32arr asegs m1 (P + 16) chs1 /\ length chs1 = 16%nat
    /\ inst_cells SB m1 /\ thread_cells TCX T m1 /\ ps_cells m1
    /\ stk asegs m1 (T + 2768) (T + 3168) /\ shw_old SB c m1
    /\ stk asegs m1 (rb SB c + au) (rb SB c + mu) /\ bytes_at asegs m1 (shad (rb SB c + au)) (farun ((mu - au) / 8))
    /\ rw_cells asegs m1 (usp - 32) [CB 8 junk; C8 s1; C8 s0; C8 ra] /\ pc_cells m1 P 0 (MaxCount c) (ClassSize c)
    /\ (forall j, 1 <= j <= 31 -> j <> c -> pclass_rep T j true (ca Σ j) m1).

Lemma rr_slowA_o : forall t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6,
  evt asegs rr_svc1o (refill_entry_st ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc T c m).
Proof using HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP Hslow.
  (*            re-derived by tactic from                                                         rr_slowA_o l.179-292 (donor statement EXACT); the stored proof no longer matched the relayed text. Statement unchanged. *)
  (*              re-derived by tactic from                                                              rr_slowA l.94-204 (env94 statement differs beyond numerals (2 hunk(s)); 0 body numeral place(s) mapped to this statement); the stored proof no longer matched the relayed text. Statement unchanged. *)
  pose proof rs_c31 as Hc31.
  intros t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6.
  pose proof (rr_T Σ HW0) as HT. pose proof (rr_SB Σ HW0) as HSB. pose proof (rr_lo Σ lo HW0 HLO) as HLOH.
  pose proof (rr_usp Σ lo sp HW0 HLO HLO2 HSP) as (U1 & U2 & U3).
  pose proof (rr_geo Σ HW0) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13).
  pose proof (rr_regwf Σ c HW0 Hc) as HWc. pose proof HWc as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
  pose proof rr_slow_nums as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & N11).
  pose proof (rr_reg0 Σ m c HA Hc) as (LK & RC & (rand & exh & pad & nal & nfr & q0 & q1 & q2 & q3 & RT) & (ws & FL & Hws & Hpre) & SU & SH & SS).
  pose proof HA as (CR & _). destruct CR as (IC & MMG & TC & _ & PSC & _ & _ & ICR).
  pose proof ICR as STS. do 31 (apply proj2 in STS). apply proj1 in STS. cbn [lay] in STS.
  eapply evt_cut; [exact (rr_front Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc HW0 HA Hc Hca MI ST HLO HLO2 HSP
                             t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6)|].
  intros ms P1. destruct P1 as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & m1 & junk & -> & MU1 & WM1 & MI1 & FR1 & ST1 & K1).
  assert (RS : 0 <= usp - 32 < 2 ^ 64) by (clear - U1 U3; lia).
  assert (DF : forall a k, 0 <= k -> (PRB <= a /\ a + k <= PRB + 0x2000011000) \/ (SHB <= a /\ a + k <= 2 ^ 44 + SHB) \/ (0x10000 <= a /\ a + k <= SEGTOP_A)
                 \/ (l_TCX L <= a /\ a + k <= l_TCX L + 0x10000) \/ (T + 2768 <= a /\ a + k <= T + 4096) ->
            disjoint_from [(cacheT T, cstats T); (usp - 32, usp)] a k).
  { intros a k Hk Ha. pose proof (g_grant Σ (geo_of_wf0 Σ HW0) TCX 0x10000 ltac:(unfold startup_grants; right; right; right; left; reflexivity)) as (X1 & _ & X3 & X4 & X5).
    pose proof (g_apart Σ (geo_of_wf0 Σ HW0) 2 3 _ _ ltac:(lia) eq_refl eq_refl) as A23. cbn [fst snd] in A23. unfold apart in A23.
    unfold cacheT, cstats. cbn [disjoint_from]. clear - Ha Hk G3 G5 G6 G7 G8 G9 G13 U2 X3 A23.
    unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB, SEGTOP_A in *. split; [|split; [|exact I]]; destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]]; lia. }
  assert (HR0 : PRB <= R /\ R + 128 <= PRB + 0x2000011000) by (unfold rinfo, RIS_of; clear - G10 G11 Hc31; lia).
  unfold ri_lock, ri_core, ri_tail, fl_arr in *.
  pose proof (rw_cells_transport asegs _ m m1 _ _ LK MU1 WM1 ltac:(apply DF; [cbn; lia | left; cbn [cells_size csize Nat.add]; lia])) as LK1.
  pose proof (rw_cells_transport asegs _ m m1 _ _ RC MU1 WM1 ltac:(apply DF; [cbn; lia | left; cbn [cells_size csize Nat.add]; lia])) as RC1.
  pose proof (rw_cells_transport asegs _ m m1 _ _ RT MU1 WM1 ltac:(apply DF; [cbn; lia | left; cbn [cells_size csize Nat.add]; lia])) as RT1.
  assert (HFA : PRB <= fa SB c /\ fa SB c + r_mfa r <= PRB + 0x2000011000) by (unfold fa, rb, kFaCap in *; clear - G10 G11 Hc31 W5; lia).
  pose proof (u32arr_transport asegs _ m m1 _ _ FL MU1 WM1 ltac:(rewrite Hws; apply DF; [lia | left; lia])) as FL1.
  destruct IC as (IC1 & IC2).
  pose proof (rw_cells_transport asegs _ m m1 _ _ IC1 MU1 WM1 ltac:(apply DF; [cbn; lia | right; right; left; unfold i_spacebeg, INST, g_instance, SEGTOP_A; cbn [cells_size csize Nat.add]; lia])) as IC1'.
  pose proof (rw_cells_transport asegs _ m m1 _ _ IC2 MU1 WM1 ltac:(apply DF; [cbn; lia | right; right; left; unfold i_premapped, INST, g_instance, SEGTOP_A; cbn [cells_size csize Nat.add]; lia])) as IC2'.
  pose proof (K1 c Hc31) as (PC1 & chs1 & CH1 & CHL1 & _). rewrite Hca in PC1. cbn [length Z.of_nat] in PC1.
  set (nal' := bv_unsigned (Z_to_bv 64 nal)).
  assert (RT1' : rw_cells asegs m1 (R + 64) [C4 rand; C1 exh; CB 3 pad; C8 (Z_to_bv 64 nal'); C8 (Z_to_bv 64 nfr); C8 (Z_to_bv 64 q0);
                                          C8 (Z_to_bv 64 q1); C8 (Z_to_bv 64 q2); C8 (Z_to_bv 64 q3)]) by (unfold nal'; rewrite Z_to_bv_bv_unsigned; exact RT1).
  assert (Hnal : 0 <= nal' < 2 ^ 64) by (unfold nal'; pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 nal)) as X; unfold bv_modulus in X; cbn [Z.of_N] in X; exact X).
  assert (Hpad : length pad = 3%nat) by (destruct RT1 as ((X & _) & _); cbn in X; lia).

  assert (MMG1 : mm_gcells m1).
  { destruct MMG as (M1 & M2 & M3 & M4 & M5). unfold mm_gcells.
    assert (DI : forall a k, 0 <= k -> 0x10000 <= a -> a + k <= SEGTOP_A -> disjoint_from [(cacheT T, cstats T); (usp - 32, usp)] a k)
      by (intros a k Hk H1 H2; apply DF; [exact Hk | right; right; left; lia]).
    split; [apply (rw_cells_transport asegs _ m m1 _ _ M1 MU1 WM1); apply DI; cbn [cells_size csize Nat.add]; unfold SEGTOP_A; lia|].
    split; [apply (rw_cells_transport asegs _ m m1 _ _ M2 MU1 WM1); apply DI; cbn [cells_size csize Nat.add]; unfold SEGTOP_A; lia|].
    split; [apply (rw_cells_transport asegs _ m m1 _ _ M3 MU1 WM1); apply DI; cbn [cells_size csize Nat.add]; unfold SEGTOP_A; lia|].
    split; [apply (rw_cells_transport asegs _ m m1 _ _ M4 MU1 WM1); apply DI; cbn [cells_size csize Nat.add]; unfold SEGTOP_A; lia|].
    apply (rw_cells_transport asegs _ m m1 _ _ M5 MU1 WM1); apply DI; cbn [cells_size csize Nat.add]; unfold SEGTOP_A; lia. }

  eapply evt_cut.
  { apply (gfa_A_spec (Z_to_bv 64 refill_retB) (Z_to_bv 64 (usp - 32)) gp (Z_to_bv 64 tpA) x0 x1 x2 (Z_to_bv 64 P) (Z_to_bv 64 n) x3 x4 x5
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x6 x7 x8 x9 F fc m1 (l_ACEIL L) SB c R (cstats T) (P + 16) n nf (r_mfa r) au mu lo);
      rewrite ?(unsigned_lit (usp - 32)) by exact RS.
    all: try assumption. all: try reflexivity.
    all: try (clear - N6; lia). all: try (clear - Hslow; lia). all: try (clear - N7 N8 N9; lia). all: try (clear - N3; unfold umap_size, rf_msz, rf_au, rf_k, rf_nf in *; lia).
    all: try (clear - N10; lia). all: try (clear - HLO2; lia).
    all: try (clear - U3; lia).
    split; [exact IC1' | exact IC2']. }
  intros ms P2. destruct P2 as (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & m2 & gjunk & -> & MU2 & WM2 & MI2 & PF2 & GF2 & LK2).
  rewrite (unsigned_lit (usp - 32)) in MU2, PF2, GF2 by exact RS.
  assert (DG : forall a k, 0 <= k -> (PRB <= a /\ a + k <= PRB + 0x2000011000 /\ (a + k <= R \/ R + 8 <= a)) \/ (SHB <= a /\ a + k <= 2 ^ 44 + SHB)
              \/ (0x10000 <= a /\ a + k <= SEGTOP_A) \/ (l_TCX L <= a /\ a + k <= l_TCX L + 0x10000) \/ (T <= a /\ a + k <= T + 4096) \/ usp - 32 <= a ->
            disjoint_from [(R, R + 8); (usp - 32 - 592, usp - 32)] a k).
  { intros a k Hk Ha. pose proof (g_grant Σ (geo_of_wf0 Σ HW0) TCX 0x10000 ltac:(unfold startup_grants; right; right; right; left; reflexivity)) as (X1 & _ & X3 & X4 & X5).
    pose proof (g_apart Σ (geo_of_wf0 Σ HW0) 0 3 _ _ ltac:(lia) eq_refl eq_refl) as A03. cbn [fst snd] in A03. unfold apart in A03.
    cbn [disjoint_from]. clear - Ha Hk G3 G5 G6 G7 G8 G9 G13 U2 HR0 X3 A03. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB, SEGTOP_A in *.
    repeat split; try exact I; destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]]; lia. }
  apply evt_done.
  exists y0, y1, y2, y3, y4, y5, y6, y7, m2, gjunk, junk, ws, chs1, rand, exh, pad, nal', nfr, q0, q1, q2, q3.
  split; [reflexivity|].
  split; [apply (munch_trans WR m m1 m2); [refine (munch_weaken _ WR m m1 _ MU1); unfold W_R, cacheT, cstats; clear - U2; solve_sub_fp
                                           | refine (munch_weaken _ WR m1 m2 _ MU2); unfold W_R, rinfo, RIS_of; clear - U2; solve_sub_fp]|].
  split; [exact (wmono_trans asegs _ _ _ WM1 WM2)|]. split; [exact MI2|]. split; [exact PF2|]. split; [exact GF2|]. split; [exact LK2|].
  split; [apply (rw_cells_transport asegs _ m1 m2 _ _ RC1 MU2 WM2); cbn [cells_size csize Nat.add]; apply DG; [lia | left; lia]|].
  split; [apply (rw_cells_transport asegs _ m1 m2 _ _ RT1' MU2 WM2); cbn [cells_size csize Nat.add]; apply DG; [lia | left; lia]|].
  split; [exact Hnal|]. split; [exact Hpad|].
  split; [apply (u32arr_transport asegs _ m1 m2 _ _ FL1 MU2 WM2); rewrite Hws; apply DG; [lia | left; unfold fa, rinfo, RIS_of, rb, kFaCap in *; clear - HFA W5 Hc31; lia]|].
  split; [exact Hws|]. split; [exact Hpre|].
  split; [apply (u32arr_transport asegs _ m1 m2 _ _ CH1 MU2 WM2); rewrite CHL1; apply DG; [lia | right; right; right; right; left; unfold pc_addr; clear - Hc31 G3; lia]|].
  split; [exact CHL1|].
  split; [split; [apply (rw_cells_transport asegs _ m1 m2 _ _ IC1' MU2 WM2) | apply (rw_cells_transport asegs _ m1 m2 _ _ IC2' MU2 WM2)];
          cbn [cells_size csize Nat.add]; apply DG; [lia | right; right; left; unfold i_spacebeg, i_premapped, INST, g_instance, SEGTOP_A; lia
                                                    | lia | right; right; left; unfold i_spacebeg, i_premapped, INST, g_instance, SEGTOP_A; lia]|].
  split.
  { apply (thread_cells_frame TCX T _ m1 m2 (thread_cells_frame TCX T _ m m1 TC MU1 WM1
             ltac:(apply DF; [unfold img_hull_lo, img_hull_hi; lia | right; right; left; unfold img_hull_lo, img_hull_hi, SEGTOP_A; lia])
             ltac:(apply DF; [lia | right; right; right; left; lia])) MU2 WM2).
    - apply DG; [unfold img_hull_lo, img_hull_hi; lia | right; right; left; unfold img_hull_lo, img_hull_hi, SEGTOP_A; lia].
    - apply DG; [lia | right; right; right; left; lia]. }
  split.
  { apply (ps_cells_framed m1 m2 _ (ps_cells_framed m m1 _ PSC MU1 WM1
             ltac:(apply DF; [unfold img_hull_lo, img_hull_hi; lia | right; right; left; unfold img_hull_lo, img_hull_hi, SEGTOP_A; lia])) MU2 WM2).
    apply DG; [unfold img_hull_lo, img_hull_hi; lia | right; right; left; unfold img_hull_lo, img_hull_hi, SEGTOP_A; lia]. }
  split; [exact (stk_wmono m m2 _ _ STS (wmono_trans asegs _ _ _ WM1 WM2))|].
  (*              this tree's rr_svc1o carries shw_old SB c m1 (the class shadow window rep, rr_reg0's SS) where env94's
     rr_svc1 carried a stk of the class shadow; shw_old_wmono moves it over the two steps. *)
  split; [exact (shw_old_wmono m m2 SB c SS (wmono_trans asegs _ _ _ WM1 WM2))|].
  split; [exact (stk_wmono m m2 _ _ SU (wmono_trans asegs _ _ _ WM1 WM2))|].
  split.
  { assert (SHR : SHB <= shad (rb SB c + au) /\ shad (rb SB c + au) + Z.max 0 ((mu - au) / 8) <= 2 ^ 44 + SHB).
    { assert (HSB0 : 0 <= SB) by (clear - G9 G10; unfold K_HIGH_SHADOW_hi in *; lia).
      assert (Hau : 0 <= au) by (clear - N7; lia).
      pose proof (shad_lo (rb SB c + au) ltac:(unfold rb; clear - HSB0 Hau Hc31; lia)) as Q1.
      pose proof (shad_hi (rb SB c + mu) ltac:(unfold rb, kUserCap in *; clear - W1 G4 G10 G11 G13 Hc31; lia)) as Q2.
      pose proof (fk_shad_le2 (rb SB c + au) (mu - au) ltac:(unfold rb; clear - HSB0 Hau Hc31; lia) ltac:(clear - W3; lia)) as E.
      replace (rb SB c + au + (mu - au)) with (rb SB c + mu) in E by ring.
      assert (0 <= (mu - au) / 8) by (apply Z.div_pos; clear - W3; lia). rewrite Z.max_r by (clear - H; lia). clear - Q1 Q2 E; lia. }
    apply (bytes_at_transport asegs _ m1 m2 _ _ (bytes_at_transport asegs _ m m1 _ _ SH MU1 ltac:(rewrite farun_len; apply DF; [lia | right; left; lia])) MU2).
    rewrite farun_len. apply DG; [lia | right; left; lia]. }
  split; [apply (rw_cells_transport asegs _ m1 m2 _ _ FR1 MU2 WM2); cbn [cells_size csize Nat.add]; apply DG; [lia | right; right; right; right; right; lia]|].
  split; [apply (rw_cells_transport asegs _ m1 m2 _ _ PC1 MU2 WM2); cbn [cells_size csize Nat.add]; apply DG; [lia | right; right; right; right; left; unfold pc_addr; clear - Hc31 G3; lia]|].
  intros j Hj Hne. apply (pclass_rep_transport _ T j true _ m1 m2 (K1 j Hj) MU2 WM2). unfold pclass_avoid. apply DG; [lia|].
  right; right; right; right; left. unfold pc_addr. clear - Hj G3. lia.
Qed.

Lemma rr_slowA : forall t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6,
  evt asegs rr_svc1 (refill_entry_st ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc T c m).
Proof using HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP Hslow HGV.
intros t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6.
eapply evt_mono; [apply (rr_slowA_o t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6)|].
intros ms H. unfold rr_svc1o in H. unfold rr_svc1.
destruct H as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & m1 & gj & jk & ws & chs & rd & exh & pad & nal & nfr & q0 & q1 & q2 & q3 & H).
decompose [and] H; clear H.
exists w0, w1, w2, w3, w4, w5, w6, w7, m1, gj, jk, ws, chs, rd, exh, pad, nal, nfr, q0, q1, q2, q3.
repeat match goal with |- _ /\ _ => split end.
all: try eassumption.
all: try (eapply shw_rep_wmono; [exact HGV | eassumption]).
all: match goal with |- ?g => fail 0 "G" g end.
Qed.

End RfSlow.
