(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_drain_cslow.v, from W5A md5                                  *)
(* w5a-carry (            ): A/RT_drain_cslow.v, source md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_quar_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cdealloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_mmapfixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_ensurefa.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_ensurefa_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_return.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_return_T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_return_A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_return_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_lists.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_maltail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_led.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_art.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_art3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_geo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_cdk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_cfast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_drain_cslow () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5batchC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rI35stdpp4base5NoDup00C35stdpp4base6ElemOfI35stdpp4base<list_elem_of00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass>MaxCount_rangeK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass8MaxCountI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_flC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5r_mfaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs8round_faC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6reg_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7r_muserC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass9ClassSizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stI47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7ClassIDC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2caC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegI46Stdlib5Lists4List5NoDup00C35stdpp4base?NoDup_ListNoDupC46Stdlib5Lists4List;Forall_implC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_pure?nodup_len_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass?ClassSize_rangeC56Stdlib6ZArith6BinInt1ZDmul_le_mono_nonneg_rK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega6VarMap1t01K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1ZBdiv_le_lower_boundC56Stdlib6ZArith6BinInt1ZBdiv_le_upper_boundK47Corelib4Init5Logic3and01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega:ZMicromega;ZArithProof03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs;round_fa_geC56Stdlib6ZArith6BinInt1Z7mod_mulC56Stdlib6ZArith6BinInt1Z;div_le_monoC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC47Corelib7Classes?RelationClasses;reflexivityC56Stdlib6ZArith6BinInt1Z8le_transC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z6divideC56Stdlib6ZArith6BinInt1Z:mod_divideC46Stdlib6ZArith4Zdiv:Zminus_modK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega:ZMicromega;ZArithProof01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8kUserCapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5kUMapI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6kFaCapK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst01I47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z;le_preorderI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_eagerC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs4recpC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs:cdeal_fullC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs4uregC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs6dh_mfaC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr3updK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_cdk<cd_full_trueC56Stdlib6ZArith6BinInt1Z8eqb_reflC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_pure8recp_mfaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_led=rt_eager_recpC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_cdk6cd_geoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4T_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs5SB_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs4tsepC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_cdk6cd_msDC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_cdk7cd_slotC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6p_abegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs6set_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:consts_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8prim_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9cache_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9chunk_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7sec_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8quar_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7dep_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6fs_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6ia_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:shadow_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9rtA_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7vis_repC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_geo9dg_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6RIS_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit7rwc_appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_cdk5cd_pcI45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs7pc_addrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs8pc_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3cpwC47Corelib5Lists7ListDef3mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;cstat_allocC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_cdk=dk_stk_withinC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2<fl_c8_of_stkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA29fl_two_c8K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_cdk6cd_regC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7reg_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs5rinfoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_lockC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_coreC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_tailC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2rbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5farunC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem8bytes_atC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7shw_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6fl_arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_cfast<ri_tail_normC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_kit5dk_rbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2faC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_kit8dk_auserI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9LiaTuning9zify_doneC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_fkit;fk_shad_le2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_fkit<fk_shad_monoC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z7div_posC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_maltail6stk_CBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_cdeallocEcdealloc_drain_A_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs6cacheTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3mkRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState2MSC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_cdeallocEcdealloc_drain_A_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs6cstatsI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame=disjoint_fromC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses8or_morphK46Stdlib9micromega:ZMicromega;ZArithProof04C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBrw_cells_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_return_A:rta_A_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_return_A:rta_A_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed9rmap_regsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState5MSsvcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_ensurefa;efs_A_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_cslow6cs_svcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame7outsideC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;wmono_transC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_cdk4W_CDC47Corelib5Lists7ListDef6firstnC46Stdlib9micromega;ZifyClasses7rew_iffK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_cfast:bv64_rangeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr@u32arr_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread9tsd_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega5Tauto8GFormula01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison:PCP_framedC46Stdlib9micromega;ZifyClasses9and_morphC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec8evt_monoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr6u32arrC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula06K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell05K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses6eq_iffK46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02C56Stdlib6ZArith6BinInt1Z7comparec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_cslow6zal_exC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs:i_spacebegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;i_premappedI47Corelib4Init9Datatypes3nat00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init5Logic4True01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes:comparison00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s>kHighShadowEndc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_cslow7cs_numsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;img_hull_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;img_hull_hiK47Corelib4Init9Datatypes:comparison02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7USERWINC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_cdealloc>cdealloc_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_cdealloc>drainhalf_retBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_cdealloc9rta_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_cdealloc=cdealloc_retDC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_ensurefa8efs_retBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_ensurefa=str_freearrayC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed=mmap_ecall_pcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_return_A8rta_retEC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread@g_tsd_key_initedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread9g_tsd_keyC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread7pth_tsdC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_threadBg_pthread_tsd_main".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_drain_cslow ()) [] "h04__x1h11rh21Hh32Hkh47__arithh54__ffh66__sat0h78__varmaph85__with91kh:1qh;1xp;2p;3p;1p;4p;6p;8p;7p-1R0p10000p4p710p8P0p1000QR1p4p710p8P0P1p4p7210p8g000nj28Tg001Jj22Tg001jj30Tg002Dj23Tg002aj27Tg003>j25Tg003[j2CTg004Lj21Tg004hj1=Tg005Hj1<Tg005hj2;Tg006Fj1:Tg006dj19Tg007Oj2LTg0082j2KTg008Uj44Tg009@j1JTg009bj6ITg00:Fj8BTg00:jj2@Tg00;Lj2ATg00;fj2?Tg00<Rj3>Tg00=1j4DTg00=cj3ETg00>Dj6FTg00>`j4GTg00?:j7HTf1R1g00?^R0g00@=R2P2g00@]R3f0R4g00A=FHp=6g00A]R5g00B;R6f2R7'8f3R8,27=051P5f4R9f5R:/34/78505X:51589P51289159:,3:/749059X151C891168116:f6R;,2:,16[[g00BYR:#=%<:1;51%:5%95R:P0P2P2P3P51L56R<g00CEg00Cl,K5R=C4,6:%J2P:P0P2P2P3P5P=g00DQP<C4,6:EIGB1@:3P4P7g00E8R:g00EXR3'A1?47=0:3dA>561CDb5b7b8X051864A0516g00F8[[^05P4P;P8O2b4b69E89P7P4EFCGW2W3X15X;5W9o"). Qed.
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

Section CSlow.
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
Hypothesis Hfull : Z.of_nat (length (ca Σ c)) = MaxCount c.
Hypothesis Hgrow : r_mfa (pr Σ c) < 4 * (Z.of_nat (length (r_fl (pr Σ c))) + MaxCount c / 2).
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation TCX := (l_TCX (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation AB := (p_abeg (l_SB (lay Σ)) c i).
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation P := (pc_addr (l_T (lay Σ)) c).
#[local] Notation R := (rinfo (RIS_of (l_SB (lay Σ))) c).
#[local] Notation r := (pr Σ c).
#[local] Notation mc := (MaxCount c).
#[local] Notation nf := (Z.of_nat (length (r_fl (pr Σ c)))).
#[local] Notation mfa := (r_mfa (pr Σ c)).
#[local] Notation au := (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))).
#[local] Notation new := (round_fa (4 * (Z.of_nat (length (r_fl (pr Σ c))) + MaxCount c / 2))).
#[local] Notation sp1 := (Z_to_bv 64 (bv_unsigned sp - 112)).
#[local] Notation cd_ms := (cd_msD Σ c i ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
#[local] Notation cd_post := (cd_postD Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc).

Lemma cs_nums : 1 <= mc / 2 <= 8 /\ mc - mc / 2 + mc / 2 = mc /\ 2 <= mc <= 16 /\ 0 <= nf < 2 ^ 27 /\ 0 <= mfa <= 2 ^ 29
  /\ mfa mod 2 ^ 18 = 0 /\ 4 * (nf + mc / 2) <= new < 4 * (nf + mc / 2) + 0x40000 /\ new mod 2 ^ 18 = 0 /\ new <= 2 ^ 29
  /\ mfa < new /\ (new - mfa) mod 4096 = 0 /\ (new - mfa) mod 8 = 0 /\ (new - mfa) mod 4 = 0 /\ 4 * Z.of_nat (length (r_fl r)) <= mfa.
Proof using Hc HRW Hgrow.
ltac2:(KReplay.run1 (kr_t_RT_drain_cslow ()) ["CSlow"] "p'0h04__x1h17__arithh24__p1h37__sat12h47__sat13h57__sat14h67__sat15h77__sat16h87__sat17h97__sat18h:7__sat19h;4cstrh<5cstr0h=5cstr1h>4__ffh?8__varmaph@5__withA7__sat20hB7__sat21hC7__sat22hD7__sat23hE7__sat24hF7__sat25hG7__sat26hH1HhI4__x2hJ7__sat27hK7__sat28hL7__sat29hM7__sat30hN7__sat31hO4__p2hP4__x3hQ2HahR4__p3hS4__x4hT4__x5hU1zhV4__p4hW4__x6hX1ahY1xi001xhZ6__sat3h[4__x7h\1bh]2Hxh^2_Hh_4__p5h`4__p6ha1lhb3CS1hc2D1hd2D2he2D3hf2H2hg2HDhh2HNhi3Hflhj4Hmodhk4Hnewhl3Hsthm3MC1hn3MC2ho2RGhp2W1hq3W10hr3W11hs2W2ht2W3hu2W4hv2W5hw2W6hx3W6'hy2W7hz2W8h{2W9h|1Xh}3_H0h~7__sat32i017__sat33i026__sat4i031ii041qi052sti061np%0p%1p%2p&0p;2p;1p;3p;4p;6p;5p;7p;8p100FUp4p70p100H7p4p710p8p100HTp4p7210g00I@R0p4p710p8g00I^R1p4p710R2p100J3R3p4p710p8P2P3p4p7210p8P2p100JGp4p710p8g00Jck20bTg00LMj18Tg00M2j17Tg00MPk10:Tg004LS00j22Tg00O4R2j20Tg001Jj2@Tg003>j2jTg00OOj2XTg002aj2ATg00Olk201Tg00QKk10aTg00Rlj2rTg00SLj1qTg00Slj1<Tg00TQj2\Tg000nj29Tg00Tnk10MTg00VPk10DTg00X8k20@Tg00Y[k10?Tg00[?k10=Tg00\dk10<Tg002Dj25TP1j2gTg00^Ek107Tg00^gj1kTg00_Gj3mTg00_ek203Tg001jj3WTg0000j3zTg00`Gj1~Tg00ajj1}Tg00cLk10`Tg00doj1sTg00eTk20XTg003[j2ITg00g3j2^Tg00g[j3]Tg00h?k20WTg004hk10VTg005Hj1{Tg006Fk10UTg006dk10TTg007Oj2yTg0082j2xTg009@k10OTg00:jk20NTg00;Lj2wTg00;fk20LTg00<Rk30KTg00=1k40JTg00i0j2lTg00iLk20ITg00iik60CTg00jIk50BTg00l:k20ATg00mej5uTg00nSj1RTg00o2j2tTg00o[j3dTg010Dj2iTg010mk10>Tg011Kj1`Tg011ij3_Tg012Lk50;Tg0138k509Tg013dj4FTg014?k308Tg014bj2vTg015Nk206Tg0179k30ETg017Zk505Tg018?k304Tg0194k40FTg019bk50GTg01:Dk10HTg01:]j2eTg01;=k302Tg00>`j4nTP0j6cTg01;ak300Tg01<Ak10PTg01<_k20QTg01=@k30RTg005hk20STg008Uj4oTg00?:j7pTg00:Fj8fTg01=ik30_Tg01>Rk20^Tg01?>k30]Tg01?^j4bTg01@<k30[Tg01@_k60ZTg01ACj7|Tg01Agk30YTg009bk60\Tg00A]R0f0R1g00B;R33Wp=:f1R4=W01p=D1231p=1f2R51A41'5p=K%81#8p=G1554/21p=T1@41=W03p=61254/01p=L%<1#<p=V1931p=O20S01p=UP5g00?^R6g00@=R7P7g00@]R8P0P4g01BJP1Cog00A=R9Fpp=3f3R:P6P7P7P8P5P4P1Gfp=B1y01p=>1t01p=[B0_041p==g01C1-0^1p=Yg00BYR;@0]41p=ZP0P5P4P1Cbp=CP0f4R<P:P0P5P4P1CbCbp=hP0P0P<P:P5CbP4P1Cbp=E1x01p=JB0[041p=;P4P6P7P7P8P1J0Zp=?f5R=P6P7P7P8P<P6P7P7P8P:P5F|P4P1Gfp=4f6R>P6P7P7P8P=P<P:P6P7P7P8P5P4P1GfGfp=QP5P6P7P7P8P0P4g00CEP1CoP9Fpp=NP5P6P7P7P8P4P1F|p=PB0Y041p=MP5P6P7P7P8P0P4g00DQP1CoP9Fpp=HP4P6P7P7P8P1J0\p=aP>P=P<P:P5P4P1CFCFp=Sp,1cR6p,2HcS01+0bg00ClS02#8R9#7R?&0:6R@'2S03%89RA#8RB#8RC#7S04,2@S05'0S061@@?RD#:S07'0P2Q06Q07Q02#7S081j@?RE'2S09%7BRF,2ES0:'0S0;1X@E/AE/D@S0<Q06p,2ΣRG0016RH$0aRI,r0RJ#qS0=#1RKQ0=Q02#<S0>#8S0?#<S0@#<S0A#7S0B,\?S0C'9S0D'0S0E&0MHRL#1S0FQ0>#<RM#8#<S0G#7RN,\?S0H,2LS0I'0S0J%<AS0K#8S0L#7RO,\?RP,@LS0M#:S0N%7ARAQ0=;KERQ&0DQRR'2S0O%8CRC#8S0P#G#G#GRS#8#GS0Q#8RT#GS0R#7RU,AQ,9RS0S'0S0T1@RPS0U#:S0VQ0H,2RS0W19LRS0X1XRLRV%7SRS'@S0Y#:S0Z1@VFS0[#:S0\1@VAS0]#:S0^Q0==TALS0_'0S0`'0S0a'0S0b'0S0c'0S0d'0S0e'0S0f'0S0g'0S0h'0S0i'0S0j'0S0k'0S0lP1Q06Q07p,3HRW20@6HP2&0?HRW#1RXg01C],2WS0m'0S0ng01EBRY,6WS0o&0=6RZg01FdR[&0<HRH'rR\#qR]'5R^/2WS0p1A^Z,9WS0qQ0Fg01HG,2L'0S0r16LYS0sQ0_1g0IS0t%11S0u191]'0S0v&07[RY%k19m[Hg01Ij-03[R_3W'0Z030R`=z0IS0wP[p-0RaP1g01KMRbQ08/21S0x%~1/A1%}1$0`,D67LZ'0RcPcPbn01105000400101061010600Z05[=z[HS0y%<MRc#<Rd#7Re,\?Rf,2^S0z'0S0{'0S0|'0S0}'0S0~'0S10'0S11'0S12'0S13'0S14Q0lP1Q0nQ14P2Q0oQ13Q0lP1Q0oQ13P2Q0pQ12Q0lP1Q0pQ12P2Q0qQ11Q0lP1Q0qQ11P2Q0rQ10Q0lP1Q0rQ10P2Q0sQ0~Q0lP1Q0sQ0~P2Q0_Q0}Q0lP1Q0_Q0}P2Q0tQ0|Q0lP1Q0tQ0|P2Q0wQ0{Q0lP1Q0wQ0{P2Q0yQ0zQ0lP1Q0yQ0zPIP]%sJRJPK20XG6,r0RG#sRg%qG#1RG%s\R\%1]Rh1ILURiQ0F%1US151@LUS16#1[[Rj%<9S17#<S18#V#7Rk,^?Rl%O?S19%1k1\?kRm#O[[Rn%1?RoA]?k4VbWQRk%1m\b^QoRm1I@?Rp%1@Rq%1D\o[RD1^?eRrQ19%1e%Of[[RsA]?e4VbXQoRe%1f\b^QoRt1IWURuQ151@WU#1[\XRX20W@?Rv%1E\o\qRq&0V;Rw%{;R;%U4S1:&0U0Rx&0T0Ry1y03RzQ02,x0R{53yS1;&0O7R7Q1;CB20Ny8R8P1P5g00E8R|g00EXR}'w20L15=W|}dB0K034H0JR}b>b?b@X00S1<Q0u%14S1=[^00S1>P1P]f9S1?O2b1b3b4b5b6b7b8b9b:b=b<b;S1@%{0R|P21g011l04[S1A1l011g04R~[1l05\~20I01P4n2001000000120000000WaQ1A^a|P1PIf:S1AO2bHP0P`Q0vXY0P`P1O1P2Q1=194]'0%k49m[H=WY_%15S0v195]'0P1%1:S1B19:]'0%k<9m[H=WY_P4W^W|P4P1O2n2001000000120000000WHXY0PIP=J0CI0BQ0=/2]Q01-0A6%7CRC/2ZS01%7TRT,2ZR6'0RI16ZCR_'0P2PIP_Q0@#8S0@#7RY,\?S1C,2]S1DP1P2Q01P6Q1D\_P1Q01PCPZP]Q1@PJPKPgPGP\PhPiPjPlPnPkPmPpPDPrPsPePtPuPXPvPqPwP;Q1:PxPy%>CRH=3y{R[P7P[CBP8P}b>b?b@X0012C112C4[^00P1PZf>S1@O2b1b3b4b5b6b7b8b9b:b=b<b;DuATC]^PJPKPgPGP\PhPiPjPlPnPkPmPpPDPrPsPePtPuPXPvPq1^?YR^Q19%1YQ1C#O[[R[A]?Y4VbXQoRYQ1C#1\b^QoR`g01KiR|#RS1E#RS1F#R#RR~#RS1G#[S1H1t0|S1I5d0Q0R#8#G#G#GS0R#<#7,i0Q1H5d0%[~S1J1i0CQ1I5d0'='='=#Y/ZwP;%U:S1K%U<S1L7C=P=&0>0R~P4P~P=P~P5%U=S1MDhDEPxPy%JcRc93yHP7Py1;c{%>?RH%`d5_053yP7PyPy%JBS1N93yzS1Of7R|,?yS1PP7PyPyQ0?#8#J93yzS0?f8S1Q,?yS1RP7PyPy%JM93yHS1SQ1?,?yS1TP7Q0@#`9_0HS0@93y{E4E4E4FQP8P}b>b?b@X00XI0XP0XS0XT0X2aXOaXRa12C<AT=4f%1</0|%1>S1UQ1?'012?=S1Vf;S1W'0Q1C,2=[[[[[^00^I0^P0^S0^T0^2a^Oa^RaP1Q05Q0mQ0R#G#G#7S0R,2LS1XPZPWPLP@P]fAfIS1Yf^RZfnfsO=b1b3b4b5b6b7b8b9b:bAbBb=b<b;bHX}_X^6WbP4P1O2n2001000000121000000XHIP4P1O2n2001000000121000000bHQ1DQ0;Q0<Q09Q0:P@P?Q08PpPDPwP;P~PxANyzHP8P}b>b?b@Q19P1b1bZRIPpPDPwP;Q1:PxPyA3yH{S1D1?y:S015PyS1ZP7Q08#>S1[,;H=3y{CBP8P}b>b?b@X00X2aAL?14S1\Q08=T?4[^00^2aP1Q05P@PZO3b1bZI0;P@P?PFPIPpPDPwP;Q1:PxPyQ01Q04#>93y{S1]5PyS1^P7%>FS1_,;H93y{CBP8P}b>b?b@X00X2aQ04,21,04S1`15?F,24[^00^2aP1Q03P@PZO3b1bZI09CFPpPDPvPqPwP;%U5S1a?C4~S1bPx%J9S1c:080{Q1c'M=Hy{P8P}b>b?b@X00XI01X14/A4/D1^00^I0P1PEP@O2b1S1dbZc02CFQ0;Q0<'0PJPKPgPGP\PhPiPjPlPnPkPmPpPDPvPqPrPsPePtPuPXP^P[PYP`Q1I1i0AQ1I5d0Q1HQ1F#['='=#Y'v/ZwP;Q1K?C=~P5P~P4Q1LP=P~P=Q1M?C=~DEDEPxPyPyQ0K#JS0K93yzS1FQ1PP7PyPyQ18#J93yzS18Q1RP7PyPyQ1N93yHS1eQ1TP7PyQ0K%>AS1fQ1c,M{';S1g5NyP7Q1g93yzCBE4E4E4P8P}b>b?b@X00XI0XP0XS0XT0X2aXOaXRaQ1B/0=S1h%1=/0|S1iQ1?9L?<S1jAKA:<S1k,9>AKA<=#1[[[[^00^I0^P0^S0^T0^2a^Oa^RaP1Q05Q0mQ1XPWPLP@PEQ0=fVS1lfffkp,5HgrowS1mO<b1b3b4b5b6b7b8b9b:bAbBb=b<b;-06QQ0T%<d#V#V#V#V#V#V#7Rd,AQRQ/jUR9PJPKPgPGP\PhPiPjPlPnPkPmPpPDPvPqPrPsPePtPuPXP^P[PYP`PwP;P~Px%>US1n=Hyz,ayP8P}b>b?b@%:Ug00F8S1o[P1b1b3b4b5b6b7b8b9b:bAbBb=b<b;80EUQ0VeQ0V159UQ0H/AdRZ/jURI/5UQ0HP9PIPUPJPKPgPGP\Ph1IRPRI%1R%1PS1pQ0U#1[[R9PiPjPlPnPkPmPpPDPvPqPrPsPePtPuPX1^?OR6Q19%1O%OP[[R_A]?O4VbXQoROQ1p\b^QoRfP^P[PYP`PwP;P~PxQ1n93yzP8P}b>b?b@Q15P1b1b3b4b5b6b7b8b9b:bAbBbCbDbEb=b<b;PQPZPUPJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPDPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PwP;P~PxQ1n9NyzP8P}b>b?b@%OUP1b1b3b4b5b6b7b8b9b:bAbBbCbDbEb=b<b;PJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPD1^?NRQQ19%1NQ0H#O[[RCA]?N4VbXQoRNQ0H#1\b^QoRMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`Q1IQ1IQ1G#RS1G#R#[S15Q1G#[S1GQ1H'='='=#Y'v/ZwP;Q1K?C|~S1qP5P~P4%U|P<P~P|P~DES1rP|Q1MP|%U>S1sDhDEPxPyPyQ1g%<B#JS1t53yQ1TP7PyPyQ1A,?yS1uQ1cQ1_53y5PyQ1W,?yS1WP7PyQ0@93ycS0@P7PyA3y{cS1vP7PyPyQ1Ff<S1F,?yS1wP7PyPyQ18f=,?yP7PyPyQ1eQ1@,?yP7Q1g%>dRc'MQ0G#`9_0HS0G/Mc53yE4E4E4FQE4E4P8P}b>b?b@X00XI0XP0XS0XT0XW0X[0X2aXOaXRaXVaX_aX`aAKA14S1x?L>|Q1?125F'0Q1A'0Q1C,2|Q1Q,2:%1|S1yQ1@'0Q1?#1S1zf@S1{'0Q1QfBRc5L?Q1Q9KA|S1|/Ad/2Z[[[[[[[^00^I0^P0^S0^T0^W0^[0^2a^Oa^Ra^Va^_a^`aP1Q05Q0mQ1XQ0<Q09Q0SPRP]PWPLP@PEQ0=fDRZfES1}fFfGS1~f]fmfrODb1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGb=b<b;I05DuP0Q00Q00g01LH6040Q0HH0FI0GQ0WeQ0W161PS00%:1S20$0HRdP216541e5:S21[S221e4516:5RB[S231e:<\BB02541RBP4n2001000000120000000UX\0XX0Q22\d^\0^X0P1P5PPPJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPf1IcP%1cQ1p1@ZP#1[[P^P[PYP`PwP;P~PxQ0L#`9_0HS0L=Hyz,ayP8P}b>b?b@%:PQ1o[P1b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJb=b<b;P4O41eP5g01LmP0151PRZ,D<XU016<S16<F16<A'0'0P11D>ZP0154PRc161S161F161A'0'0XY016cS16cFS2416cAS25'0P2Q22Q23Q2116<:[PBP1n2001000000120000000VdX\0XX0S21Q23\d^\0^X0S23P1155PS22PSPJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PwP;P~Px%>SS26=Hyz,ayP8P}b>b?b@%:SQ1o[P1b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGb=b<b;P015:PRd151S'DXU0Q0P#7RB,55PJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PwP;Q1:PxQ0L,;{Rc%>B,;{Q26';5HyP8P}b>b?b@X00151B/5S,DZ^00P1Q1}O1S1}b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGb=b<b;CnO4bHQ24Q25Q21Q23P1Q22PFPJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PwP;P~PxQ1_=Hyz,ayP8P}b>b?b@%:FQ1o[P1b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGb=b<b;P0151F,DdXU0Q0Q#7RB,55PJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PwP;Q1:Px%>B,;{Q1_';9HycP8P}b>b?b@X00151B/5F,DZ^00Q1}b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGb=b<b;CnO4bHQ21Q23P1Q22PAPJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PwP;P~PxQ1f=Hyz,ayP8P}b>b?b@%:AQ1o[P1b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGb=b<b;P0151A,DdXU0155TPJPKPgPGP\PhPIP9PiPjPlPnPkPmPpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PwP;Q1:Px%>T,;{Q1f';9HycP8P}b>b?b@X00151T/5A,DZ^00Q1}b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGb=b<b;CnO4bHFSP|P1EcWHZ040P4P1O2n2001000000121100000b]bHW]XY0Q00164S164F164A'0'0[^Y0P0Q0UQ0M'X/@PQ20XU0P0P3Q0M,X1/6PXU0P0P31X31/6PXU01w03Q16fHS16EcQ0UP5Ec1@VPR3B00RLPEc%:3P4PVP1O2Q0ZQ0\Q0^'0S00'0P2Q0ZQ00Q0lP1Q0ZQ00P2Q0\Q0^Q0lP1Q0\Q0^fRQ0NQ0;Q0kQ09Q0:PJPKPgPGP\PhPIP91IVAR2%1VRZ%1AQ0]#1[[RT1IVSRc%1SQ0Y#1[\ZRSPiPjPlPnPkPm1ILPRdQ0FQ1pQ0M#1[[RB1IVPRPQ1p%13[\ZR3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`1IVFRV%1FQ0[#1[\ZRZPwP;Q1:PxPyPyQ1[=3y{S1[Q015Py1?y<S0kP7Q1[E4P8P}b>b?b@X00X2aXOaQ0x/04/05Q08/24[^00^2a^OaP1Q0<Q0:PEfWS0:O4b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1:PxPyPyQ01Q1_93y{S1_5PyQ0kP7Q1_E4P8P}b>b?b@X00X2aXOa121F,04/05124F[^00^2a^OaP1Q0<Q09PEQ0:O4b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;CFQ0<Q0jPJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZQ1db3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;Q06Q0iQ03Q05PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1:PxPyQ1ZP7Q1DCBP8P}b>b?b@X00X2aQ1\12?4[^00^2aP1Q05P@p+01ERFO3b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1:PxPyQ1^P7Q1]CBP8P}b>b?b@X00X2aQ1`Q04,24[^00^2aP1Q03P@PFO3b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;CFQ0EQ0hPKQ0DPJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZQ1<Q1>P1Q0=Q1~O2b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXQ0B,^?Q19Q0B#1Q0C#O[[Q0B=]?4VbXQoQ0C#1\b^QoP6P_POPfP^P[PYP`PVPZQ15Q1GQ1I'='=#Y/ZwP;Q1qP|P~P4Q1rP|Q1MP5Q1sDhDEPxPyPyQ1fQ0K,M{';RoQ1t53yQ1TP7PyQ0@P7PyQ1vP7PyQ1f/;{RbQ1N53yP7PyQ1OQ1u5PyP7PyPyQ18Q1WP7PyPyQ1SQ1wP7PyQ1N=NyoP7Q0A#`9_0H9Ny{CBE4E4FQFQE4P8P}b>b?b@X00XI0XP0XS0XT0XW0X[0X2aXOaXRaXVaAKA1:?L>|Q1C,2>125|ATA:=Q1UQ1F'0Q1zQ1@'0Q1{9L?|Q1?Q1A9KA|'9Q1QQ0C'9[[[[[[[[^00^I0^P0^S0^T0^W0^[0^2a^Oa^Ra^VaP1Q05Q0mQ1XQ0SPRP]PWPEPLP@Q0=fXfZf[fifqp+01Bp+01GQ1mOCb1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb~c01b=b<b;CFQ0JQ0gQ0FQ0IPJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1:PxPyPyQ1;Q01P7Q1;E4P8P}b>b?b@X00X2aQ0u/04Q1=[^00^2aP1Q1XPLfoR]O3b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1:PxPyPyQ01Q0R#>93y{P7Q0G93y{R|E4P8P}b>b?b@X00X2aQ0R,21,04Q0H,24S0R[^00^2aP1Q0FPLP]O3b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;CFQ0NQ0fPJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1a?C5~P5P~P4P~DEPxPyPyQ1OP7PyQ0L93yzP7Q1;FQP7PyAHy{zRzP7PyPyQ1OQ0kP7PzE4FQP8P}b>b?b@X00XI0X2aQ1=Q1pQ0v[[%:4Q1B/0<%::[[[^00^I0^2aP1Q1XPLQ0MQ1@Q16P]O6b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;Q0TQ0eQ0OQ0SPJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1aQ1K7C4S0ePxPyPyQ1gQ0>#JR?53yRH1?y=RoP7PHE4P8P}b>b?b@X00XI0XP0X2aQ1x?L5:AKA45RH/2:[^00^I0^P0^2aP1Q0SPRPEQ0=Q1lO5b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q0ePxPyPyPoQ1fQ1c/M?';Q1n'M9Ny{R?P7P?E4P8P}b>b?b@X00XI0XP0X2a1AHU,91,0:AKA5:/AU,94[^00^I0^P0^2aP1Q0OPEQ0=PRQ1lO5b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;CFQ0VQ0dPJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZQ02$0P-0Q0Q1J60R0Q1I'=#Y/ZwP;Q1KQ1L7C<P<P~P4Q1a9C~<DEPxPyPzP7PyQ1O1?y>5PyP7PyPyQ0?Q1PP7PyPyQ1SQ1RP7PzE4E4FQP8P}b>b?b@X00XI0XP0XS0X2aXOaXRaRzQ20Q1hQ1iQ1j%:<[[[[^00^I0^P0^S0^2a^Oa^RaRUP1Q05Q0mQ1XPWPLP@Q0UfUP]p+01@R:PFO;b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;Q0WQ0cPJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1:PxPyP|P7P|CBP8P}b>b?b@X00Q0H,21Q0R[^00P1PRfTO2b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;Q0XQ0bPJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZQ1HQ1E#[Q1I'='=#Y/ZwP;Q1KQ1s7C>P5Q1M?C>~P4Q1LP>P~P>P~DEDEPxPyPyQ1fQ0KQ17#8#J'M';R~Q1c53yQ1RP7PyPyQ1;Q1TP7PyPyQ0?Q1uP7PyPyQ1eQ1WP7PyANy{~P7Q1c9Ny{CBE4E4E4E4P8P}b>b?b@X00XI0XP0XS0XT0XW0X2aXOaXRaXVaQ1k?L4>Q1=Q1Q'0Q1yQ1A'0Q1VQ1F'0Q1|,9<19=>[[[[[^00^I0^P0^S0^T0^W0^2a^Oa^Ra^VaP1Q05Q0mQ1XQ0SPWPEQ0=P@PRPLQ1lP]P:PFQ1mO?b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;Q0ZQ0aPJPKPgPGP\PhPIP9PcPSP2PTPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPzPUP1Q05Q0mQ1XPWPLP@Q0YfNP]P:PFO;b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;Q0\Q0`PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPzPUP1Q05Q0mQ1XPWPLP@Q0[fJP]P:PFO;b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;Q0^Q0_PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPzPUP1Q05Q0mQ1XPWPLP@Q0]Q1YP]P:PFO;b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;PJPKPgPGP\PhPIP9P2PTPcPSPiPjPlPnPkPmPdPBPPP3PpPDPQPCPNPMPvPqPrPsPePtPuPXP6P_POPfP^P[PYP`PVPZPwP;Q1bPxPyQ1c93ybRbP7PbCBP8P}b>b?b@X00XI0ATA14ATA45[^00^I0P1PLQ0=fgO3b1b3b4b5b6b7b8b9b:bAbBbCbDbEbFbGbJbKbLbMbNb=b<b;CFFSFSFSFSFSFSbxWeWdP4P1O2n2001000010121000000WHWcP4P1O2n2001000010121000000bXbgbjbkbhbobfblbiQ0leWrWqP4P1O2n2001000010121000000WHW{P4P1O2n2001000010121000000WHWzP4P1O2n2001000010121000000WHWyP4P1O2n2001000010121000000WHWwP4P1O2n2001000010121000000WHWvP4P1O2n2001000010121000000WHWuP4P1O2n2001000010121000000WHWtP4P1O2n2001000010121000000WHWsP4P1O2n2011000010121000000WHWpP4P1O2n2011000010121000000bHWnWmP4P1O2n2001000010121000000bHo"). Qed.

Lemma cs_eager : rt_eager (recp Σ c i) = rt_eager Σ + (new - mfa).
Proof using Hc Hfull Hgrow.
ltac2:(KReplay.run1 (kr_t_RT_drain_cslow ()) ["CSlow"] "h01bh12Hah24__x1h34__x2h44__x3h51zh67__arithh74__ffh87__sat12h97__sat13h:7__sat14h;8__varmaph<5__with=4cstrh>5cstr0p;1p;3p;2p;4p;7p;6g01MGj1ETg01Nlj3lTg00Olj2@Tg00Tnj19Tg00LMj1BTg00M2j1<Tg00QKj1?Tg00Rlj28Tg00SLj17Tg00MPj1JTg003>j2HTg002aj2=Tg002Dj2FTg00VPj1DTg01PRj2\Tg00eTj2ZTg01Poj2YTg01R[j3XTg01TAj2VTg00doj1ATg00Slj13Tg00g3j2STg000nj26Tg00TQj2RTg00g[j3QTg00h?j2MTg004hj1LTg005Hj1KTg005hj2>Tg01?^j4ITg006Fj1NTg006dj1OTg0082j24Tg014?j3PTg01Agj3GTg008Uj4TTg00?:j7UTg00:jj2kTg00;Lj2jTg00;fj2iTg001jj3;Tg00<Rj3fTg00=1j4eTg01Uij2CTg01VFj2^Tg01Vfj4]Tg00Y[j1[Tg00\dj1_Tg01WAj4`Tg01XZj4aTg01Z>j3bTg01[kj1cTg01\Mj4dTg00I@j65Tg01^7j4WTg00OOj2gTg004Lj2hTf2R0f1R1f0R2'g'=p=0g00A]R3?;12p=1g00B;R4/h2p=2g00E8R5g00EXR6f3R7P0P1P2E5p=:P3p,2ΣR8#ER9p,1cR:p,1iR;5l8R</@:#9R=1@8:R>#9R?30g00ClR@#BRA#B#<RB%?>RC,83RD#7RE%J:RF%<ARG'HRH'='FRI#DRJ=09?RK,12X53P3P5P31\::RLP5P31Z8:RM,Y:RNg01IjRO9X>;,V:RPP?n0100000020000RQP?n0100000020000A092?/1KX53P5P3P2PQP?n0100000020000=09?/1KX05P5P3P2PPP?n0100000020000=09?/1KX05P5P3P2PJP?n0100000020000=09?/1KX05%AD%2E183MRE#A%7E#2%3A#3#3#3#<RE,SG164G%2E1RGERD,64[[%2GRQg01KMRRAQGE1UW1%2D\R^1Q1MFG%2F%2H\Q[g00BYRQ#L%KQP31>30P11>37CI%N3%O3R7g00?^g00@=RQPQg00@]RQP3143@143A%3@,435P35G3R@g00DQP@CTg00A=FU1k7QP2P01j561i20=;56dAf341Ceb7b;b<X23X33X43A0210R1/11^23^33^43P2P?PJP9O3b6b8b9b:b>b=1C?IRJA;5J6RJ16?IR6[PJ\61^?Ip,5HgrowC]C:P5P3%[>P?g01Fd%_>P;POC`PCCaRC#9RO%?C,83#7/=H,FBRB'C%DBPOn0100000020000=09?/1KeA09P?/1KePNp,5Hfull9b:MC:PL%c:C:P=P8P:P;P:CdE5%E<P8P:P;p,2HcCWE5o"). Qed.

Definition cs_eff : SyscallEffect :=
  mkEffect (Z_to_bv 64 (fa SB c + mfa)) [] [(Z_to_bv 64 (fa SB c + mfa), Z_to_bv 64 (new - mfa))].

Definition cs_svc (ms : machine_state) : Prop :=
  exists (t0' t1' t2' a6' t3' t4' t5' t6' : word) (m1 : mem) (jr junk : list byte) (shj : list byte) (mm0 md0 stj : word)
         (ws chs : list word) (rand : word) (exh : byte) (pad : list byte) (nal nfr q0 q1 q2 q3 : Z),
    ms = MSsvc (rmap_regs (Z_to_bv 64 efs_retB) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp1 - 128)) - 48)) gp (Z_to_bv 64 tpA)
                         t0' t1' t2' a6' (fa SB c + mfa) (new - mfa) (Z_to_bv 64 str_freearray) (Z_to_bv 64 (mc / 2))
                         (Z_to_bv 64 (P + 16 + 4 * (mc - mc / 2))) (Z_to_bv 64 (nf + mc / 2)) (Z_to_bv 64 2305843009213693952)
                         (Z_to_bv 64 (fa SB c)) (Z_to_bv 64 1152921504607895551) (Z_to_bv 64 1152921504606846976) t3' t4' t5' t6') F
               (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m1 (seg_rom asegs)
    /\ munch (W_CD T SB c usp) m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
    /\ efs_A_cells m1 (Z_to_bv 64 (bv_unsigned sp1 - 128)) (Z_to_bv 64 rta_retE) (Z_to_bv 64 R) (Z_to_bv 64 nf)
         (Z_to_bv 64 c) (Z_to_bv 64 (usp - 104)) (Z_to_bv 64 INST) R (fa SB c + mfa) (new - mfa) new lo
    /\ rw_cells asegs m1 (bv_unsigned sp1 - 128)
         [CB 16 jr; C8 (Z_to_bv 64 (R + 8)); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 (Z_to_bv 64 AB); C8 (Z_to_bv 64 c);
          C8 (Z_to_bv 64 INST); C8 (Z_to_bv 64 (cacheT T)); C8 (Z_to_bv 64 P); C8 (Z_to_bv 64 drainhalf_retB)]
    /\ ri_lock m1 R 1152921504606846976 /\ ri_core m1 R nf mfa au (r_muser r)
    /\ ri_tail m1 R rand exh pad nal nfr q0 q1 q2 q3 /\ 0 <= nfr < 2 ^ 64 /\ 0 <= q0 < 2 ^ 64
    /\ fl_arr m1 SB c ws /\ 4 * Z.of_nat (length ws) = mfa /\ firstn (length (r_fl r)) ws = map (cpw c) (r_fl r)
    /\ u32arr asegs m1 (P + 16) chs /\ length chs = 16%nat /\ firstn (length (ca Σ c)) chs = map (cpw c) (ca Σ c)
    /\ inst_cells SB m1 /\ thread_cells TCX T m1 /\ rw_cells asegs m1 (T + 2872) [C8 mm0; C8 md0]
    /\ rw_cells asegs m1 (shad (fa SB c + mfa)) [CB (Z.to_nat ((new - mfa) / 8)) shj] /\ ps_cells m1
    /\ pc_cells m1 P (mc - mc / 2) mc (ClassSize c) /\ rw_cells asegs m1 (cstat_alloc T) [C8 stj]
    /\ rw_cells asegs m1 (usp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rw_cells asegs m1 (usp - 112) [CB 8 junk; C8 (Z_to_bv 64 INST); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 cdealloc_retD)]
    /\ rw_cells asegs m1 i_spacebeg [C8 (Z_to_bv 64 SB)].

Theorem cs_A : evt asegs cs_svc cd_ms.
Proof using HG HA Hc Hi Hinit HRW Hcl ST HLO HLO2 HSP MI Hfull Hgrow.
  pose proof (cd_geo Σ HG) as (HT & HSB & TSEP & G1 & G2 & G3 & G4). unfold SHB in G1. unfold kHighShadowEnd in G4.
  pose proof (cd_slot Σ c i st HG Hc Hi) as (P1 & P2 & P3).
  pose proof cs_nums as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & N11 & N12 & N13 & N14).
  pose proof (ClassSize_range c Hc) as ((CS1 & CS2) & CS3).
  pose proof HRW as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & _). unfold kFaCap, kUMap, kUserCap in W1, W2, W5, W6.
  pose proof (dg_consts L m (proj1 HA)) as (IC & MMG & TC & PS & STS & UB).
  pose proof IC as (IC1 & IC2).
  apply (proj1 (rwc_app asegs m _ [C8 (Z_to_bv 64 SB)] [C8 (Z_to_bv 64 0xffffffff); C8 (Z_to_bv 64 (RIS_of SB))])) in IC1.
  destruct IC1 as (SBC & _). cbn [cells_size csize Nat.add Z.of_nat] in SBC.
  pose proof (cd_pc Σ m c i HA Hc Hinit) as (chs & PC & CHS & Hchs & Hfch). rewrite Hfull in PC.
  pose proof HT as (T1 & T2 & T3 & T4 & T5). unfold img_hull_lo, img_hull_hi in T5.
  destruct (fl_c8_of_stk m (cstat_alloc T) ltac:(apply (dk_stk_within m _ _ _ _ STS); unfold cstat_alloc; lia)) as (stj & STJ).
  destruct (fl_two_c8 m (T + 2872) ltac:(apply (dk_stk_within m _ _ _ _ STS); lia)) as (mm0 & md0 & MM).
  pose proof (cd_reg Σ m c i HA Hc) as (LK & RC & (rand & exh & pad & nal & nfr & q0 & q1 & q2 & q3 & RT) & (ws & FL & Hws & Hfw) & STU & SHU & STSH).
  apply ri_tail_norm in RT.
  pose proof (dk_rb Σ HG c Hc) as (B1 & B2 & B3 & B4).
  pose proof (dk_auser Σ HG c Hc) as AU.
  assert (HTT : T + 4096 <= SB \/ SB + 2 ^ 37 + 4096 <= T) by (destruct TSEP as (_ & _ & _ & _ & X & _); exact X).
  assert (HTS : T + 4096 <= SHB \/ 2 ^ 44 + SHB <= T) by (destruct TSEP as (_ & _ & _ & _ & _ & _ & _ & X & _); unfold kHighShadowEnd, SHB in *; lia).
  assert (HTX : (TCX + 0xa0 <= T \/ T + 4096 <= TCX) /\ (TCX + 0xa0 <= SB \/ SB + 2 ^ 37 + 4096 <= TCX) /\ 0 < TCX /\ TCX + 0xa0 <= l_ACEIL L)
    by (destruct TSEP as (_ & X1 & X2 & _ & _ & X3 & X4 & _); repeat split; assumption).

  assert (HSH : SHB <= shad (fa SB c + mfa) /\ shad (fa SB c + mfa) + (new - mfa) / 8 <= shad (rb SB c + 2 ^ 32)
                /\ shad (rb SB c) <= shad (fa SB c + mfa) /\ 0 <= (new - mfa) / 8 /\ shad (rb SB c + 2 ^ 32) <= 2 ^ 44 + SHB).
  { pose proof (fk_shad_le2 (fa SB c + mfa) (new - mfa) ltac:(unfold fa, rb in *; lia) ltac:(lia)) as X1.
    pose proof (fk_shad_mono (fa SB c + mfa + (new - mfa)) (rb SB c + 2 ^ 32) ltac:(unfold fa, rb, kFaCap in *; lia)) as X2.
    pose proof (fk_shad_mono (rb SB c) (fa SB c + mfa) ltac:(unfold fa, rb in *; lia)) as X3.
    pose proof (fk_shad_mono (rb SB c + 2 ^ 32) (2 ^ 47) ltac:(unfold rb in *; lia)) as X4.
    assert (X5 : shad (2 ^ 47) = 2 ^ 44 + SHB) by reflexivity.
    pose proof (Z.div_pos (fa SB c + mfa) 8 ltac:(unfold fa, rb in *; lia) ltac:(lia)).
    split; [unfold shad; lia|]. split; [lia|]. split; [lia|]. split; [apply Z.div_pos; lia | lia]. }
  (* road (c) step 3 (          ): shw_rep owns only [fa, fa + faext) of the free array (faext = famax + 2^18 once a
     chunk exists); the grown part [fa + mfa, fa + new) is inside it, since nf <= length r_st and MaxCount / 2 <= 8 *)
  assert (Hlen0 : 0 < Z.of_nat (length (r_st (pr Σ c)))).
  { pose proof Hcl as Hc'. pose proof Hfull as Hf'. revert Hc' Hf'.
    destruct (ca Σ c) as [|x l]; intros Hc' Hf'; [cbn in Hf'; lia | apply Forall_inv in Hc'; lia]. }
  assert (Hnf : Z.of_nat (length (r_fl (pr Σ c))) <= Z.of_nat (length (r_st (pr Σ c)))).
  { pose proof HRW as (_ & _ & _ & _ & _ & _ & _ & HND & HFF & _).
    apply nodup_len_bound; [lia | first [exact HND | apply NoDup_ListNoDup; exact HND] |].
    eapply Forall_impl; [| exact HFF]. intros x [Hx _]. exact Hx. }
  assert (H4 : 4 * Z.of_nat (length (r_st (pr Σ c))) <= 469762048) by nia.
  assert (HFE : Z.min (faext (pr Σ c)) kFaCap = famax (pr Σ c) + 0x40000 /\ new <= famax (pr Σ c) + 0x40000).
  { unfold faext. destruct (Nat.eqb_spec (length (r_st (pr Σ c))) 0) as [E0|E0]; [rewrite E0 in Hlen0; cbn in Hlen0; lia|].
    split.
    - apply Z.min_l. unfold kFaCap, famax, round_fa. lia.
    - unfold famax, round_fa. lia. }
  assert (HSH2 : shad (fa SB c + mfa) + (new - mfa) / 8 <= shad (fa SB c + Z.min (faext (pr Σ c)) kFaCap)).
  { rewrite (proj1 HFE).
    pose proof (fk_shad_le2 (fa SB c + mfa) (new - mfa) ltac:(unfold fa, rb in *; lia) ltac:(lia)) as X1.
    pose proof (fk_shad_mono (fa SB c + mfa + (new - mfa)) (fa SB c + (famax (pr Σ c) + 0x40000)) ltac:(lia)) as X2.
    lia. }
  destruct (stk_CB m (shad (fa SB c + mfa)) ((new - mfa) / 8) ltac:(apply (dk_stk_within m _ _ _ _ (proj2 STSH)); unfold SHB in *;
           pose proof (shad_le_mono (fa SB c) (fa SB c + mfa) ltac:(lia)); lia) ltac:(lia)) as (shj & SHJ).
  unfold cd_msD.

  eapply evt_cut; [apply (cdealloc_drain_A_spec ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             F fc m (l_ACEIL L) T c AB mc (ClassSize c) lo)|].
  1: exact Hc. 1: exact PC. 1: lia. 1: lia. 1: exact HT. 1: exact ST. 1: exact HLO. 1: clear - G3 G4 HLO; unfold kHighShadowEnd in *; lia.
  1: clear - HLO2; lia. 1: exact HSP. 1: clear - P1 P3 G3 G2 Hc; lia. 1: exact MI.
  intros ms1 (t0a & t1a & t2a & a6a & a7a & t3a & t4a & t5a & t6a & m1 & junk & -> & MU1 & WM1 & MI1 & PC1 & FR1 & FR2 & ST1).
  assert (Esp1 : bv_unsigned sp1 = usp - 112) by (apply unsigned_lit; lia).
  assert (DJ1 : forall a n, 0 <= n -> (a + n <= P \/ P + 4 <= a) -> (a + n <= usp - 112 \/ usp <= a) -> disjoint_from [(P, P + 4); (usp - 112, usp)] a n).
  { intros a n Hn X1 X2. cbn [disjoint_from]. first [ clear - Hn X1 X2; repeat split; lia | split; [lia|]; split; [lia | exact I] ]. }
  pose proof (rw_cells_transport asegs _ m m1 _ _ (proj1 IC) MU1 WM1 ltac:(apply DJ1; cbn; unfold i_spacebeg, g_instance, pc_addr in *; lia)) as IC11.
  pose proof (rw_cells_transport asegs _ m m1 _ _ (proj2 IC) MU1 WM1 ltac:(apply DJ1; cbn; unfold i_premapped, g_instance, pc_addr in *; lia)) as IC21.
  assert (MMG1 : mm_gcells m1).
  { destruct MMG as (X1 & X2 & X3 & X4 & X5).
    split; [exact (rw_cells_transport asegs _ m m1 _ _ X1 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia))|].
    split; [exact (rw_cells_transport asegs _ m m1 _ _ X2 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia))|].
    split; [exact (rw_cells_transport asegs _ m m1 _ _ X3 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia))|].
    split; [exact (rw_cells_transport asegs _ m m1 _ _ X4 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia))|].
    exact (rw_cells_transport asegs _ m m1 _ _ X5 MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr in *; lia)). }
  pose proof (rw_cells_transport asegs _ m m1 _ _ LK MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)) as LK1.
  pose proof (rw_cells_transport asegs _ m m1 _ _ RC MU1 WM1 ltac:(apply DJ1; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)) as RC1.

  eapply evt_mono; [apply (rta_A_spec (Z_to_bv 64 drainhalf_retB) sp1 gp (Z_to_bv 64 tpA) t0a t1a t2a (Z_to_bv 64 P) (Z_to_bv 64 (cacheT T))
                             a6a a7a (Z_to_bv 64 INST) (Z_to_bv 64 c) (Z_to_bv 64 AB) s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F fc m1
                             (l_ACEIL L) SB c R (usp - 104) (cstats T) (P + 16) (mc - mc / 2) (mc / 2) nf mfa au (r_muser r) lo)|].
  1: exact HSB. 1: exact Hc. 1: reflexivity. 1: lia. 1: lia. 1: exact Hgrow. 1: lia. 1: exact N6. 1: exact N9. 1: lia. 1: lia.
  1: exact (conj IC11 IC21). 1: exact MMG1. 1: exact LK1. 1: exact RC1.
  1: rewrite Esp1; exact ST1. 1: exact HLO. 1: clear - G3 G4 HLO; unfold kHighShadowEnd in *; lia. 1: rewrite Esp1; lia.
  1: rewrite Esp1; lia. 1: exact MI1.
  intros ms2 (t0b & t1b & t2b & a6b & t3b & t4b & t5b & t6b & m2 & jr & -> & MU2 & WM2 & MI2 & EFS & FR3 & LK2).
  rewrite Esp1 in MU2.

  assert (MU01 : munch [(P, P + 4); (R, R + 8); (usp - 688, usp)] m m2).
  { apply (munch_trans _ m m1 m2); eapply munch_weaken; [|exact MU1| |exact MU2].
    - unfold sub_fp. cbn [outside]. intros x Hx. clear - Hx HLO2. repeat split; lia.
    - unfold sub_fp. cbn [outside]. intros x Hx. clear - Hx HLO2. repeat split; lia. }
  assert (WM01 : wmono asegs m m2) by exact (wmono_trans _ _ _ _ WM1 WM2).
  assert (DJ : forall a n, 0 <= n -> (a + n <= P \/ P + 4 <= a) -> (a + n <= R \/ R + 8 <= a) -> (a + n <= usp - 688 \/ usp <= a) ->
            disjoint_from [(P, P + 4); (R, R + 8); (usp - 688, usp)] a n).
  { intros a n Hn X1 X2 X3. cbn [disjoint_from]. first [ clear - Hn X1 X2 X3; repeat split; lia | split; [lia|]; split; [lia|]; split; [lia | exact I] ]. }
  zhide.
  assert (HRL : lo <= usp - 688 /\ l_ACEIL L <= lo) by lia.
  unfold cs_svc.
  exists t0b, t1b, t2b, a6b, t3b, t4b, t5b, t6b, m2, jr, junk, shj, mm0, md0, stj, ws, chs, rand, exh, pad,
    (bv_unsigned (Z_to_bv 64 nal)), (bv_unsigned (Z_to_bv 64 nfr)), (bv_unsigned (Z_to_bv 64 q0)), (bv_unsigned (Z_to_bv 64 q1)),
    (bv_unsigned (Z_to_bv 64 q2)), (bv_unsigned (Z_to_bv 64 q3)).
  split; [reflexivity|].
  split; [eapply munch_weaken; [|exact MU01]; unfold sub_fp, W_CD; cbn [outside]; intros x Hx; clear - Hx HLO2; repeat split; lia|].
  split; [exact WM01|]. split; [exact MI2|]. split; [exact EFS|]. split; [exact FR3|]. split; [exact LK2|].
  split; [exact (rw_cells_transport asegs _ m m2 _ _ RC MU01 WM01 ltac:(apply DJ; cbn; unfold pc_addr, rinfo, RIS_of in *; lia))|].
  split; [exact (rw_cells_transport asegs _ m m2 _ _ RT MU01 WM01 ltac:(apply DJ; cbn; unfold pc_addr, rinfo, RIS_of in *; lia))|].
  split; [exact (bv64_range nfr)|]. split; [exact (bv64_range q0)|].
  split; [exact (u32arr_transport asegs _ m m2 _ _ FL MU01 WM01 ltac:(apply DJ; [lia | unfold pc_addr, fa, rb in *; lia | unfold fa, rb, rinfo, RIS_of in *; lia | unfold fa, rb in *; lia]))|].
  split; [exact Hws|]. split; [exact Hfw|].
  split; [exact (u32arr_transport asegs _ m m2 _ _ CHS MU01 WM01 ltac:(apply DJ; rewrite ?Hchs; cbn; unfold pc_addr, rinfo, RIS_of in *; lia))|].
  split; [exact Hchs|]. split; [exact Hfch|].
  split; [split; [exact (rw_cells_transport asegs _ m m2 _ _ (proj1 IC) MU01 WM01 ltac:(apply DJ; cbn; unfold i_spacebeg, g_instance, pc_addr, rinfo, RIS_of in *; lia))
                 | exact (rw_cells_transport asegs _ m m2 _ _ (proj2 IC) MU01 WM01 ltac:(apply DJ; cbn; unfold i_premapped, g_instance, pc_addr, rinfo, RIS_of in *; lia))]|].
  split.
  { destruct TC as ((X1 & X2 & X3 & X4) & X5). split; [split; [|split; [|split]]|].
    - exact (rw_cells_transport asegs _ m m2 _ _ X1 MU01 WM01 ltac:(apply DJ; cbn; unfold g_tsd_key_inited, pc_addr, rinfo, RIS_of in *; lia)).
    - exact (rw_cells_transport asegs _ m m2 _ _ X2 MU01 WM01 ltac:(apply DJ; cbn; unfold g_tsd_key, pc_addr, rinfo, RIS_of in *; lia)).
    - exact (rw_cells_transport asegs _ m m2 _ _ X3 MU01 WM01 ltac:(apply DJ; cbn; unfold pth_tsd, pc_addr, rinfo, RIS_of in *; lia)).
    - exact (rw_cells_transport asegs _ m m2 _ _ X4 MU01 WM01 ltac:(apply DJ; cbn; unfold g_pthread_tsd_main, pc_addr, rinfo, RIS_of in *; lia)).
    - exact (rw_cells_transport asegs _ m m2 _ _ X5 MU01 WM01 ltac:(apply DJ; cbn; unfold pc_addr, rinfo, RIS_of in *; lia)). }
  split; [exact (rw_cells_transport asegs _ m m2 _ _ MM MU01 WM01 ltac:(apply DJ; cbn; unfold pc_addr, rinfo, RIS_of in *; lia))|].
  split; [exact (rw_cells_transport asegs _ m m2 _ _ SHJ MU01 WM01 ltac:(apply DJ; cbn; rewrite ?Z2Nat.id by lia; unfold pc_addr, rinfo, RIS_of, SHB in *; lia))|].
  split; [exact (PCP_framed m m2 _ PS MU01 WM01 ltac:(cbn [disjoint_from]; unfold img_hull_lo, img_hull_hi, pc_addr, rinfo, RIS_of, SEGTOP_A in *; lia))|].
  split; [exact (rw_cells_transport asegs _ m1 m2 _ _ PC1 MU2 WM2 ltac:(cbn; unfold pc_addr, rinfo, RIS_of in *; lia))|].
  split; [exact (rw_cells_transport asegs _ m m2 _ _ STJ MU01 WM01 ltac:(apply DJ; cbn; unfold cstat_alloc, pc_addr, rinfo, RIS_of in *; lia))|].
  split; [exact (rw_cells_transport asegs _ m1 m2 _ _ FR1 MU2 WM2 ltac:(cbn; unfold rinfo, RIS_of in *; lia))|].
  split; [exact (rw_cells_transport asegs _ m1 m2 _ _ FR2 MU2 WM2 ltac:(cbn; unfold rinfo, RIS_of in *; lia))|].
  exact (rw_cells_transport asegs _ m m2 _ _ SBC MU01 WM01 ltac:(apply DJ; cbn; unfold i_spacebeg, g_instance, pc_addr, rinfo, RIS_of in *; lia)).
Qed.

End CSlow.
