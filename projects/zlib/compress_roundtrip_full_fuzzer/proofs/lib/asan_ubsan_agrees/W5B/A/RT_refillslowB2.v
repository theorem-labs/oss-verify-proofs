(* w5b-carry (          ): A/RT_refillslowB2.v, from W5A md5                                  *)
(* w5a-carry (            ): A/RT_refillslowB2.v, source md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* [comment removed for export] *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState ITree.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_ensurefa.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_ensurefa_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_getfrom_M.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_getfrom_B2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_poison.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillslow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillnew.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillslowB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refillslowM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_refillslowB2 () := "C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List:firstn_nilK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib7Numbers7BinNums1Z02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI35stdpp4base5NoDup00C35stdpp4base6ElemOfI35stdpp4base<list_elem_of00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5r_mfaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_flC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst7rf_newcC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowM7rr_svc2K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2faC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs8round_faC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass9ClassSizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed9rmap_regsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState5MSsvcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_rfkit3W_RC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs7pc_addrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass8MaxCountC56Stdlib6ZArith6BinInt1Z3divC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6RIS_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs5rinfoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7r_muserC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst6rf_mszC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2rbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC56Stdlib6ZArith6BinInt1Z3powK47Corelib4Init9Datatypes3nat02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3cpwC47Corelib5Lists7ListDef3mapC47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2caC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5farunI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun7rf_postC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7shw_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun4rr_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4T_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun5rr_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs5SB_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun5rr_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun7rr_tsepC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs4tsepC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun6rr_uspC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun6rr_geoC56Stdlib6ZArith6BinInt1Z6moduloC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew8rn_regwfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6reg_wfC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01I47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7ClassIDC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow<rr_slow_numsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowB7rb_numsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst6rf_mfaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowM6rm_newC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9LiaTuning9zify_doneK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew9shad_add8C56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew:shad_mono'C56Stdlib6ZArith6BinInt1Z7div_posC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7shad_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7shad_hiK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_splitC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_carveI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_getfrom_B2;gfa_B2_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree9umap_sizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_popfree_B8pfa_newcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState<unsigned_litC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_getfrom_B2;gfa_B2_specC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3mkRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState2MSC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_getfrom_B28gfa_B2_WC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_coreC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_tailC47Corelib5Lists7ListDef6repeatC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_getfrom4destC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6fl_arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison3PCPI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBrw_cells_transportK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell02C46Stdlib6ZArith:ZArith_dec;Z_lt_ge_decC56Stdlib6ZArith6BinInt1Z2geI47Corelib4Init6Specif7sumbool00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans<pclass_avoidC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_transDpclass_rep_transportC56Stdlib6ZArith6BinInt1Z5max_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans9farun_lenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBbytes_at_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame9stk_wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame?stk_of_rw_cellsC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib5Arith8PeanoNat3Nat7add_0_rC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith4Znat5Z2Nat2idI46Stdlib;setoid_ring<Ring_polynom5PExpr00K47Corelib4Init9Datatypes4list02K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr05I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_mergeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_rfbytesAbytes_farun_splitC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_rfbytes>farun_of_cellsC47Corelib4Init5Logic5proj2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame=shw_rep_wmonoC47Corelib4Init9Datatypes3appC47Corelib4Init3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib5Lists4List=repeat_lengthC46Stdlib5Lists4List:length_appC47Corelib4Init3Nat3subC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib5Lists4List9app_nil_rC46Stdlib5Lists4List8firstn_0C46Stdlib5Lists4List:firstn_appK47Corelib4Init5Logic2ex01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew9rr_newregC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt:refill_regC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7reg_repI47Corelib4Init5Peano2le00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6pchunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst7rf_slowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst5rf_flK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt9refill_caC47Corelib5Lists7ListDef5skipnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst<carve_prefixC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_popfree_T5carveC47Corelib5Lists7ListDef3seqC46Stdlib5Lists4List3revC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst9rf_fl_lenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst5rf_nfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_getfrom;dest_lengthC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib5Lists4List9in_app_orC46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1K46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega5Tauto8GFormula01C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC46Stdlib5Lists4List6in_revC46Stdlib5Lists4List2InC46Stdlib5Lists4List:in_map_iffC47Corelib4Init5Peano2ltC46Stdlib5Lists4List6in_seqC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega=RingMicromega5Psatz01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst;dest_prefixC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit;all_coveredC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit>sub_fp_coveredC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;wmono_transC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun9rr_finishC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_M;gfa_M_cellsK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:pclass_repC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem8bytes_atC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs8pc_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS5nretAC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtK46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega5Tauto8GFormula06C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_lockC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr6u32arrK47Corelib4Init9Datatypes4prod01C46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC46Stdlib;setoid_ring<Ring_polynom:norm_substC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsI47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_refillslowB27rr_eff2K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremC46Stdlib;setoid_ring8Ring_tac@ring_subst_niterC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith4Znat5Nat2Z6inj_ltI47Corelib4Init5Logic5False00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_refillslowB28rsb2_c31C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_ensurefa8efs_retBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_ensurefa=str_freearrayC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed=mmap_ecall_pcI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_refill;refill_retBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s>kHighShadowEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8kUserCapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5kUMapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6kFaCapK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst01I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7USERWINC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison8PCP_stmtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison:PCP_framedK46Stdlib9micromega=RingMicromega3Op204I46Stdlib;setoid_ring<Ring_polynom3Mon00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst00C46Stdlib5Lists4List8map_cons".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Section RfSlowB2.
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
#[local] Notation new := (round_fa (4 * (Z.of_nat (length (r_fl (pr Σ c))) + rf_newc (pr Σ c) c))).
#[local] Notation WR := (W_R (l_T (lay Σ)) (l_SB (lay Σ)) c (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) (bv_unsigned sp)).

Lemma rsb2_c31 : 1 <= c <= 31.
Proof using Hc.
ltac2:(KReplay.run1 (kr_t_RT_refillslowB2 ()) ["RfSlowB2"] "h04__x1h17__arithh24__ffh38__varmaph45__witp;1p;2p;8p;3p;4p;7p10000p4p710p1000Mp4p710R0p8p1000kp4p710P0p8g001Jj1ITg001jj1HTg002Jj2<Tg002hj18Tg003Fj1GTg0041j14Tg004Oj23Tg0052j2;Tg005Uj11Tg006:j19Tg006_j1FTg007Aj8ETg007ej2BTg008Gj2@Tg008aj2?Tg009Mj3>Tg009gj3=Tg00:Fj4ATg00;8j20Tg00;Tj27Tg00;oj4CTg00<Zj7DTg00=>j7:Tg00=bR0f1R1g00>@f0R2CCp=5P1g00>gR3g00?FR4P4g00?fR5P2g00@FFDp=2f2R6P3P4P4P5P1P2F:p=6g00@fR7#I%H71<01%80%G0R7P3P4P4P5g00ARR3#4R8,301;03R9'5,27R:%13#1#1R3#9#4R;,30,59,27567%F4%13#4R3,30,59,27967:GE1B75P2P6g00B7R7g00BWR5'@1?26=>75dg00C7==01CAb2b3b4X001082102;'710811013'7[^00P2p,1cp,2HcO2b1o"). Qed.

Definition rr_eff2 : SyscallEffect :=
  mkEffect (Z_to_bv 64 (fa (l_SB (lay Σ)) c + r_mfa (pr Σ c))) []
    [(Z_to_bv 64 (fa (l_SB (lay Σ)) c + r_mfa (pr Σ c)),
      Z_to_bv 64 (round_fa (4 * (Z.of_nat (length (r_fl (pr Σ c))) + rf_newc (pr Σ c) c)) - r_mfa (pr Σ c)))].

Lemma rr_slowB2 : r_mfa r < 4 * (nf + newc) ->
  forall ms, rr_svc2 Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc ms ->
  evt asegs (rf_post Σ c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m) (nretA ms rr_eff2).
Proof using HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP Hslow HGV.
intros Hlt ms Hs.
destruct Hs as (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & m2 & junk & gjunk & ws & chs1 & rand & exh & pad & nal & nfr & q0 & q1 & q2 & q3 & mm0 & md0 & Ems & MU & WM & MI2 & GC & Hnal & Hpad & Hchs & Hws4 & Hfirst & RW & PC2 & PCO & STm & BY & SHW).
subst ms.
pose proof rsb2_c31 as Hc31.
assert (RM : rf_mfa r c = round_fa (4 * (nf + newc)) /\ round_fa (4 * (nf + newc)) <= 2 ^ 29 /\ r_mfa r < round_fa (4 * (nf + newc))
  /\ round_fa (4 * (nf + newc)) mod 2 ^ 18 = 0 /\ 4 * (nf + newc) <= round_fa (4 * (nf + newc))) by (eapply rm_new; eassumption).
assert (SN : 0 < msz /\ msz mod 0x40000 = 0 /\ mu + msz <= 0xE0000000 /\ mu + msz < au + (n - nf) * ClassSize c + 0x40000
  /\ au + (n - nf) * ClassSize c <= mu + msz /\ 1 <= n <= 8 /\ 0 <= au <= mu /\ mu < au + (n - nf) * ClassSize c /\ mu mod 2 ^ 18 = 0
  /\ 0 <= r_mfa r <= 2 ^ 29 /\ r_mfa r mod 2 ^ 18 = 0) by (eapply rr_slow_nums; eassumption).
assert (BN : 0 <= au /\ au <= mu /\ n <= nf + newc /\ 0 <= newc /\ newc * S <= mu + msz - au
  /\ 4 * (nf + newc) <= rf_mfa r c /\ S mod 8 = 0 /\ mu mod 8 = 0 /\ msz mod 8 = 0 /\ 1 <= n <= 8 /\ 32 <= S
  /\ au mod 8 = 0 /\ S * (Z.of_nat (length (r_st r)) + newc) <= 2 ^ 31 /\ S <= 65536) by (eapply rb_nums; eassumption).
assert (HSBok : SB_ok (l_ACEIL L) SB) by (eapply rr_SB; eassumption).
assert (HTS : tsep (l_ACEIL L) SB T TCX) by (eapply rr_tsep; eassumption).
assert (HLOH : kHighShadowEnd + 8 <= lo) by (eapply rr_lo; eassumption).
assert (HRW : reg_wf c r) by (eapply rr_regwf; eassumption).
assert (HFA : fa_ok (refillΣ Σ c)) by (eapply refill_fa_ok; [exact Hc31 | exact HW0]).
pose proof (refillΣ_facts Σ c) as RF. destruct RF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RFpr).
pose proof (HFA c Hc31) as FA1. rewrite RFpr in FA1.
pose proof (rf_char (pr Σ c) c Hc31 HRW) as RC. destruct RC as (RC1 & RC2).
assert (RNS : rf_slowb (pr Σ c) c = true) by (unfold rf_slowb; apply Z.ltb_lt; exact Hslow).
assert (RMF : r_mfa (refill_reg r c) = round_fa (4 * (nf + newc))).
{ rewrite RC1. cbn [r_mfa]. unfold rf_mf. rewrite RNS. destruct RM as (RM1 & _). exact RM1. }
rewrite RMF in FA1.
assert (HSHJ : exists shj, rw_cells asegs m2 (shad (fa SB c + r_mfa r)) [CB (Z.to_nat ((round_fa (4 * (nf + newc)) - r_mfa r) / 8)) shj]).
{ destruct SHW as (_ & SH2). 
  assert (FX : round_fa (4 * (nf + newc)) <= Z.min (faext (refill_reg r c)) kFaCap).
  { unfold faext. destruct RM as (RM1 & RM2 & RM3 & RM4 & RM5). unfold kFaCap.
    destruct (length (r_st (refill_reg r c)) =? 0)%nat eqn:E.
    - apply Nat.eqb_eq in E. unfold famax in FA1. rewrite E in FA1. cbn in FA1. unfold round_fa in FA1. cbn in FA1. lia.
    - unfold famax in *. lia. }
  set (esn := (round_fa (4 * (nf + newc)) - r_mfa r) / 8) in *.
  destruct SN as (SN1 & SN2 & SN3 & SN4 & SN5 & SN6 & SN7 & SN8 & SN9 & SN10 & SN11).
  destruct RM as (RM1 & RM2 & RM3 & RM4 & RM5).
  assert (HE : shad (fa SB c + r_mfa r) + esn <= shad (fa SB c + Z.min (faext (refill_reg r c)) kFaCap)).
  { unfold shad, fa, rb in *. unfold esn. unfold kFaCap in *. lia. }
  assert (HE2 : shad (fa SB c) <= shad (fa SB c + r_mfa r) + esn) by (unfold shad, fa, rb in *; unfold esn; lia).
  destruct (stk_split asegs m2 _ (shad (fa SB c + r_mfa r) + esn) _ SH2 (conj HE2 HE)) as (S1 & S2).
  destruct (stk_carve asegs m2 _ _ (Z.to_nat esn) S1) as (S3 & shj & S4).
  { unfold esn. rewrite Z2Nat.id by (unfold shad, fa, rb in *; lia). unfold shad, fa, rb in *. lia. }
  exists shj. rewrite Z2Nat.id in S4 by (unfold esn; lia). 
  replace (shad (fa SB c + r_mfa r)) with (shad (fa SB c + r_mfa r) + esn - esn) by lia. exact S4. }
destruct HSHJ as (shj & HSHJ).
assert (HU2 : 0 <= usp - 1024 /\ l_ACEIL L + 0x400 <= usp /\ usp <= 2 ^ 47) by (eapply rr_usp; eassumption).
assert (HU : bv_unsigned (Z_to_bv 64 (usp - 32)) = usp - 32).
{ apply unsigned_lit. pose proof (bv_unsigned_in_range 64 sp) as Hr. unfold bv_modulus in Hr. cbn [Z.of_N] in Hr. lia. }
assert (HNEWC : pfa_newc au mu msz S = newc) by reflexivity.
assert (HMSZ : msz = umap_size au mu (n - nf) S) by reflexivity.
destruct SN as (SN1 & SN2 & SN3 & SN4 & SN5 & SN6 & SN7 & SN8 & SN9 & SN10 & SN11).
destruct BN as (BN1 & BN2 & BN3 & BN4 & BN5 & BN6 & BN7 & BN8 & BN9 & BN10 & BN11 & BN12 & BN13 & BN14).
destruct RM as (RM1 & RM2 & RM3 & RM4 & RM5).
eapply evt_cut.
- unfold rr_eff2.
  refine (gfa_B2_spec PCP PCP_stmt PCP_framed (Z_to_bv 64 refill_retB) (Z_to_bv 64 (usp - 32)) gp t0' t1' t2' a6' (Z_to_bv 64 P) (Z_to_bv 64 n)
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m2 (l_ACEIL L) SB c R (P + 16) n nf (r_mfa r) (round_fa (4 * (nf + newc)))
            au mu msz (shad (rb SB c + mu)) (msz / 8) (shad (fa SB c + r_mfa r)) ((round_fa (4 * (nf + newc)) - r_mfa r) / 8) T TCX mm0 md0 shj ws chs1 rand exh pad nal nfr q0 q1 q2 q3 lo gjunk
            HSBok Hc31 eq_refl _ _ _ _ _ HMSZ _ _ _ Hws4 _ eq_refl _ eq_refl eq_refl eq_refl eq_refl HTS _ Hchs Hpad Hnal GC HSHJ _ HLOH _ _ MI2).
  all: first [ lia | (rewrite ?HU; unfold pc_addr; lia) ].
- intros ms' Pst.
  destruct Pst as (u0 & u1 & u2 & a1' & a2' & a3' & a4' & a5' & a6'' & a7' & v3 & v4 & v5 & v6 & m3 & -> & MU3 & WM3 & MI3 & LK & CORE & TAIL & FL & CHA & RZ1 & RZ2 & RZ3 & RZ4 & RZ5 & MG & TCs & PCm & STf).
  rewrite (ret_pc_even refill_retB) by (unfold refill_retB; first [reflexivity | lia]).
  pose proof (rr_geo _ ltac:(eassumption)) as GEO.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13).
  destruct HSBok as (SB1 & SB2 & SB3 & SB4).
  assert (MW : munch WR m m3).
  { eapply munch_trans; [exact MU|]. eapply munch_weaken; [|exact MU3].
    unfold gfa_B2_W, W_R, pc_addr, fa, shad. rewrite HU. solve_sub_fp. }
  assert (WM' : wmono asegs m m3) by exact (wmono_trans asegs _ _ _ WM WM3).
  assert (SHW' : shw_rep SB c (refill_reg r c) m3) by exact (shw_rep_wmono _ _ _ _ _ SHW WM3).
  assert (STK' : stk asegs m3 (rb SB c + au) (rb SB c + (mu + msz))).
  { apply (stk_merge asegs m3 _ (rb SB c + mu)).
    - exact (stk_wmono _ _ _ _ STm WM3).
    - eapply rw_cells_stk; [|exact RZ1]. cbn [cells_size csize cbytes]. rewrite Nat.add_0_r, Z2Nat.id by lia. lia.
    - lia. }
  pose proof HTS as (TT1 & TT2 & TT3 & TT4 & TT5 & TT6 & TT7 & TT8 & TT9).
  assert (BYT' : bytes_at asegs m3 (shad (rb SB c + au)) (farun ((mu + msz - au) / 8))).
  { assert (Esplit : (mu + msz - au) / 8 = (mu - au) / 8 + msz / 8) by lia.
    rewrite Esplit. rewrite bytes_farun_split by lia. split.
    - eapply bytes_at_transport; [exact BY | exact MU3 |].
      unfold gfa_B2_W, farun. rewrite repeat_length, Z2Nat.id by lia. rewrite HU.
      clear - HU Hc31 SB1 SB3 SB4 TT8 G4 G9 G10 G11 G13 BN1 BN2 BN7 BN8 BN9 BN10 BN12 SB2 SN1 SN2 SN3 SN10 SN11 RM1 RM2 RM3 RM4 HU2 HLO HLOH.
      unfold fa, rb, shad, pc_addr, rinfo, RIS_of, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, kHighShadowEnd in *.
      destruct TT8 as [TT8 | TT8]; dsolve_all.
    - replace (shad (rb SB c + au) + (mu - au) / 8) with (shad (rb SB c + mu)) by (unfold shad, rb; lia).
      apply farun_of_cells; [lia | exact RZ2]. }
  pose proof HRW as (HW1 & HW2 & HW3 & HW4 & HW5 & HW6 & HW7 & HW8 & HW9 & HW10 & HW11).
  pose proof (rf_slow (pr Σ c) c Hc31 HRW Hslow) as RS. destruct RS as (RS1 & RS2).
  set (W0 := ws ++ repeat (Z_to_bv 64 0) (Z.to_nat ((round_fa (4 * (nf + newc)) - r_mfa r) / 4))) in *.
  assert (LW0 : Z.of_nat (length W0) = round_fa (4 * (nf + newc)) / 4).
  { unfold W0. rewrite app_length, repeat_length, Nat2Z.inj_add, Z2Nat.id by lia. lia. }
  assert (FST : firstn (length (r_fl r)) W0 = map (cpw c) (r_fl r)).
  { unfold W0. rewrite firstn_app. replace (length (r_fl r) - length ws)%nat with 0%nat by lia. simpl. rewrite app_nil_r. exact Hfirst. }
  assert (NR : reg_rep SB c (refill_reg r c) m3 /\ (forall i, (length (r_st r) <= i)%nat -> nth_error (r_st (refill_reg r c)) i = Some CkIdle -> pchunk SB c i CkIdle m3)).
  { refine (rr_newreg Σ c HW0 Hc31 Hslow m3 W0 LK _ _ FL _ _ STK' BYT' SHW').
    - rewrite RM1. exact CORE.
    - do 9 eexists. exact TAIL.
    - lia.
    - exact FST. }
  destruct NR as (NR1 & NR2).
  assert (CHS' : exists chs', u32arr asegs m3 (P + 16) chs' /\ length chs' = 16%nat /\ firstn (Z.to_nat n) chs' = map (cpw c) (refill_ca r c)).
  { pose proof (rf_fl_len (pr Σ c) c BN4) as HDL.
    assert (HLfl : length (rf_fl (pr Σ c) c) = (length (r_fl r) + Z.to_nat newc)%nat) by (unfold rf_nf in HDL; lia).
    assert (EQN : rf_nc (pr Σ c) c = rf_newc (pr Σ c) c) by (unfold rf_nc; rewrite RNS; reflexivity).
    assert (EQF : rf_fl2 (pr Σ c) c = rf_fl (pr Σ c) c) by (unfold rf_fl2, rf_fl; rewrite EQN; reflexivity).
    pose proof (rf_fl2_idle (pr Σ c) c Hc31 HRW) as FI. rewrite EQF, EQN in FI.
    assert (HCW : firstn (length (rf_fl (pr Σ c) c)) (carve W0 (nf + newc) au S (Z.to_nat newc)) = map (cpw c) (rf_fl (pr Σ c) c)).
    { rewrite HLfl. replace (nf + newc) with (Z.of_nat (length (r_fl r) + Z.to_nat newc)) by lia.
      unfold rf_fl. apply (carve_prefix (r_fl r) W0 (length (r_st r)) (Z.to_nat newc) c); [exact FST | lia]. }
    eexists. split; [exact CHA|]. split; [rewrite dest_length; exact Hchs|].
    rewrite RS2.
    match goal with |- firstn _ (dest _ _ ?z _) = _ => replace z with (Z.of_nat (length (rf_fl (pr Σ c) c) - Z.to_nat n)) by (unfold rf_nf in HDL; lia) end.
    apply (dest_prefix (rf_fl (pr Σ c) c) _ chs1 c (length (rf_fl (pr Σ c) c) - Z.to_nat n) (Z.to_nat n) HCW).
    - lia.
    - lia.
    - intros i Hi. refine (rr_fl_small c Hc _ _ FI _ i Hi).
      rewrite app_length, repeat_length, Nat2Z.inj_add, Z2Nat.id by lia. lia. }
  assert (PC3 : pc_cells m3 P 0 (MaxCount c) S).
  { unfold pc_cells in *. eapply rw_cells_transport; [exact PC2 | exact MU3 | exact WM3 |]. unfold pc_addr in *. simpl_sizes. unfold gfa_B2_W; cbn [disjoint_from]; simpl_sizes; rewrite ?HU; clear - HU HU2 Hc31 SB1 SB2 SB3 SB4 TT5 TT8 G3 G4 G9 G10 G11 G13 BN1 BN2 BN7 BN8 BN9 BN10 BN12 SN1 SN2 SN3 SN10 SN11 RM2 RM3 RM4 RM5 HLO HLOH ; unfold fa, rb, shad, pc_addr, rinfo, RIS_of, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, kHighShadowEnd in *; destruct TT5 as [TT5|TT5]; destruct TT8 as [TT8|TT8]; dsolve_all. }
  assert (PCO3 : forall j, 1 <= j <= 31 -> j <> c -> pclass_rep T j true (ca Σ j) m3).
  { intros j Hj Hne. apply (pclass_rep_transport _ T j true _ m2 m3 (PCO j Hj Hne) MU3 WM3).
    unfold pclass_avoid. destruct (Z_lt_ge_dec j c); unfold gfa_B2_W; cbn [disjoint_from]; simpl_sizes; rewrite ?HU; clear - HU HU2 Hc31 SB1 SB2 SB3 SB4 TT5 TT8 G3 G4 G9 G10 G11 G13 BN1 BN2 BN7 BN8 BN9 BN10 BN12 SN1 SN2 SN3 SN10 SN11 RM2 RM3 RM4 RM5 HLO HLOH Hj Hne; unfold fa, rb, shad, pc_addr, rinfo, RIS_of, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, kHighShadowEnd in *; destruct TT5 as [TT5|TT5]; destruct TT8 as [TT8|TT8]; dsolve_all. }
  assert (RW3 : rw_cells asegs m3 (usp - 32) [CB 8 junk; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [exact RW | exact MU3 | exact WM3 |]. unfold gfa_B2_W; cbn [disjoint_from]; simpl_sizes; rewrite ?HU; clear - HU HU2 Hc31 SB1 SB2 SB3 SB4 TT5 TT8 G3 G4 G9 G10 G11 G13 BN1 BN2 BN7 BN8 BN9 BN10 BN12 SN1 SN2 SN3 SN10 SN11 RM2 RM3 RM4 RM5 HLO HLOH ; unfold fa, rb, shad, pc_addr, rinfo, RIS_of, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, kHighShadowEnd in *; destruct TT5 as [TT5|TT5]; destruct TT8 as [TT8|TT8]; dsolve_all. }
  assert (STf3 : stk asegs m3 lo (usp - 32)) by (rewrite HU in STf; exact STf).
  eapply rr_finish; try eassumption.
Qed.


End RfSlowB2.
