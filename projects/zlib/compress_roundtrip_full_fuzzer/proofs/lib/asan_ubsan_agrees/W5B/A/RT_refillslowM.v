(* w5b-carry (          ): A/RT_refillslowM.v, from W5A md5                                  *)
(* w5a-carry (            ): A/RT_refillslowM.v, source md5                                 , kr md5                                  *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_refillslowM () := "K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib7Numbers7BinNums1Z02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rI35stdpp4base5NoDup00C35stdpp4base6ElemOfI35stdpp4base<list_elem_of00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5r_mfaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_flC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst7rf_newcC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew8rn_regwfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6reg_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs8round_faC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst6rf_mfaC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst<rf_mfa_factsC56Stdlib6ZArith6BinInt1Z6moduloC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst5rf_nfC56Stdlib6ZArith6BinInt1Z3maxC47Corelib4Init5Logic3iffC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillwf9rf_reg_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt:refill_regC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst7rf_slowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7r_muserC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst6rf_mszC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stC56Stdlib6ZArith6BinInt1Z6to_natC47Corelib5Lists7ListDef6repeatC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_refillst5rf_flC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass8MaxCountC56Stdlib6ZArith6BinInt1Z3divC47Corelib4Init3Nat3subC47Corelib5Lists7ListDef6firstnK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillstmt9refill_caC47Corelib5Lists7ListDef5skipnC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass9ClassSizeI47Corelib4Init9Datatypes6option00C46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01I47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7ClassIDC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega5Tauto8GFormula03K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9LiaTuning9zify_doneK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init5Logic3and01K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op201c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowM7rsm_c31I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00K:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8kUserCapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5kUMapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6kFaCapI47Corelib4Init5Logic4True00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow7rr_svc1I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2rbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed9rmap_regsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState5MSsvcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_rfkit3W_RC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6RIS_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs5rinfoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2faC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs7pc_addrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs6cstatsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree:pfa_cells1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_tailC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3cpwC47Corelib5Lists7ListDef3mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5farunC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2caI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowB7rr_eff1C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7shw_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_lockC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs7ri_coreC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6fl_arrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun4rr_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4T_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun5rr_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs5SB_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun5rr_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun7rr_tsepC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs4tsepC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun6rr_uspC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillrun6rr_geoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow<rr_slow_numsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowB7rb_numsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowM6rm_newC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2<fl_c8_of_stkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_freeA2=stk_two_wordsK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew9shad_add8C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_refillslow<rr_slow_uwinC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_refillnew:shad_mono'C56Stdlib6ZArith6BinInt1Z7div_posC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7shad_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_freeA7shad_hiC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_carveC46Stdlib9micromega;ZifyClasses5mkrelC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_M:gfa_M_postC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS5nretAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree9umap_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState<unsigned_litC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_M:gfa_M_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_popfree_B8pfa_newcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_M7gfa_M_WI47Corelib4Init9Datatypes4prod00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit;all_coveredC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit>sub_fp_coveredC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame6sub_fpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame<munch_weakenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;munch_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame;wmono_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBrw_cells_transportK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans<pclass_avoidC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_transDpclass_rep_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame9stk_wmonoC56Stdlib6ZArith6BinInt1Z5max_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans9farun_lenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5FrameBbytes_at_transportC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame=shw_rep_wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec7evt_cutC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell05C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:pclass_repC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs8pc_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr6u32arrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtK46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_splitC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula06C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_M;gfa_M_cellsK47Corelib4Init9Datatypes4prod01C46Stdlib9micromega;ZifyClasses8or_morphK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00I47Corelib4Init9Datatypes3nat00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_refillslowM7rr_svc2C46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison3PCPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree9pfa_retB1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_popfree>str_regiondataC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapfixed=mmap_ecall_pcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_getfrom_A8gfa_retPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_refill;refill_retBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s>kHighShadowEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7USERWINC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison8PCP_stmtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=R_prim_poison:PCP_framedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_ensurefa8efs_retBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_ensurefa=str_freearray".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Section RfSlowM.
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

Lemma rsm_c31 : 1 <= c <= 31.
Proof using Hc.
ltac2:(KReplay.run1 (kr_t_RT_refillslowM ()) ["RfSlowM"] "h04__x1h17__arithh24__ffh38__varmaph45__witp;1p;2p;8p;3p;4p;7g0000j1ITg000Pj1HTg0010j2<Tg001Nj18Tg001lj1GTg002Wj14Tg0035j23Tg003Xj2;Tg004;j11Tg004`j19Tg005Ej1FTg005gj8ETg006Kj2BTg006mj2@Tg007Gj2?Tg0083j3>Tg008Mj3=Tg008lj4ATg009^j20Tg00::j27Tg00:Uj4CTg00;@j7DTg00;dj7:Tg00<HR0f1R1g00<ff0R2CCp=5P1g00=MR3g00=lR4P4g00>LR5P2g00>lFDp=2f2R6P3P4P4P5P1P2F:p=6g00?LR7#I%H71<01%80%G0R7P3P4P4P5g00@8R3#4R8,301;03R9'5,27R:%13#1#1R3#9#4R;,30,59,27567%F4%13#4R3,30,59,27967:GE1B75P2P6g00@]R7g00A=R5'@1?26=>75dg00A]==01CAb2b3b4X001082102;'710811013'7[^00P2p,1cp,2HcO2b1o"). Qed.

Definition rr_svc2 (ms : machine_state) : Prop :=
  exists (t0' t1' t2' a6' t3' t4' t5' t6' : word) (m2 : mem) (junk gjunk : list byte) (ws chs1 : list word) (rand : word)
         (exh : byte) (pad : list byte) (nal nfr q0 q1 q2 q3 : Z) (mm0 md0 : word),
    ms = MSsvc (rmap_regs (Z_to_bv 64 efs_retB) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (usp - 32)) - 128 - 64)) - 48))
                         gp (Z_to_bv 64 tpA) t0' t1' t2' a6' (fa SB c + r_mfa r) (round_fa (4 * (nf + newc)) - r_mfa r)
                         (Z_to_bv 64 str_freearray) (Z_to_bv 64 S) (Z_to_bv 64 INST) (Z_to_bv 64 1152921504606846976) (Z_to_bv 64 1500)
                         (Z_to_bv 64 16140901064495857663) s10 s11 t3' t4' t5' t6') F
                (Z_to_bv 64 mmap_ecall_pc) (Z_to_bv 64 222) fc None m2 (seg_rom asegs)
    /\ munch WR m m2 /\ wmono asegs m m2 /\ mem_inv asegs m2
    /\ gfa_M_cells PCP m2 (Z_to_bv 64 (usp - 32)) (Z_to_bv 64 refill_retB) (Z_to_bv 64 P) (Z_to_bv 64 n) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         gjunk SB c R (P + 16) n nf (r_mfa r) au mu msz (shad (rb SB c + mu)) (msz / 8) T TCX mm0 md0 ws chs1 rand exh pad nal nfr
         q0 q1 q2 q3 lo
    /\ 0 <= nal < 2 ^ 64 /\ length pad = 3%nat /\ length chs1 = 16%nat
    /\ 4 * Z.of_nat (length ws) = r_mfa r /\ firstn (length (r_fl r)) ws = map (cpw c) (r_fl r)
    /\ rw_cells asegs m2 (usp - 32) [CB 8 junk; C8 s1; C8 s0; C8 ra] /\ pc_cells m2 P 0 (MaxCount c) (ClassSize c)
    /\ (forall j, 1 <= j <= 31 -> j <> c -> pclass_rep T j true (ca Σ j) m2)
    /\ stk asegs m2 (rb SB c + au) (rb SB c + mu) /\ bytes_at asegs m2 (shad (rb SB c + au)) (farun ((mu - au) / 8))
    /\ shw_rep SB c (refill_reg r c) m2.

Lemma rm_new : r_mfa r < 4 * (nf + newc) ->
  rf_mfa r c = round_fa (4 * (nf + newc)) /\ round_fa (4 * (nf + newc)) <= 2 ^ 29 /\ r_mfa r < round_fa (4 * (nf + newc))
  /\ round_fa (4 * (nf + newc)) mod 2 ^ 18 = 0 /\ 4 * (nf + newc) <= round_fa (4 * (nf + newc)).
Proof using HW0 Hc HROOM Hslow.
ltac2:(KReplay.run1 (kr_t_RT_refillslowM ()) ["RfSlowM"] "p'0h01Hh14__x1h22Hah34__x2h44__x3h54__x4h62_Hh77__arithh84__ffh98__varmaph:5__with;1zh<2A2h=2A3h>3HWRh?2W5h@4__p1hA6__sat6hB4__x5hC2A1hD1EhE2E1hF2H0hG2H1hH2H2hI2H3hJ2H4hK3HWchL4Hc31hM5HgrowhN3_H0hO3_H1hP3_H2hQ3_H3hR6__sat3hS6__sat4hT6__sat5hU6__sat7hV1ahW1bhX4cstrhY1ihZ1rh[2sti002sti011np&0p;1p;2p;4p;3p;6p;5p;7p;8p100B;p4p7210g00BgR0p4p710p8g00CER1p4p710R2p100CZR3p4p710p8P2P3p4p7210p8P2p100Cnp4p710p8g002Wj1:Tg009^j21Tg004;j1=Tg00::R2j20Tg00DJk20PTg00Eij1gTg004`j16Tg00GKj1_Tg00Hlj2HTg00ILj1NTg00Ilj2rTg00KSj25Tg00L0j27Tg00LMj22Tg00Lik40JTg00NRj2KTg00P5k10CTg006mj2PTg00Q]k20:Tg0083j3>Tg00R:k206Tg00RZk403TP0j6~Tg00S5j2zTg00T[j3xTg00VGj2CTg00Vgj1uTg00XLj2sTg00Xij2qTg00YBj2RTg00Y_j5oTg00[Hj2nTg00]4j5mTg00^[j1jTg00`?j2kTg00aej1WTg00cFj1MTg00cfk30OTg00dEk30NTg00dbk20MTg00fGk10ITg00gkj2TTg00hHk20FTg00h_k30ETg00i>k40DTg000Pj1iTg00jbk20BTg00lMk30ATg00lkj6JTg00mGk10?TP1k20>Tg00nlk10=Tg00oNk30<Tg00olk20;Tg010Nj3bTg010ok109Tg012Rk108Tg0144k107Tg015Wj2aTg016?j3XTg0000k105Tg0010j2FTg001Nk104Tg001lk102Tg016ck601Tg003Xj2DTg0035j2ETg005Ej1yTg017Gj1\Tg017ej3^Tg006Kj2wTg007Gj2{Tg008Mj3|Tg008lj4vTg018Hk100Tg018mj1@Tg019Lj2?Tg01:5j2[Tg01:aj3`Tg01;Aj1tTg01;_j4LTg01<=j3OTg01<`j3STg01=Cj2ZTg01>4j2cTg01>Uj1dTg01>nj3eTg01?Uj2fTg01A:j1pTg01AXk20@Tg01B9j3VTg01Bbj2hTg01CNj4GTg00:Uj4UTg00;@k70GTg00;dk70HTg005gj8lTg01Cik30KTg01DRk60LTg00<HR1f1R0f0R33>p=<%63#6#6#6p=Ag00A]R49>13p=91143p=3%63#6p=}P1P0g00<fP3CUp=IP0g00=MR5g00=lR6P6g00>LR7P3g00>lK0Gp=4f2R8P5P6P6P7P0P3K0Hp=]f3R9P5P6P6P7P8P0P3Glp=8B0K103p=;P1P0g01E6P3CUp=QP1P0g01E]P3CUp=BP0P5P6P6P7P3J0Lp=Yg01FDg00@8R:#:R;p,1cR<'1%=:R=#=R>#=#=#:R?,1<'0p,2ΣR@00P<RA#gRB%6:RC#6RD#:RE%_A,H1RF#NRG1rA<RH'5'7RI'2RJP@P<p,3HW0P0H0J1K<Ag00@]R@g00A=RKP@P1P3&0CIRLPBn0100000020000/<LXW@1P1L20:BIRMA>@MKRMPJ[PM\J206BIP0H03E~1zA<RJ/<LRMePMAxA<011BJRN%AD#A#A#ARO#:RP,CJ#9RQ%uA/5H,7ERR/1JRS15RP,sB,1J12BJ12BR'q'0RR'0RT'0RU'0P2PNPU%:CRV%6>#=R>#:RW'RRX,1LRY12BLRZ%=D#6R[#:R\,RVR],CLR^#9R_11ILR`'0Ra'0Rb'0Rc,0MRdP3P2PQPTPdP3P2PSPRPdP3PAP<f@f>p,5HROOMDo1nA<Re,K<PAP<fAf?p,5HslowDmg01GnRf%jA1kA<'5PJg01IRRg%WAg01K5Rh%MH60Og40N20MA<Ri,H1&0I</TV#M+0FRj>0E1iH0DRk7>eRl%i120BA<B0A1ji3>Rj'0P2PlPjPdP3PfPe1K<3XZff5RfPkP0EJ1K<kReP3PeP2%jkRe#3g01LX,1e'0Rig01N=RA,Ce#9Rm&0?<Rn%WkRo,Hg#NRp'7Rq/1eRr15qn,2eRe%gkRs#3g01O_Rt,1s'0Ru1CsA#9%_kRk,H1#N,7E/1s20>1k%33Rs123p'0&0=g%M3:0<go20;gh3>'0XY1=b1kPgp-0RkP3g01QBRh11;3&093/53/1n&083$07,<<'0'0R<P<Phn01100000400101011010100X[g=bgo1RV?,1q'0'0'0'0'0Rq'0R?'0Ro'0Rg'0R<PdP3P2PmPgPdP3P2PrPoPdP3P2PeP?PdP3P2PuPqPdP3P1PJ113t,0sX;1P0PLfYEJ%3LRs11Lt'0P1PJ1C3P#9X;1fRPLfZEJ1CLPRt#9P1PJ11I3X;1fOPLf[EJP`PMPcf\PYPb1aVW124VRb%3W124X[[%3VRYAXVW0VhW2%3X\h^2Yg00?LRW$05Rc%iWRM1F10&041RI&021RJPJP5P6P6P7P9J011D1:R5%6O#}#A#A#:RO,E1'I,4J5]J%y6R61E1VRd%\>5^1,I5,4JC81wJ7R7P3P81P@K1{38=>@KdA|140CvRKb8b9b:X11X@k113O,00110X[^11^@kP3PsPLPfO3b7bAbUPZPa&00F%3Gg01Q^RF#@Ra#@RZ,?1Rk1?1aRa1?1F';RF';g01R=RX'[=`WcPMP1P1f4RO,F1P8%t1R@CLR>P01F19CLPIPJ1E1E1D1=R=1D1DRD5O15S1R21D1CRn'I,4JP6PJ1Q52,4JP61Q5n,4JC8C8P7PKb8b9b:X11X31X41X511589,7E/10159O,7E,201289[[^11^31^41^51P3PHPGPLPBP8f`O6b7bXP_P`1ZLP%3P%3tR`[\s1ZL]%3]RB%3^RG[\s1aV\%3\124]Rs[\bAXV\0VhX2YPB\h^2Y1cL]%9]RY#d1TL]Rh,7]/5^,<L[g01Rig01SO'PRBPse9eL]12^],0Gg01T5RG1fL]RsePs1cLP%9PRs#d1TLPR\,7P/5t,<L[PB124Pe9eLP12tP,0`PG1fLPRGePG%p:-0@1R:%@ZRZ#@#@RG,?15V11?1ZRZAV1:a,;k';';%@G,?1AV1:Z1;ka';';1[FX'h'h=`WcPMP1P>P0P11F1fP9P@CLCLPIPJPJ1E1PRI1E14R4'B,4J,YJP6%=C,D19S1I=O1n,B=,4JC8P6PJ1I45,4J%\[9^1dRd,Q5,4J5]JP6PJPJ1Bd4,4J,YJP6AS1dD=O15,B=,4JC8P6PJ1Bn4,4JP61B54,4JC8C8C8C8P7PKb8b9b:X11X31X41X51XB1g01TQRK\s17Pf/58,<9[%30120]'0PK\Yf6RY,7]/59,<f[%9OROPO[[[[^11^31^41^51^B1P3P\PhPLPtP^P9PfPYf<O9b7P_ebJbIbHbGbFb0bRbSbTbAP3CGCGCGCGb=b<b?XQqX?uP0P3O2n2011000000121000000X0?XPeP0P3O2n2011000000121000000X0oXOrP0P3O2n2011000000121000000X0gXNmP0P3O2n2011000000121000000X0<X6iP0P3O2n2011000000121000000b0b>X6jXElP0P3O2n2001000000121000000bVb>X6RX=SP0P3O2n2001000000121000000X0TX<QP0P3O2n2001000000121000000X0UXCNP0P3O2n2001000000121000000b0bDbKWMbLo"). Qed.

Lemma rr_slowM : r_mfa r < 4 * (nf + newc) -> forall ms, rr_svc1 Σ m c lo ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc ms ->
  evt asegs rr_svc2 (nretA ms (rr_eff1 Σ c)).
Proof using HW0 HA Hc Hca HROOM MI ST HLO HLO2 HSP Hslow HGV.
intros Hnew ms HS.
unfold rr_svc1 in HS.
destruct HS as (t0 & t1 & t2 & a6 & t3 & t4 & t5 & t6 & m1 & gjunk & junk & ws & chs1 & rand & exh & pad & nal & nfr & q0 & q1 & q2 & q3
  & Hms & MU1 & WM1 & MI1 & PF & RW1 & LK & RC & RT & Hnal & Hpad & FL & Hws & Hfws & U32 & Hchs & IC & TC & PS & STT & SHW0 & STR & BA & RWJ & PC1 & PCL).
subst ms.
epose proof (rr_slow_nums _ _ HW0 Hc HROOM Hslow) as NUMS.
epose proof (rb_nums _ _ HW0 Hc HROOM Hslow) as NB.
pose proof (rm_new Hnew) as RM.
epose proof (rr_slow_uwin _ _ HW0 Hc HROOM Hslow) as UW.
epose proof (rr_SB _ HW0) as HSB. epose proof (rr_SB _ HW0) as HSBc. epose proof (rr_tsep _ HW0) as HTSc.
epose proof (rr_tsep _ HW0) as HTS.
epose proof (rr_lo _ _ HW0 HLO) as HLOH.
epose proof (rr_regwf _ _ HW0 Hc) as RGW.
edestruct rr_usp as (U1 & U2 & U3); try eassumption.
destruct NUMS as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & N11).
destruct NB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14).
destruct RM as (RM1 & RM2 & RM3 & RM4 & RM5).
destruct HSB as (HSB1 & HSB2 & HSB3 & HSB4).
destruct HTS as (HT & HTX1 & HTX2 & HTX3 & HTS1 & HTS2 & HTS3 & HTS4 & HTS5).
destruct HT as (HT1 & HT2 & HT3 & HT4 & HT5).
assert (Esp : bv_unsigned (Z_to_bv 64 (usp - 32)) = usp - 32).
{ apply unsigned_lit. lia. }
assert (Hc31 : 1 <= c <= 31) by lia.
(* shadow of the new extent *)
destruct (rf_slow (pr Σ c) c Hc31 RGW ltac:(unfold rf_nf; lia)) as (RF1 & _).
assert (SHW : shw_rep SB c (refill_reg r c) m1) by exact SHW0.
rewrite RF1 in SHW0. unfold shw_rep in SHW0. cbn [r_muser] in SHW0.
destruct SHW0 as (SHW1 & _).
assert (Emin : Z.min (mu + msz) USERWIN = mu + msz) by (apply Z.min_l; lia).
rewrite Emin in SHW1.
assert (Esh : shad (rb SB c + (mu + msz)) = shad (rb SB c + mu) + msz / 8).
{ unfold shad, rb. Z.div_mod_to_equations. lia. }
destruct (stk_split asegs m1 (shad (rb SB c)) (shad (rb SB c + mu)) (shad (rb SB c + (mu + msz))) SHW1
            ltac:(unfold shad, rb; split; apply Z.add_le_mono_r; apply Z.div_le_mono; lia)) as (_ & SHU).
rewrite Esh in SHU.
destruct (stk_carve asegs m1 (shad (rb SB c + mu)) (shad (rb SB c + mu) + msz / 8) (Z.to_nat (msz / 8)) SHU
            ltac:(rewrite Z2Nat.id by lia; lia)) as (_ & shj & SHJ).
rewrite Z2Nat.id in SHJ by lia.
replace (shad (rb SB c + mu) + msz / 8 - msz / 8) with (shad (rb SB c + mu)) in SHJ by lia.
(* thread cells *)
destruct (stk_split asegs m1 (T + 2768) (T + 2792) (T + 3168) STT ltac:(lia)) as (_ & S1).
destruct (stk_split asegs m1 (T + 2792) (T + 2800) (T + 3168) S1 ltac:(lia)) as (S2 & S3).
destruct (fl_c8_of_stk m1 (T + 2792) ltac:(replace (T + 2792 + 8) with (T + 2800) by lia; exact S2)) as (w0 & W0).
destruct (stk_split asegs m1 (T + 2800) (T + 2872) (T + 3168) S3 ltac:(lia)) as (_ & S4).
destruct (stk_split asegs m1 (T + 2872) (T + 2888) (T + 3168) S4 ltac:(lia)) as (S5 & _).
destruct (stk_two_words m1 (T + 2872) ltac:(replace (T + 2872 + 16) with (T + 2888) by lia; exact S5)) as (mm0 & md0 & W12).
assert (Erb : rb SB c = SB + c * 2 ^ 32) by (unfold rb; reflexivity).
assert (RB1 : SB + 2 ^ 32 <= rb SB c) by (rewrite Erb; lia).
assert (RB2 : rb SB c + 2 ^ 32 <= SB + 2 ^ 37) by (rewrite Erb; lia).
assert (RISv : R = SB + 2 ^ 37 + 128 * c) by (unfold rinfo, RIS_of; reflexivity).
assert (EK : kHighShadowEnd + 1 = 2 ^ 44 + SHB) by (unfold kHighShadowEnd, SHB; reflexivity).
assert (ES : SHB = 2147450880) by (unfold SHB; reflexivity).
assert (Q1 : shad (rb SB c + 2 ^ 32) <= 2 ^ 44 + SHB).
{ unfold shad. clear - HSB1 HSB3 HSB4 RB2 EK. lia. }
assert (Q0a : SHB <= shad (rb SB c + au)).
{ unfold shad. clear - HSB1 RB1 N7 EK ES. lia. }
assert (Q0b : SHB <= shad (rb SB c + mu)).
{ unfold shad. clear - HSB1 RB1 N7 EK ES. lia. }
assert (M1 : shad (rb SB c + au) <= shad (rb SB c + mu)) by (apply shad_mono'; lia).
assert (M2 : shad (rb SB c + (mu + msz)) <= shad (rb SB c + 2 ^ 32)) by (apply shad_mono'; lia).
assert (Ebs : shad (rb SB c + au) + (mu - au) / 8 = shad (rb SB c + mu)).
{ unfold shad, rb. Z.div_mod_to_equations. lia. }
eapply evt_mono.
{ eapply (gfa_M_spec PCP PCP_stmt PCP_framed (Z_to_bv 64 refill_retB) (Z_to_bv 64 (usp - 32)) gp t0 t1 t2 a6
    (Z_to_bv 64 P) (Z_to_bv 64 n) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 (l_ACEIL L) SB c R (P + 16) n nf (r_mfa r)
    au mu msz (shad (rb SB c + mu)) (msz / 8) T TCX mm0 md0 w0 shj ws chs1 rand exh pad nal nfr q0 q1 q2 q3 lo gjunk).
  all: rewrite ?Esp.
  all: try assumption.
  all: try (match goal with |- ?a = ?a => reflexivity end).
  - clear - N6; lia. - clear - Hslow; lia. - unfold rf_msz, rf_au, rf_k, rf_nf; reflexivity.
  - unfold pc_addr; clear - Hc; lia. - clear - HLO2; lia. - clear - HSP; lia. }
intros ms' (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & m2 & gj & Hms2 & MU2 & WM2 & MI2 & GC).
assert (SUB : sub_fp (gfa_M_W (Z_to_bv 64 (usp - 32)) SB c R mu msz (shad (rb SB c + mu)) (msz / 8) T) WR).
{ unfold sub_fp, gfa_M_W, W_R. rewrite Esp. intros x Hx. cbn [outside] in *.
  destruct Hx as (X1 & X2 & X3 & X4 & X5 & _).
  clear - X1 X2 X3 X4 X5 M1 M2 Esh N1 N3 N7 RB1 RB2 N8 Esp.
  repeat split; lia. }
assert (MUW : munch WR m m2) by (eapply munch_trans; [exact MU1 | eapply munch_weaken; [exact SUB | exact MU2]]).
assert (DJ1 : disjoint_from (gfa_M_W (Z_to_bv 64 (usp - 32)) SB c R mu msz (shad (rb SB c + mu)) (msz / 8) T)
                (usp - 32) (Z.of_nat (cells_size [CB 8 junk; C8 s1; C8 s0; C8 ra]))).
{ unfold gfa_M_W. rewrite Esp. cbn [disjoint_from cells_size csize]. repeat split; try exact I; clear - HSB1 HSB3 HSB4 HT1 HT3 HTS1 HTS4 U1 U2 U3 N1 N3 N7 Erb RB1 RB2 RISv EK ES Q1 Q0a Q0b Esh Ebs M1 M2 Hc Esp HSP; lia. }
assert (PC2 : pc_cells m2 P 0 (MaxCount c) S).
{ eapply rw_cells_transport; [exact PC1 | exact MU2 | exact WM2 | ].
  unfold gfa_M_W, pc_addr. rewrite Esp. cbn [disjoint_from cells_size csize]. repeat split; try exact I; clear - HSB1 HSB3 HSB4 HT1 HT3 HTS1 HTS4 U1 U2 U3 N1 N3 N7 Erb RB1 RB2 RISv EK ES Q1 Q0a Q0b Esh Ebs M1 M2 Hc Esp HSP ; lia. }
assert (RWJ2 : rw_cells asegs m2 (usp - 32) [CB 8 junk; C8 s1; C8 s0; C8 ra]).
{ eapply rw_cells_transport; [exact RWJ | exact MU2 | exact WM2 | exact DJ1]. }
assert (BA2 : bytes_at asegs m2 (shad (rb SB c + au)) (farun ((mu - au) / 8))).
{ eapply bytes_at_transport; [exact BA | exact MU2 | ]. rewrite farun_len.
  unfold gfa_M_W. rewrite Esp. cbn [disjoint_from]. repeat split; try exact I; clear - HSB1 HSB3 HSB4 HT1 HT3 HTS1 HTS4 U1 U2 U3 N1 N3 N7 Erb RB1 RB2 RISv EK ES Q1 Q0a Q0b Esh Ebs M1 M2 Hc Esp HSP ; lia. }
assert (PCL2 : forall j, 1 <= j <= 31 -> j <> c -> pclass_rep T j true (ca Σ j) m2).
{ intros j Hj Hjc. eapply pclass_rep_transport; [apply PCL; assumption | exact MU2 | exact WM2 | ].
  unfold pclass_avoid, gfa_M_W, pc_addr. rewrite Esp. cbn [disjoint_from]. repeat split; try exact I; clear - HSB1 HSB3 HSB4 HT1 HT3 HTS1 HTS4 U1 U2 U3 N1 N3 N7 Erb RB1 RB2 RISv EK ES Q1 Q0a Q0b Esh Ebs M1 M2 Hc Esp HSP Hj; lia. }
assert (STR2 : stk asegs m2 (rb SB c + au) (rb SB c + mu)) by (eapply stk_wmono; [exact STR | exact WM2]).
assert (SHW2 : shw_rep SB c (refill_reg r c) m2) by (eapply shw_rep_wmono; [exact SHW | exact WM2]).
unfold rr_svc2.
exists t0', t1', t2', a6', t3', t4', t5', t6', m2, junk, gj, ws, chs1, rand, exh, pad, nal, nfr, q0, q1, q2, q3, mm0, md0.
refine (conj Hms2 _). refine (conj MUW _). refine (conj (wmono_trans asegs m m1 m2 WM1 WM2) _). refine (conj MI2 _). refine (conj GC _). refine (conj Hnal _). refine (conj Hpad _). refine (conj Hchs _). refine (conj Hws _). refine (conj Hfws _). refine (conj RWJ2 _). refine (conj PC2 _). refine (conj PCL2 _). refine (conj STR2 _). exact (conj BA2 SHW2).
Qed.

End RfSlowM.
