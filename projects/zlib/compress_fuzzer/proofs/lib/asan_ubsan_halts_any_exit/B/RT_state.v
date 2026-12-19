(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/BgA/RT_state.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 326 of its 532 lines of code are new or changed and 19 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow R_sizeclass.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface R_prim_defs R_depot_defs R_fs_defs R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_c_RT_state () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4rtsA00I47Corelib7Numbers7BinNums1Z00K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6rt_potK47Corelib4Init5Logic3and01I47Corelib4Init5Logic2eq00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7layoutA00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3layK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4rtsA01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2prC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2caC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7ca_initC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3secC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8sec_nresC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2awC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2qlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2qgC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3depC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3fs0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3fs2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3fs4C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7ia_initC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6creditC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4liveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6framesI47Corelib4Init5Logic3and00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5regst00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5secst00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5batchI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs5depot00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4fsst00I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8rt_eagerC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9rtA_allowI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7rt_mapsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6secsumC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5qentsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8chargeΣ".
Ltac2 kr_t_RT_state () := "C46Stdlib5Lists4List2hdC47Corelib5Lists7ListDef3mapI47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes6lengthC35stdpp4base6ElemOfC46Stdlib5Lists4List8flat_mapC46Stdlib5Lists4List:fold_rightI35stdpp4base<list_elem_of00C46Stdlib5Lists4List7existsbc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5batchC47Corelib4Init9Datatypes3appI35stdpp4base5NoDup00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3layc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9layout_okc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7regs_wfc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7live_wfc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6sec_wfc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7quar_wfc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5fs_wfc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9budget_wfc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3depK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7dep_invc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8rt_countI47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01C47Corelib4Init5Logic7and_indc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5rt_wfc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6rt_wf0C47Corelib4Init5Logic3iffc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5l_DNBc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5l_SSBc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7l_ACEILC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs8depot_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs3d_nC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs5d_toti99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4rtsA00K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6of_natc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7sum_clsK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses6eq_iffK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes7nat_indK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z8inj_succK47Corelib4Init9Datatypes3nat01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega:ZMicromega;ZArithProof01C47Corelib4Init5Logic8eq_ind_rc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8scl_monoK46Stdlib9micromega=RingMicromega3Op201C47Corelib4Init5Logic3notC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00K46Stdlib9micromega7EnvRing5PExpr04K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7scl_extC47Corelib4Init5Logic6eq_indC46Stdlib9micromega;ZifyClasses9not_morphC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z;div_le_monoC56Stdlib6ZArith6BinInt1ZDmul_le_mono_nonneg_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_prim_defs8round_faK46Stdlib9micromega=RingMicromega3Op205c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4r_stC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_prim_defs;round_fa_geK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5famaxi99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5regst00i99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4ckst00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass6rz_logC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z7compareC56Stdlib6ZArith6BinInt1Z7div_posC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega5Tauto8GFormula01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass6neededC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass7rz_sizeC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z=mod_pos_boundc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4smszK46Stdlib9micromega5Tauto8GFormula06I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3secc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8sec_nresc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3s_nc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4s_mbI47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3sndc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5apartI47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5pg_dnc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5pg_upK47Corelib4Init9Datatypes4prod01c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6secsumC46Stdlib5Lists4List?Forall_cons_iffc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5l_PRBc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5l_FSBc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state>startup_grantsc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8smsz_posC47Corelib4Init9Datatypes8list_indc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8grant_okC46Stdlib5Lists4List9nth_errorc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2awC46Stdlib5Lists4List2Ini99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5secst00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7SEC_MAXI46Stdlib5Lists4List6Exists00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6reg_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass?ClassSize_rangeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass9ClassSizec99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7r_muserc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5r_mfac99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4r_flC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass7ClassIDK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7USERWINc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6kFaCapc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5kUMapc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8kUserCapk99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4ckst01c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2prc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4livec99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6rt_potC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:MCOST_PRIMc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5fa_okC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7scl_updc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8rt_eagerc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2caC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass8MaxCountc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7ca_initc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state=secsum_nonnegc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state:scl_nonnegc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4reg0K47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct4A_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct7A_bytesC47Corelib5Lists7ListDef:Forall_indC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizec99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6creditc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6pot_okc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state?rt_eager_le_potC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface4MEMKc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7CREDIT0c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state@rt_eager_budget0c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_stateAA_bytes_wf_nonnegc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state?rt_eager_nonnegc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9EAGER_MAXc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state:eager_max0C47Corelib4Init5Logic5proj1c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2qlc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state2qgc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3fs0c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3fs2c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state3fs4c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7ia_initc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state6framesk99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4rtsA01c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9rtA_allowI45stdpp9bitvector;definitions2bv00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7rt_mapsc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5qentsc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8chargeΣi99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4fsst00i99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state7layoutA00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<R_depot_defs5depot00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8pot_roomc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9fs_cls_wfC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B9R_fs_defs2NFc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5fs_ofC56Stdlib5Arith8PeanoNat3Nat3eqbC46Stdlib5Lists4List6filterc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state8fss_hintc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9fss_flagsC47Corelib5Lists7ListDef3nthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B9R_fs_defs:frame_addrI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B9R_fs_defs5nbusyc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state;rt_wf_splitc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state=rt_wf0_charge".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition VMLIMIT : Z := 0x400000000.

Definition kUMap : Z := 0x40000.
Definition kFaCap : Z := 0x20000000.
Definition kUserCap : Z := 0xE0000000.

Definition QMAX_G : Z := 0x10000000.
Definition QMAX_L : Z := 0x100000.

Definition SEC_MAX : Z := 8192.

Definition CREDIT0 : Z := 2 ^ 37.
Definition E0_MAX : Z := 2 ^ 26.

Definition EAGER_MAX : Z := 2 ^ 31.
Definition AL0_MAX : Z := 0x95000000.
Definition USERWIN : Z := 2 ^ 31 + 2 ^ 20.
Definition PRIMWIN : Z := 2 ^ 28 + 2 ^ 17 + 2 ^ 26 + 16384.
Definition AMAIN_MAX : Z := 0x11000000 + 31 * PRIMWIN.
Definition VMNEED : Z := E0_MAX + AL0_MAX + AMAIN_MAX + EAGER_MAX.

Record layoutA : Type := mkLayoutA {
  l_sp0 : Z;
  l_top : Z;
  l_PRB : Z;
  l_SB : Z;
  l_PAB : Z;
  l_T : Z;
  l_TCX : Z;
  l_DTV : Z;
  l_FSB : Z;
  l_DNB : Z;
  l_SSB : Z;
  l_f0 : Z;
  l_tid : Z;
  l_maps0 : list (word * word);
  l_al0 : list (Z * Z)
}.

Definition l_ACEIL (L : layoutA) : Z := l_sp0 L - STACK_WIN.
Definition l_RIS (L : layoutA) : Z := l_SB L + 2 ^ 37.

Definition grant_ok (L : layoutA) (b n : Z) : Prop :=
  0 < b /\ b mod 4096 = 0 /\ b + n <= l_ACEIL L
  /\ (b + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= b)
  /\ (b + n <= 0x10000 \/ SEGTOP_A <= b).

Definition apart (b1 n1 b2 n2 : Z) : Prop := b1 + n1 <= b2 \/ b2 + n2 <= b1.

Definition startup_grants (L : layoutA) : list (Z * Z) :=
  [ (l_PRB L, 0x2000011000); (l_PAB L, 0x800000); (l_T L, 4096); (l_TCX L, 0x10000); (l_DTV L, 4096); (l_FSB L, 0xb09000);
    (l_DNB L, 0x100000); (l_SSB L, 0x800000) ].

Definition pairwise_apart (gs : list (Z * Z)) : Prop :=
  forall i j g1 g2, (i < j)%nat -> nth_error gs i = Some g1 -> nth_error gs j = Some g2 -> apart (fst g1) (snd g1) (fst g2) (snd g2).

Definition shadow_res : list (Z * Z) := [(0x7fff7000, 0x10000000); (0x8fff7000, 0x20000000000); (0x2008fff7000, 0xdfff0001000)].

Definition vpos (e : word * word) : bool := Z.ltb 0 (bv_unsigned (snd e)).
Definition maps0_ok (L : layoutA) : Prop :=
  Forall (fun g => In (Z_to_bv 64 (fst g), Z_to_bv 64 (snd g)) (l_maps0 L)) (startup_grants L ++ shadow_res)
  /\ Z.of_nat (length (l_maps0 L)) <= 64 /\ live_bytes (l_maps0 L) <= 2 ^ 45
  /\ Forall (fun e => 0 < bv_unsigned (snd e)) (l_maps0 L).

Definition layout_ok (L : layoutA) : Prop :=
  sp_window_lo <= l_sp0 L <= sp_window_hi /\ l_sp0 L mod 16 = 0
  /\ l_sp0 L - 0xa0 <= l_top L < l_sp0 L - 0xa0 + 4096 /\ l_top L mod 4096 = 0
  /\ grant_ok L (l_PRB L) 0x2000011000 /\ l_SB L mod 2 ^ 16 = 0 /\ l_PRB L <= l_SB L <= l_PRB L + 2 ^ 16
  /\ grant_ok L (l_PAB L) 0x800000 /\ grant_ok L (l_T L) 4096 /\ grant_ok L (l_TCX L) 0x10000
  /\ grant_ok L (l_DTV L) 4096 /\ grant_ok L (l_FSB L) 0xb09000 /\ grant_ok L (l_DNB L) 0x100000
  /\ grant_ok L (l_SSB L) 0x800000
  /\ apart (l_PRB L) 0x2000011000 (l_PAB L) 0x800000 /\ apart (l_PRB L) 0x2000011000 (l_T L) 4096
  /\ apart (l_PRB L) 0x2000011000 (l_TCX L) 0x10000 /\ apart (l_PRB L) 0x2000011000 (l_FSB L) 0xb09000
  /\ apart (l_PRB L) 0x2000011000 (l_DNB L) 0x100000 /\ apart (l_PRB L) 0x2000011000 (l_SSB L) 0x800000
  /\ apart (l_T L) 4096 (l_TCX L) 0x10000 /\ apart (l_T L) 4096 (l_FSB L) 0xb09000
  /\ apart (l_TCX L) 0x10000 (l_FSB L) 0xb09000 /\ apart (l_PAB L) 0x800000 (l_FSB L) 0xb09000
  /\ (l_f0 L = 2 \/ l_f0 L = 3) /\ 1 <= l_tid L < 2 ^ 31
  /\ A_wf (l_al0 L) /\ A_bytes (l_al0 L) <= AL0_MAX
  /\ apart (l_DNB L) 0x100000 (l_SSB L) 0x800000
  /\ maps0_ok L
  /\ pairwise_apart (startup_grants L).

Inductive ckst : Type :=
| CkIdle
| CkAlloc (n : Z)
| CkQuar (n : Z)
| CkBatch.

Record regst : Type := mkReg {
  r_muser : Z;
  r_mfa : Z;
  r_st : list ckst;
  r_fl : list Z
}.
Definition reg0 : regst := mkReg 0 0 [] [].

Record secst : Type := mkSec { s_mb : Z; s_n : Z; s_quar : bool }.

Definition pg_up (x : Z) : Z := ((x + 4095) / 4096) * 4096.
Definition pg_dn (x : Z) : Z := (x / 4096) * 4096.
Definition smsz (n : Z) : Z := pg_up (needed n + rz_size n) + 4096.

Definition batch : Type := (Z * list (Z * Z))%type.
Definition qn (b : batch) : Z := fold_right (fun e acc => snd e + acc) 0 (snd b).
Definition qsum (bs : list batch) : Z := fold_right (fun b acc => qn b + acc) 0 bs.
Definition qbytes (bs : list batch) : Z := qsum bs + 8192 * Z.of_nat (length bs).

Record fsst : Type := mkFs { fss_hint : Z; fss_flags : list Z }.
Definition fs0_init (c : Z) : fsst := mkFs 0 (repeat 0 (Z.to_nat (NF c))).

Definition PC_MALLOC : Z := 0x56fac.
Definition PC_FREE : Z := 0x56e4c.
Definition PC_CALLOC : Z := 0x571e0.

Definition T_MAIN : list (list Z) := traces_of [PC_MALLOC; PC_FREE; PC_CALLOC] SITE_TRACES.

Notation TR_MAX := 5%nat (only parsing).
Definition DEP_BK (h1 : Z) : list Z := bkt h1 :: map (fun tr => bkt (depot_hash tr)) T_MAIN.

Record rtsA : Type := mkRtsA {
  lay : layoutA;
  pr : Z -> regst;
  ca : Z -> list Z;
  ca_init : bool;
  sec : list secst;
  sec_nres : Z;
  aw : list (Z * Z);
  ql : list batch;
  qg : list batch;
  dep : depot;
  fs0 : fsst; fs2 : fsst; fs4 : fsst;
  ia_init : bool;
  credit : Z;
  live : list (Z * Z);
  frames : list (Z * nat)
}.

Definition rtA_live (Σ : rtsA) : list (Z * Z) := live Σ.
Definition rtA_frames (Σ : rtsA) : list (Z * nat) := frames Σ.
Definition rtA_sp0 (Σ : rtsA) : Z := l_sp0 (lay Σ).
Definition rtA_credit (Σ : rtsA) : Z := credit Σ.

Definition prim_uwin (SB c : Z) : Z * Z := (pg_dn (shad (rb SB c)), pg_up (shad (rb SB c + USERWIN))).
Definition prim_fwin (SB c : Z) : Z * Z := (pg_dn (shad (fa SB c)), pg_up (shad (rb SB c + 2 ^ 32))).
Fixpoint allow_prims (SB : Z) (k : nat) : list (Z * Z) :=
  match k with O => [] | S k' => prim_uwin SB (Z.of_nat k) :: prim_fwin SB (Z.of_nat k) :: allow_prims SB k' end.

Definition allow_main (L : layoutA) : list (Z * Z) :=
  (pg_dn (shad 0x10000), pg_up (shad SEGTOP_A))
  :: (pg_dn (shad (l_FSB L)), pg_up (shad (l_FSB L + 0xb09000)))
  :: (pg_dn (shad (l_ACEIL L)), pg_up (shad (2 ^ 47)))
  :: (l_SSB L, l_SSB L + 0x800000)
  :: allow_prims (l_SB L) 31.

Definition rtA_allow (Σ : rtsA) : list (Z * Z) := aw Σ ++ l_al0 (lay Σ) ++ allow_main (lay Σ).

Definition secmap (s : secst) : word * word := (Z_to_bv 64 (s_mb s), Z_to_bv 64 (smsz (s_n s))).
Definition rt_maps (Σ : rtsA) : list (word * word) := map secmap (rev (sec Σ)) ++ l_maps0 (lay Σ).

Fixpoint sum_cls (f : Z -> Z) (k : nat) : Z :=
  match k with O => 0 | S k' => f (Z.of_nat k) + sum_cls f k' end.
Definition rt_eager (Σ : rtsA) : Z :=
  sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31
  + fold_right (fun s acc => smsz (s_n s) + acc) 0 (sec Σ) + 8 * sec_nres Σ.

Definition p_abeg (SB c : Z) (i : nat) : Z := SB + c * 2 ^ 32 + Z.of_nat i * ClassSize c.
Definition p_ubeg (SB c : Z) (i : nat) (n : Z) : Z := p_abeg SB c i + rz_size n.
Definition s_ubeg (s : secst) : Z := s_mb s + 4096 + 2048.

Definition count_st (f : ckst -> bool) (l : list ckst) : nat := length (filter f l).
Definition is_alloc (s : ckst) : bool := match s with CkAlloc _ => true | _ => false end.
Definition is_quar (s : ckst) : bool := match s with CkQuar _ => true | _ => false end.
Definition is_batch (s : ckst) : bool := match s with CkBatch => true | _ => false end.
Definition is_idle (s : ckst) : bool := match s with CkIdle => true | _ => false end.

Definition reg_wf (c : Z) (r : regst) : Prop :=
  0 <= r_muser r <= kUserCap /\ r_muser r mod kUMap = 0
  /\ ClassSize c * Z.of_nat (length (r_st r)) <= r_muser r
  /\ r_muser r < ClassSize c * Z.of_nat (length (r_st r)) + ClassSize c
  /\ 0 <= r_mfa r <= kFaCap /\ r_mfa r mod kUMap = 0 /\ 4 * Z.of_nat (length (r_fl r)) <= r_mfa r
  /\ NoDup (r_fl r)
  /\ Forall (fun i => 0 <= i < Z.of_nat (length (r_st r)) /\ nth_error (r_st r) (Z.to_nat i) = Some CkIdle) (r_fl r)

  /\ Forall (fun st => match st with CkAlloc n | CkQuar n => 1 <= n /\ rz_size n + n <= ClassSize c /\ c = ClassID (needed n)
                                   | _ => True end) (r_st r)

  /\ ClassSize c * Z.of_nat (length (r_st r)) <= 2 ^ 31.

Definition regs_wf (Σ : rtsA) : Prop :=
  (forall c, 1 <= c <= 31 -> reg_wf c (pr Σ c)) /\ (forall c, (c < 1 \/ 31 < c) -> pr Σ c = reg0)

  /\ (forall c, 1 <= c <= 31 ->
        Z.of_nat (length (ca Σ c)) <= MaxCount c /\ NoDup (ca Σ c ++ r_fl (pr Σ c))
        /\ Forall (fun i => 0 <= i < Z.of_nat (length (r_st (pr Σ c)))
                            /\ nth_error (r_st (pr Σ c)) (Z.to_nat i) = Some CkIdle) (ca Σ c))
  /\ (ca_init Σ = false -> forall c, ca Σ c = [])

  /\ (forall c i, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some CkIdle -> In (Z.of_nat i) (ca Σ c ++ r_fl (pr Σ c)))

  /\ (ca_init Σ = false -> forall c, r_st (pr Σ c) = []).

Definition live_wf (Σ : rtsA) : Prop :=
  Z.of_nat (length (live Σ)) <= LIVE_MAX /\ NoDup (map fst (live Σ))
  /\ (forall p n, In (p, n) (live Σ) ->
        (exists c i, 1 <= c <= 31 /\ nth_error (r_st (pr Σ c)) i = Some (CkAlloc n) /\ p = p_ubeg (l_SB (lay Σ)) c i n)
        \/ (exists s, In s (sec Σ) /\ s_quar s = false /\ s_n s = n /\ p = s_ubeg s))
  /\ (forall c i n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkAlloc n) ->
        In (p_ubeg (l_SB (lay Σ)) c i n, n) (live Σ))
  /\ (forall s, In s (sec Σ) -> s_quar s = false -> In (s_ubeg s, s_n s) (live Σ)).

Definition sec_wf (Σ : rtsA) : Prop :=
  Z.of_nat (length (sec Σ)) <= SEC_MAX /\ (sec_nres Σ = 0 \/ sec_nres Σ = 0x4000)
  /\ (sec Σ <> [] -> sec_nres Σ = 0x4000)
  /\ Forall (fun s => 64513 <= s_n s <= 0x8000000 /\ grant_ok (lay Σ) (s_mb s) (smsz (s_n s))
                     /\ apart (s_mb s) (smsz (s_n s)) (l_PRB (lay Σ)) 0x2000011000
                     /\ apart (s_mb s) (smsz (s_n s)) (l_FSB (lay Σ)) 0xb09000
                     /\ Forall (fun g => apart (s_mb s) (smsz (s_n s)) (fst g) (snd g)) (startup_grants (lay Σ))) (sec Σ)
  /\ (forall k1 k2 s1 s2, nth_error (sec Σ) k1 = Some s1 -> nth_error (sec Σ) k2 = Some s2 -> k1 <> k2 ->
        apart (s_mb s1) (smsz (s_n s1)) (s_mb s2) (smsz (s_n s2)))

  /\ Forall (fun s => In (pg_dn (shad (s_mb s)), pg_up (shad (s_mb s + smsz (s_n s)))) (aw Σ)) (sec Σ).

Definition qents (Σ : rtsA) : list (Z * Z) := flat_map snd (ql Σ ++ qg Σ).

Definition qent_ok (Σ : rtsA) (e : Z * Z) : Prop :=
  (exists c i, 1 <= c <= 31 /\ nth_error (r_st (pr Σ c)) i = Some (CkQuar (snd e))
               /\ fst e = p_abeg (l_SB (lay Σ)) c i + rz_size (snd e) - 16)
  \/ (exists s, In s (sec Σ) /\ s_quar s = true /\ s_n s = snd e /\ fst e = s_mb s + 6128).

Definition quar_wf (Σ : rtsA) : Prop :=
  qbytes (ql Σ) <= QMAX_L + 0x10000 /\ qbytes (qg Σ) <= QMAX_G + 0x10000

  /\ Forall (fun b => exists i, nth_error (r_st (pr Σ 24)) i = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σ)) 24 i) (ql Σ ++ qg Σ)
  /\ NoDup (map fst (ql Σ ++ qg Σ))

  /\ Forall (fun b => (length (snd b) <= 1021)%nat) (ql Σ ++ qg Σ)
  /\ Forall (qent_ok Σ) (qents Σ) /\ NoDup (map fst (qents Σ))

  /\ (forall c i, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some CkBatch ->
        c = 24 /\ In (p_abeg (l_SB (lay Σ)) 24 i) (map fst (ql Σ ++ qg Σ))).

Definition fs_cls_wf (c : Z) (f : fsst) : Prop :=
  flags_ok c (fss_flags f) /\ 0 <= fss_hint f < 2 ^ 61 /\ Z.of_nat (nbusy (fss_flags f)) <= 16.
Definition fs_of (Σ : rtsA) (k : nat) : fsst := match k with 0%nat => fs0 Σ | 2%nat => fs2 Σ | _ => fs4 Σ end.
Definition fs_wf (Σ : rtsA) : Prop :=
  fs_cls_wf 0 (fs0 Σ) /\ fs_cls_wf 2 (fs2 Σ) /\ fs_cls_wf 1 (fs4 Σ)
  /\ Forall (fun fk => (snd fk = 0%nat \/ snd fk = 2%nat \/ snd fk = 1%nat)
                      /\ exists p, 0 <= p < NF (Z.of_nat (snd fk)) /\ fst fk = frame_addr (l_FSB (lay Σ)) (Z.of_nat (snd fk)) p
                                  /\ nth (Z.to_nat p) (fss_flags (fs_of Σ (snd fk))) 0 = 1) (frames Σ)
  /\ NoDup (frames Σ) /\ Z.of_nat (length (frames Σ)) <= 16

  /\ (forall k, (k = 0 \/ k = 2 \/ k = 1)%nat ->
        Z.of_nat (nbusy (fss_flags (fs_of Σ k))) = Z.of_nat (length (List.filter (fun fk => Nat.eqb (snd fk) k) (frames Σ))))
  /\ (forall k, (k = 0 \/ k = 2 \/ k = 1)%nat -> fss_hint (fs_of Σ k) <= 2 ^ 14 * (CREDIT0 - credit Σ)).

Definition secsum (Σ : rtsA) : Z := fold_right (fun s acc => smsz (s_n s) + acc) 0 (sec Σ).

Definition famax (r : regst) : Z := round_fa (4 * Z.of_nat (length (r_st r))).

Definition rt_pot (Σ : rtsA) : Z :=
  sum_cls (fun c => r_muser (pr Σ c) + famax (pr Σ c)) 31 + secsum Σ + 8 * sec_nres Σ + MCOST_PRIM * Z.of_nat (length (live Σ)).

Definition pot_ok (Σ : rtsA) : Prop := MEMK * (A_bytes (aw Σ) + rt_pot Σ) + credit Σ <= CREDIT0.

Definition pot_room (Σ : rtsA) : Prop := MEMK * (A_bytes (aw Σ) + rt_pot Σ + MCOST_PRIM) + credit Σ <= CREDIT0.

Definition fa_ok (Σ : rtsA) : Prop := forall c, 1 <= c <= 31 -> r_mfa (pr Σ c) <= famax (pr Σ c).

Definition chargeΣ (Σ : rtsA) (k : Z) : rtsA :=
  mkRtsA (lay Σ) (pr Σ) (ca Σ) (ca_init Σ) (sec Σ) (sec_nres Σ) (aw Σ) (ql Σ) (qg Σ) (dep Σ)
    (fs0 Σ) (fs2 Σ) (fs4 Σ) (ia_init Σ) (credit Σ - k) (live Σ) (frames Σ).

(* ASCII name for chargeΣ (the reference query looks the constant up as RT_state.charge). *)
Definition charge (Σ : rtsA) (k : Z) : rtsA := chargeΣ Σ k.

Definition budget_wf (Σ : rtsA) : Prop :=
  0 <= credit Σ /\ A_wf (aw Σ) /\ pot_ok Σ /\ fa_ok Σ.

Definition dep_inv (D : depot) : Prop :=
  List.NoDup (d_hs D) /\ (forall h, In h (d_hs D) -> h = hash_of (d_hs D) 1 \/ In h (map depot_hash T_MAIN))
  /\ 1 <= d_n D /\ d_tot D <= 6 * d_n D.

Definition rt_count (Σ : rtsA) : Prop :=
  (forall c i n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkQuar n) ->
     In (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16, n) (qents Σ))
  /\ (forall s, In s (sec Σ) -> s_quar s = true -> In (s_mb s + 6128, s_n s) (qents Σ)).

Definition rt_wf0 (Σ : rtsA) : Prop :=
  layout_ok (lay Σ) /\ regs_wf Σ /\ live_wf Σ /\ sec_wf Σ /\ quar_wf Σ /\ fs_wf Σ /\ budget_wf Σ
  /\ depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ))
  /\ d_n (dep Σ) + 2 < 2 ^ 16 /\ d_tot (dep Σ) + 255 < 2 ^ 20 /\ dep_inv (dep Σ).

Definition rt_wf (Σ : rtsA) : Prop :=
  layout_ok (lay Σ) /\ regs_wf Σ /\ live_wf Σ /\ sec_wf Σ /\ quar_wf Σ /\ fs_wf Σ /\ budget_wf Σ
  /\ depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ))
  /\ d_n (dep Σ) + 2 < 2 ^ 16 /\ d_tot (dep Σ) + 255 < 2 ^ 20 /\ dep_inv (dep Σ) /\ rt_count Σ.

Lemma zl14_z31 : Z.of_nat 31 = 31.
Proof. reflexivity. Qed.

Lemma zl14_rtS : forall k, Z.of_nat (S k) = Z.of_nat k + 1.
Proof. intros k. rewrite Nat2Z.inj_succ, Z.add_1_r. reflexivity. Qed.

Lemma zl14_rz_nonneg : forall n, 0 <= rz_size n.
Proof.
  intros n. unfold rz_size. apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia].
Qed.

Lemma zl14_credit_charge : forall Σ k, credit (chargeΣ Σ k) = credit Σ - k.
Proof. intros Σ k. reflexivity. Qed.

Lemma zl14_chg_aw : forall Σ k, aw (chargeΣ Σ k) = aw Σ.
Proof. intros Σ k. reflexivity. Qed.

Lemma zl14_chg_pot : forall Σ k, rt_pot (chargeΣ Σ k) = rt_pot Σ.
Proof. ltac2:(KReplay.run1 (kr_c_RT_state ()) [] "p%1p'2g0000g001HS10g001fQ10g002@f1O1O2i201kpB0120i212ΣpB0121o").
Qed.

Lemma zl14_fs_of_charge : forall Σ k kk, fs_of (chargeΣ Σ k) kk = fs_of Σ kk.
Proof. intros Σ k kk. destruct kk as [|[|[|n]]]; reflexivity. Qed.

Lemma zl14_mcost_nonneg : forall n, 0 <= MCOST_PRIM * Z.of_nat n.
Proof.
  intros n. unfold MCOST_PRIM. apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg; lia | apply Nat2Z.is_nonneg].
Qed.

Lemma rt_wf_split : forall Σ, rt_wf Σ <-> rt_wf0 Σ /\ rt_count Σ.
Proof.
  intros Σ. unfold rt_wf, rt_wf0. tauto.
Qed.

Lemma scl_mono : forall f g k, (forall c, 1 <= c <= Z.of_nat k -> f c <= g c) -> sum_cls f k <= sum_cls g k.
Proof.
  intros f g k. induction k as [|k IH]; intros H.
  - simpl. lia.
  - simpl sum_cls.
    pose proof (zl14_rtS k) as Hs. pose proof (Nat2Z.is_nonneg k) as Hk.
    assert (IH' : forall c, 1 <= c <= Z.of_nat k -> f c <= g c) by (intros c Hc; apply H; lia).
    pose proof (IH IH') as IHs.
    pose proof (H (Z.of_nat (S k)) ltac:(lia)) as Hx.
    lia.
Qed.

Lemma scl_ext : forall f g k, (forall c, 1 <= c <= Z.of_nat k -> f c = g c) -> sum_cls f k = sum_cls g k.
Proof.
  intros f g k. induction k as [|k IH]; intros H.
  - reflexivity.
  - simpl sum_cls.
    pose proof (zl14_rtS k) as Hs. pose proof (Nat2Z.is_nonneg k) as Hk.
    assert (IH' : forall c, 1 <= c <= Z.of_nat k -> f c = g c) by (intros c Hc; apply H; lia).
    pose proof (IH IH') as IHs.
    pose proof (H (Z.of_nat (S k)) ltac:(lia)) as Hx.
    lia.
Qed.

Lemma scl_nonneg : forall f k, (forall c, 1 <= c <= Z.of_nat k -> 0 <= f c) -> 0 <= sum_cls f k.
Proof.
  intros f k. induction k as [|k IH]; intros H.
  - simpl. lia.
  - simpl sum_cls.
    pose proof (zl14_rtS k) as Hs. pose proof (Nat2Z.is_nonneg k) as Hk.
    assert (IH' : forall c, 1 <= c <= Z.of_nat k -> 0 <= f c) by (intros c Hc; apply H; lia).
    pose proof (IH IH') as IHs.
    pose proof (H (Z.of_nat (S k)) ltac:(lia)) as Hx.
    lia.
Qed.

Lemma scl_upd : forall f g k c, 1 <= c <= Z.of_nat k -> (forall c', 1 <= c' <= Z.of_nat k -> c' <> c -> g c' = f c') ->
  sum_cls g k = sum_cls f k + g c - f c.
Proof.
  intros f g k c Hc0 Hg0. revert Hc0 Hg0. induction k as [|k IH]; intros Hc Hg.
  - simpl in Hc. lia.
  - pose proof (zl14_rtS k) as Hs. pose proof (Nat2Z.is_nonneg k) as Hk.
    simpl sum_cls.
    destruct (Z.eq_dec c (Z.of_nat (S k))) as [Ec | Ene].
    + assert (E : sum_cls g k = sum_cls f k).
      { apply scl_ext. intros c' Hc'. apply Hg; lia. }
      rewrite E. rewrite Ec. lia.
    + assert (Hc2 : 1 <= c <= Z.of_nat k) by lia.
      assert (IH' : forall c', 1 <= c' <= Z.of_nat k -> c' <> c -> g c' = f c') by (intros c' H1 H2; apply Hg; lia).
      pose proof (IH Hc2 IH') as IHs.
      rewrite (Hg (Z.of_nat (S k)) ltac:(lia) ltac:(lia)).
      lia.
Qed.

Lemma round_fa_mono : forall x y, x <= y -> round_fa x <= round_fa y.
Proof.
  intros x y H. unfold round_fa.
  apply Z.mul_le_mono_nonneg_r; [lia | apply Z.div_le_mono; lia].
Qed.

Lemma famax_nonneg : forall r, 0 <= famax r.
Proof.
  intros r. unfold famax, round_fa. pose proof (Nat2Z.is_nonneg (length (r_st r))). lia.
Qed.

Lemma smsz_pos : forall n, 1 <= n -> 0 < smsz n.
Proof.
  intros n Hn. unfold smsz, pg_up.
  pose proof (rounded_ge n Hn) as Hr. pose proof (zl14_rz_nonneg n) as Hz.
  unfold needed. lia.
Qed.

Lemma zl14_fold_nonneg : forall l : list secst, Forall (fun s => 1 <= s_n s) l ->
  0 <= fold_right (fun s acc => smsz (s_n s) + acc) 0 l.
Proof.
  induction l as [|s l IH]; intros H; simpl.
  - lia.
  - inversion H as [|? ? Hs Hl]; subst. pose proof (smsz_pos (s_n s) Hs). pose proof (IH Hl). lia.
Qed.

Lemma zl14_fa_map : forall (P Q : secst -> Prop) (l : list secst), (forall s, P s -> Q s) -> Forall P l -> Forall Q l.
Proof.
  intros P Q l H Hl. induction Hl as [|x l Hx Hl' IH].
  - constructor.
  - constructor.
    + apply H. exact Hx.
    + exact IH.
Qed.

Lemma secsum_nonneg : forall Σ, sec_wf Σ -> 0 <= secsum Σ.
Proof.
  intros Σ Hw. unfold secsum. apply zl14_fold_nonneg.
  destruct Hw as [_ [_ [_ [HF _]]]].
  refine (zl14_fa_map _ _ _ _ HF).
  intros s Hs. destruct Hs as [Hs _]. change (1 <= s_n s). lia.
Qed.

Lemma reg_wf_muser : forall c r, 1 <= c <= 31 -> reg_wf c r -> 0 <= r_muser r /\ r_muser r + 2 ^ 16 <= USERWIN.
Proof.
  intros c r Hc Hr. unfold reg_wf in Hr.
  destruct Hr as [Hm [_ [_ [Hlt [_ [_ [_ [_ [_ [_ Hcap]]]]]]]]]].
  destruct (ClassSize_range c Hc) as [[HS1 HS2] _].
  unfold USERWIN. split; lia.
Qed.

Lemma rt_pot_ext : forall Σ Σ', (forall c, 1 <= c <= 31 -> r_muser (pr Σ' c) = r_muser (pr Σ c) /\ length (r_st (pr Σ' c)) = length (r_st (pr Σ c))) ->
  sec Σ' = sec Σ -> sec_nres Σ' = sec_nres Σ -> length (live Σ') = length (live Σ) -> rt_pot Σ' = rt_pot Σ.
Proof.
  intros Σ Σ' Hp Hs Hn Hl.
  unfold rt_pot, secsum. rewrite Hs, Hn, Hl.
  assert (E : sum_cls (fun c => r_muser (pr Σ' c) + famax (pr Σ' c)) 31 = sum_cls (fun c => r_muser (pr Σ c) + famax (pr Σ c)) 31).
  { apply scl_ext. intros c Hc. rewrite zl14_z31 in Hc.
    destruct (Hp c Hc) as [Hm Hlen]. cbv beta. unfold famax. rewrite Hm, Hlen. reflexivity. }
  lia.
Qed.

Lemma fa_ok_ext : forall Σ Σ', (forall c, 1 <= c <= 31 -> r_mfa (pr Σ' c) <= r_mfa (pr Σ c) /\ length (r_st (pr Σ' c)) = length (r_st (pr Σ c))) ->
  fa_ok Σ -> fa_ok Σ'.
Proof.
  intros Σ Σ' Hp Hf. unfold fa_ok in *. intros c Hc.
  destruct (Hp c Hc) as [Hm Hl]. specialize (Hf c Hc). unfold famax in *. rewrite Hl. lia.
Qed.

Lemma rt_pot_one : forall Σ Σ' c, 1 <= c <= 31 -> sec Σ' = sec Σ -> sec_nres Σ' = sec_nres Σ -> length (live Σ') = length (live Σ) ->
  (forall c', 1 <= c' <= 31 -> c' <> c -> pr Σ' c' = pr Σ c') ->
  rt_pot Σ' = rt_pot Σ + (r_muser (pr Σ' c) + famax (pr Σ' c)) - (r_muser (pr Σ c) + famax (pr Σ c)).
Proof.
  intros Σ Σ' c Hc Hs Hn Hl Hp.
  assert (E : sum_cls (fun c0 => r_muser (pr Σ' c0) + famax (pr Σ' c0)) 31 = sum_cls (fun c0 => r_muser (pr Σ c0) + famax (pr Σ c0)) 31 + (r_muser (pr Σ' c) + famax (pr Σ' c)) - (r_muser (pr Σ c) + famax (pr Σ c))).
  { apply (scl_upd (fun c0 => r_muser (pr Σ c0) + famax (pr Σ c0)) (fun c0 => r_muser (pr Σ' c0) + famax (pr Σ' c0)) 31 c).
    - rewrite zl14_z31. lia.
    - intros c' Hc' Hne. rewrite zl14_z31 in Hc'. cbv beta. rewrite (Hp c' Hc' Hne).
      all: try reflexivity.
  }
  unfold rt_pot, secsum. rewrite Hs, Hn, Hl. lia.
Qed.

Lemma rt_eager_le_pot : forall Σ, fa_ok Σ -> rt_eager Σ + MCOST_PRIM * Z.of_nat (length (live Σ)) <= rt_pot Σ.
Proof.
  intros Σ Hf. unfold fa_ok in Hf. unfold rt_eager, rt_pot, secsum.
  assert (M : sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31 <= sum_cls (fun c => r_muser (pr Σ c) + famax (pr Σ c)) 31).
  { apply scl_mono. intros c Hc. rewrite zl14_z31 in Hc. specialize (Hf c Hc). cbv beta. lia. }
  lia.
Qed.

Lemma rt_eager_nonneg : forall Σ, regs_wf Σ -> sec_wf Σ -> 0 <= rt_eager Σ.
Proof.
  intros Σ Hr Hw. unfold regs_wf in Hr. destruct Hr as [Hr _].
  pose proof (secsum_nonneg Σ Hw) as Hsn. unfold secsum in Hsn.
  destruct Hw as [_ [Hn _]].
  assert (N : 0 <= sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31).
  { apply scl_nonneg. intros c Hc. rewrite zl14_z31 in Hc.
    pose proof (Hr c Hc) as Hrc. unfold reg_wf in Hrc.
    destruct Hrc as [Hm [_ [_ [_ [Hf [_ [_ [_ [_ [_ _]]]]]]]]]]. cbv beta. lia. }
  unfold rt_eager. lia.
Qed.

Lemma A_bytes_wf_nonneg : forall A, A_wf A -> 0 <= A_bytes A.
Proof.
  intros A. unfold A_wf. induction A as [|iv A IH]; intros H; simpl.
  - lia.
  - inversion H as [|? ? Hiv Hl]; subst. destruct Hiv as [Hle _].
    pose proof (IH Hl). lia.
Qed.

Lemma zl14_sc_nonneg : forall Σ, regs_wf Σ -> 0 <= sum_cls (fun c => r_muser (pr Σ c) + famax (pr Σ c)) 31.
Proof.
  intros Σ Hr. unfold regs_wf in Hr. destruct Hr as [Hr _].
  apply scl_nonneg. intros c Hc. rewrite zl14_z31 in Hc.
  pose proof (Hr c Hc) as Hrc. unfold reg_wf in Hrc.
  destruct Hrc as [Hm [_ [_ [_ [_ [_ [_ [_ [_ [_ _]]]]]]]]]].
  pose proof (famax_nonneg (pr Σ c)). cbv beta. lia.
Qed.

Lemma zl14_nres : forall Σ, sec_wf Σ -> 0 <= sec_nres Σ.
Proof.
  intros Σ Hw. unfold sec_wf in Hw. destruct Hw as [_ [Hn _]]. lia.
Qed.

Lemma zl14_pot_nonneg : forall Σ, regs_wf Σ -> sec_wf Σ -> 0 <= rt_pot Σ.
Proof.
  intros Σ Hr Hw. unfold rt_pot.
  pose proof (zl14_sc_nonneg Σ Hr) as S1.
  pose proof (secsum_nonneg Σ Hw) as S2.
  pose proof (zl14_nres Σ Hw) as S3.
  pose proof (zl14_mcost_nonneg (length (live Σ))) as S4.
  lia.
Qed.

Lemma rt_eager_budget0 : forall Σ, regs_wf Σ -> sec_wf Σ -> budget_wf Σ ->
  MEMK * (A_bytes (aw Σ) + rt_eager Σ + MCOST_PRIM * Z.of_nat (length (live Σ))) + credit Σ <= CREDIT0.
Proof.
  intros Σ Hr Hs Hb. unfold budget_wf in Hb. destruct Hb as [_ [_ [Hp Hfa]]].
  pose proof (rt_eager_le_pot Σ Hfa) as Hle.
  unfold pot_ok in Hp. unfold MEMK in *. lia.
Qed.

Lemma eager_max0 : forall Σ, regs_wf Σ -> sec_wf Σ -> budget_wf Σ ->
  A_bytes (aw Σ) + rt_eager Σ + MCOST_PRIM * Z.of_nat (length (live Σ)) <= EAGER_MAX /\ secsum Σ <= EAGER_MAX /\ 0 <= rt_eager Σ.
Proof.
  intros Σ Hr Hw Hb. unfold budget_wf in Hb. destruct Hb as [Hc [Haw [Hp Hfa]]].
  pose proof (rt_eager_le_pot Σ Hfa) as Hle.
  pose proof (rt_eager_nonneg Σ Hr Hw) as Hen.
  pose proof (secsum_nonneg Σ Hw) as Hsn.
  pose proof (A_bytes_wf_nonneg (aw Σ) Haw) as Hab.
  assert (Hsp : secsum Σ <= rt_pot Σ).
  { unfold rt_pot. pose proof (zl14_sc_nonneg Σ Hr) as S1. pose proof (zl14_nres Σ Hw) as S3.
    pose proof (zl14_mcost_nonneg (length (live Σ))) as S4. lia. }
  unfold pot_ok in Hp.
  unfold EAGER_MAX, CREDIT0, MEMK in *. lia.
Qed.

Lemma aw_credit0 : forall Σ, regs_wf Σ -> sec_wf Σ -> budget_wf Σ -> A_bytes (aw Σ) + credit Σ <= CREDIT0 /\ A_bytes (aw Σ) <= CREDIT0.
Proof.
  intros Σ Hr Hw Hb. unfold budget_wf in Hb. destruct Hb as [Hc [Haw [Hp Hfa]]].
  unfold pot_ok in Hp.
  pose proof (zl14_pot_nonneg Σ Hr Hw) as Hpn.
  pose proof (A_bytes_wf_nonneg (aw Σ) Haw) as Hab.
  unfold MEMK, CREDIT0 in *. split; lia.
Qed.

Lemma rt_wf0_eager : forall Σ, rt_wf0 Σ -> A_bytes (aw Σ) + rt_eager Σ + MCOST_PRIM * Z.of_nat (length (live Σ)) <= EAGER_MAX.
Proof.
  intros Σ H. unfold rt_wf0 in H. destruct H as [_ [Hr [_ [Hs [_ [_ [Hb _]]]]]]].
  exact (proj1 (eager_max0 Σ Hr Hs Hb)).
Qed.

Lemma chargeΣ_facts : forall Σ k,
  lay (chargeΣ Σ k) = lay Σ /\ pr (chargeΣ Σ k) = pr Σ /\ ca (chargeΣ Σ k) = ca Σ /\ ca_init (chargeΣ Σ k) = ca_init Σ
  /\ sec (chargeΣ Σ k) = sec Σ /\ sec_nres (chargeΣ Σ k) = sec_nres Σ /\ aw (chargeΣ Σ k) = aw Σ /\ ql (chargeΣ Σ k) = ql Σ
  /\ qg (chargeΣ Σ k) = qg Σ /\ dep (chargeΣ Σ k) = dep Σ /\ fs0 (chargeΣ Σ k) = fs0 Σ /\ fs2 (chargeΣ Σ k) = fs2 Σ
  /\ fs4 (chargeΣ Σ k) = fs4 Σ /\ ia_init (chargeΣ Σ k) = ia_init Σ /\ credit (chargeΣ Σ k) = credit Σ - k
  /\ live (chargeΣ Σ k) = live Σ /\ frames (chargeΣ Σ k) = frames Σ
  /\ rt_eager (chargeΣ Σ k) = rt_eager Σ /\ rt_pot (chargeΣ Σ k) = rt_pot Σ /\ rtA_allow (chargeΣ Σ k) = rtA_allow Σ
  /\ rt_maps (chargeΣ Σ k) = rt_maps Σ /\ secsum (chargeΣ Σ k) = secsum Σ /\ qents (chargeΣ Σ k) = qents Σ.
Proof.
  ltac2:(KReplay.run1 (kr_c_RT_state ()) [] "p%1p%2p'2g0000g001HS10g003XS11g0043S12g004MS13g005hS14g007=Q14f1O1g008US15f1O1g009iS16f1O1g00;=S17f1O1g00<VS18f1O1g00=kS19f1O1g00?ES1:f1O1g00@YS1;f1O1g00AmS1<f1O1g00CAS1=f1O1g00DVS1>f1O1g00EkS1?f1O1g00G@S1@f1O1g00HUS1Af1O1g00Ing00JKS1Bf1O1f0O2S1Cg00KcS1Df1O1g00M9S1Ef1O1OAS1FO1Q14f1O1O3g00NQS1GQ12Q10g00NlS1HpB1000Q15Q1FO1Q15f1O1O3S1IQ1GQ12Q10g00PES1JQ10O1pB1000S1KQ16Q1FO1Q16f1O1O3S1LQ1GQ12g00PeS1MQ17Q1FO1Q17f1O1O3S1NQ1GQ12Q1Jg00QES1OO1Q18Q1FO1Q18f1O1O3S1PQ1GQ12Q10Q19Q1FO1Q19f1O1O3S1QQ1GQ12Q1Jg00R^S1RQ10Q10O2O1S1SQ1:Q1FO1Q1:f1O1O3S1TQ1GQ12Q1Jg00S>S1UO1Q1;Q1FO1Q1;f1O1O3S1VQ1GQ12Q1JQ1UO1Q1<Q1FO1Q1<f1O1O3S1WQ1GQ12g00TUS1XQ1=Q1FO1Q1=f1O1O3S1YQ1GQ12g00V2S1ZQ1>Q1FO1Q1>f1O1O3S1[Q1GQ12Q1ZQ1?Q1FO1Q1?f1O1O3S1\Q1GQ12Q1ZQ1@Q1FO1Q1@f1O1O3S1]Q1GQ12Q1MQ1AQ1FO1Q1Af1O1O3S1^Q1GQ12Q10Q1BQ1FO1Q1CO3S1_Q1GQ12Q1SQ1DQ1FO1Q1Df1O1O3S1`Q1GQ12Q1JQ1RQ10g00WJO2O1S1aQ1EQ1FO1Q1Ef1O1O3S1bQ1GQ12Q10g00WiS1cQ1FO1Q1cf1O1O3S1dQ1GQ12Q10g002@S1eQ1FO1Q1ef1O1O3S1fQ1GQ12Q1Sg00YCS1gQ1FO1Q1gf1O1O3S1hQ1GQ12Q1JQ1Rg00Z^g00[Ag00[_S1iQ1iQ1iQ1iQ1iQ1ig00\DO1O1O1O1O1O1O1O1S1jQ1jO2O1S1kg00\iS1lQ1FO1Q1lf1O1O3S1mQ1GQ12Q10g00^BS1nQ1FO1Q1nf1O1O3S1oQ12Q1Sg00_ZS1pQ1FO1Q1pf1O1O3S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23O2S24O2S25O2S26O2g001fS27Q13Q14f1O1O2Q11Q1IQ26Q27Q10Q1HpB1000Q15f1O1O2Q11Q1LQ25Q27Q1KQ16f1O1O2Q11Q1NQ24Q27Q1MQ17f1O1O2Q11Q1PQ23Q27Q1JQ1OO1Q18f1O1O2Q11Q1QQ22Q27Q10Q19f1O1O2Q11Q1TQ21Q27Q1SQ1:f1O1O2Q11Q1VQ20Q27Q1JQ1UO1Q1;f1O1O2Q11Q1WQ1~Q27Q1JQ1UO1Q1<f1O1O2Q11Q1YQ1}Q27Q1XQ1=f1O1O2Q11Q1[Q1|Q27Q1ZQ1>f1O1O2Q11Q1\Q1{Q27Q1ZQ1?f1O1O2Q11Q1]Q1zQ27Q1ZQ1@f1O1O2Q11Q1^Q1yQ27Q1MQ1Af1O1O2Q11Q1_Q1xQ27Q10Q1CO2Q11Q1`Q1wQ27Q1SQ1Df1O1O2Q11Q1bQ1vQ27Q1aQ1Ef1O1O2Q11Q1dQ1uQ27Q10Q1cf1O1O2Q11Q1fQ1tQ27Q10Q1ef1O1O2Q11Q1hQ1sQ27Q1SQ1gf1O1O2Q11Q1mQ1rQ27Q1kQ1lf1O1O2Q11Q1oQ1qQ27Q10Q1nf1O1O2Q27Q1SQ1pf1O1O2O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q1GQ12Q13Q14g00a1f1f0O2S28O1Q14f1O1O3Q1GQ12Q10Q1HpB1000Q15Q28O1Q15f1O1O3Q1GQ12Q1KQ16Q28O1Q16f1O1O3Q1GQ12Q1MQ17Q28O1Q17f1O1O3Q1GQ12Q1JQ1OO1Q18Q28O1Q18f1O1O3Q1GQ12Q10Q19Q28O1Q19f1O1O3Q1GQ12Q1SQ1:Q28O1Q1:f1O1O3Q1GQ12Q1JQ1UO1Q1;Q28O1Q1;f1O1O3Q1GQ12Q1JQ1UO1Q1<Q28O1Q1<f1O1O3Q1GQ12Q1XQ1=Q28O1Q1=f1O1O3Q1GQ12Q1ZQ1>Q28O1Q1>f1O1O3Q1GQ12Q1ZQ1?Q28O1Q1?f1O1O3Q1GQ12Q1ZQ1@Q28O1Q1@f1O1O3Q1GQ12Q1MQ1AQ28O1Q1Af1O1O3Q1GQ12Q10Q1BQ28O1Q1CO3Q1GQ12Q1SQ1DQ28O1Q1Df1O1O3Q1GQ12Q1aQ1EQ28O1Q1Ef1O1O3Q1GQ12Q10Q1cQ28O1Q1cf1O1O3Q1GQ12Q10Q1eQ28O1Q1ef1O1O3Q1GQ12Q1SQ1gQ28O1Q1gf1O1O3Q1GQ12Q1kQ1lQ28O1Q1lf1O1O3Q1GQ12Q10Q1nQ28O1Q1nf1O1O3Q12Q1SQ1pQ28O1Q1pf1O1O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2ei201kpB0120i212ΣpB0121o").
Qed.

Lemma pot_room_charge : forall Σ k, pot_ok Σ -> MEMK * MCOST_PRIM <= k -> pot_room (chargeΣ Σ k).
Proof.
  intros Σ k Hp Hk. unfold pot_ok in Hp. unfold pot_room.
  rewrite zl14_chg_aw, zl14_chg_pot, zl14_credit_charge.
  unfold MEMK, CREDIT0 in *. lia.
Qed.

Lemma zl14_fs_charge : forall Σ k, fs_wf Σ -> 0 <= k -> fs_wf (chargeΣ Σ k).
Proof.
  intros Σ k H Hk. unfold fs_wf in H.
  destruct H as [H0 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]].
  unfold fs_wf.
  refine (conj H0 (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj _ _))))))).
  - intros kk Hkk. rewrite zl14_fs_of_charge. exact (H6 kk Hkk).
  - intros kk Hkk. rewrite zl14_fs_of_charge, zl14_credit_charge.
    specialize (H7 kk Hkk). unfold CREDIT0 in *. lia.
Qed.

Lemma zl14_budget_charge : forall Σ k, budget_wf Σ -> 0 <= k <= credit Σ -> budget_wf (chargeΣ Σ k).
Proof.
  intros Σ k H Hk. unfold budget_wf in H. destruct H as [Hc [Haw [Hp Hfa]]].
  unfold budget_wf. rewrite zl14_credit_charge.
  refine (conj _ (conj _ (conj _ _))).
  - lia.
  - exact Haw.
  - unfold pot_ok in *. rewrite zl14_chg_aw, zl14_chg_pot, zl14_credit_charge.
    unfold MEMK, CREDIT0 in *. lia.
  - exact Hfa.
Qed.

Lemma rt_wf0_charge : forall Σ k, rt_wf0 Σ -> 0 <= k <= credit Σ -> rt_wf0 (chargeΣ Σ k).
Proof.
  intros Σ k H Hk. unfold rt_wf0 in H.
  destruct H as [L [R [LV [S [Q [F [B [D [Dn [Dt DI]]]]]]]]]].
  unfold rt_wf0.
  split; [exact L|].
  split; [exact R|].
  split; [exact LV|].
  split; [exact S|].
  split; [exact Q|].
  split; [exact (zl14_fs_charge Σ k F ltac:(lia))|].
  split; [exact (zl14_budget_charge Σ k B Hk)|].
  split; [exact D|].
  split; [exact Dn|].
  split; [exact Dt|].
  exact DI.
Qed.

Lemma rt_wf_charge : forall Σ k, rt_wf Σ -> 0 <= k <= credit Σ -> rt_wf (chargeΣ Σ k).
Proof.
  intros Σ k H Hk. rewrite rt_wf_split. rewrite rt_wf_split in H.
  destruct H as [H0 HC].
  split; [exact (rt_wf0_charge Σ k H0 Hk) | exact HC].
Qed.
