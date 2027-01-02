(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (PURE): from                  md5           *)
(* w5b-carry (          ): A/RT_facts.v, from W5A md5                                  *)
(* kreplay_r: registers renamed (                ) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): A/RT_facts.v, source md5                                 , mover md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)
(* reloc-w5rta                                  *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_facts () := "C46Stdlib5Lists4List8map_consC47Corelib4Init5Logic6eq_indI35stdpp4base5NoDup00C35stdpp4base6ElemOfI35stdpp4base<list_elem_of00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem5wr_atC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem2waC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem3mrdK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00I47Corelib4Init5Logic2ex00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6I_lkit;wview_mrd_AK47Corelib4Init5Logic3and01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsI47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4liveC46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9ART_chunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9chunk_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6pchunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3secC46Stdlib5Lists4List9nth_errorC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6schunkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs3ru8C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep8geo_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6p_ubegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6p_abegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2rbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6s_quarC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3s_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6s_ubegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4s_mbI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow7ushadowC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass9ClassSizeK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs4ahdrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs6lch_ifC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs=pshadow_allocC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep<live_in_slotC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep9slot_roomC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep9abeg_mod8C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep8rz_factsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep8slot_geoC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z3mulK47Corelib4Init5Logic2ex01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep7mod8_ofC56Stdlib6ZArith6BinInt1Z6moduloK46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7add_modK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1Z3divC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts9wr_at_subC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem8bytes_atC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem<bytes_at_appC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5farunC56Stdlib6ZArith6BinInt1Z3maxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans9farun_lenC56Stdlib6ZArith6BinInt1Z5max_rC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow@shad_aligned_addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PABC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DTVC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_FSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DNBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_SSBK47Corelib4Init5Logic2or01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state>startup_grantsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep9geo_grantC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8grant_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep7geo_prbC46Stdlib5Lists4List<In_nth_errorC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4smszC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs4shdrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs3lchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5qhdr3C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep7map_geoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5apartC56Stdlib6ZArith6BinInt1Z6divideC56Stdlib6ZArith6BinInt1Z:mod_divideI46Stdlib;setoid_ring<Ring_polynom5PExpr00K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr03K46Stdlib;setoid_ring<Ring_polynom5PExpr05I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7r_muserK46Stdlib9micromega5Tauto8GFormula03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs5fdrunC46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC46Stdlib;setoid_ring<Ring_polynom:norm_substI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8kUserCapI47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremC46Stdlib;setoid_ring8Ring_tac@ring_subst_niterI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5secst00I47Corelib4Init5Logic5False00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00K47Corelib4Init5Logic4True01I46Stdlib;setoid_ring<Ring_polynom3Mon00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts>rta_live_blockC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts0>rta_live_rangeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7rtA_sp0C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow;acc_ushadowC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3accC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9STACK_WINc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts9wr_at_stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_splitC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame9stk_bytesC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib;setoid_ring<Ring_polynom5PExpr08K46Stdlib;setoid_ring<Ring_polynom5PExpr07C56Stdlib6ZArith6BinInt1Z7mod_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9LiaTuning9zify_doneK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing5PExpr06C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_sp0C56Stdlib6ZArith4Znat5Z2Nat2idC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK47Corelib4Init9Datatypes:comparison02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:ART_shadowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs4zrunC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5pg_dnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:static_accC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts07rta_sp0C46Stdlib6ZArith4Zdiv:Zminus_modC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow<acc_zero_runC56Stdlib6ZArith6BinInt1Z4to_NK46Stdlib;setoid_ring<Ring_polynom5PExpr09K46Stdlib;setoid_ring<Ring_polynom5PExpr06C56Stdlib6ZArith6BinInt1Z7div_mulC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow7acc_subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface:USTACK_TOPC4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_loC4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep6geo_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5rt_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9layout_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7regs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7live_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6sec_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7quar_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5fs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9budget_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs8depot_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs3d_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs5d_totC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7dep_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_countC47Corelib4Init9Datatypes3fstK47Corelib4Init5Logic2or02C46Stdlib5Lists4List9in_or_appC46Stdlib5Lists4List9in_app_orC46Stdlib5Lists4List7map_appI46Stdlib5Lists4List5NoDup00C35stdpp4base?NoDup_ListNoDupC46Stdlib5Lists4List>NoDup_remove_2C47Corelib5Lists7ListDef3mapC46Stdlib5Lists4List:in_map_iffC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C56Stdlib5Arith8PeanoNat3Nat6eq_decC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep:slot_apartC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8sec_nresC47Corelib4Init9Datatypes3sndI47Corelib5Lists7ListDef6Forall00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5pg_upC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2awC46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1C46Stdlib9micromega;ZifyClasses9not_morphK46Stdlib9micromega5Tauto8GFormula06C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8LIVE_MAXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7SEC_MAXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6framesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep9sep_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7fs_sizeC47Corelib4Init5Peano2ltC46Stdlib9micromega;ZifyClasses;rew_iff_revC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep9geo_apartC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3fs0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9fs_cls_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3fs2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3fs4C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5fs_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9fss_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_fs_defs5nbusyC56Stdlib5Arith8PeanoNat3Nat3eqbC46Stdlib5Lists4List6filterC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8fss_hintC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6creditC47Corelib5Lists7ListDef3nthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_fs_defs2NFC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_fs_defs:frame_addrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7CREDIT0c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts9busy_slotC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega8ZifyInst7Inj_Z_ZK47Corelib7Numbers7BinNums1N01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9R_fs_defs3fszC56Stdlib6ZArith4Znat5Nat2Z3injC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep;frame_apartC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep;fs_size_fszC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A9RT_facts0@rta_live_fshadowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_sep9sep_fshadC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:ART_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:consts_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s9m2s_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_leaves;stack_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=client_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:icells_repC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell04K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell02K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8ro_cellsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout9g_MFHooksC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs7i_q_maxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout<g_asan_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;TopA_iodefs5io_rwC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;TopA_iodefs5io_roC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:shadow_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6CS_ACCC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=client_staticC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9in_rangesC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9RT_STATICC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=CLIENT_STATICC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep5ART_Ac:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_facts<cs_acc_coverc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_factsArta_acc_static_csC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow5sh_okC56Stdlib6ZArith6BinInt1Z7add_0_rI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4rtsA00K47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8ACC_LITS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Facts.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).

Lemma wr_at_stk : forall a n, wr_at asegs m a n -> 0 <= n -> stk asegs m a (a + n).
Proof.
  intros a n (H0 & H1 & H) Hn. split; [exact H0|]. split; [lia|]. intros x Hx.
  pose proof (H (x - a) ltac:(lia)) as W. replace (a + (x - a)) with x in W by lia. split; [exact W| exact (wview_mrd_A m _ W)].
Qed.

Lemma wr_at_sub : forall a n a' n', wr_at asegs m a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> wr_at asegs m a' n'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_facts ()) ["Facts"] "h06__sat5h14__x1h24__x2h34__x3h41ih57__arithh64__ffh76__sat4h88__varmaph95__with:4__x4h;2H2h<2Hah=4__x5h>1Hh?2H0h@2H1hA2HihB2X1hC2X2hD2X3hE1ahF2a'hG1nhH2n'hI1zp;4p;2p;1p;3p;6p;7p;8g001nj4HTg003Ij20Tg003fj1:Tg004Kj1RTg004ij2fTg005Fj21Tg005bj24Tg006>R0j23Tg006Yj1KTg0077j1YTg007Zj1VTg00:9j19Tg008<j1PTg00=Lj36Tg00NAj1=Tg00>@j2_Tg00>hj3^Tg00?Lj2]Tg00?mj2LTg00Ynj1CTg00ZMj2?Tg00[6j3>Tg00[_j2GTg00@Gj1\Tg00\Kj3FTg00@gj1[Tg00AGj2BTg00Aej1ZTg00Baj1XTg00C?j1WTg00Cjj2@Tg00E0j2ITg00F6j2UTg00FXj2TTg00GDj3STg00Gcj4hTg00I2j1QTg00ESj3gTg00JBj3JTg00IWj4ATg00HUj2DTg000Mj6eTg00Lij4NTg00MDj3dTg00BCj4`Tg00NZj7MTg00O>j8aTg00DMj3bTg00Obj7cTg00PFR1f0R2'1p=2g00PdR3f1R4;d2p=;g00RIR5f2R6P4P2C`p=<P6g00SNR7g00SmR8P8g00TMR9P5P4g00RgP2CAg00TmR:FMp=5f3R;P7P8P8P9P6P4P2Gap=8Ab542p=7P4P7P8P8P9P2P:FMp=EP6P7P8P8P9P4P2Fcp=OP3p,1mR7P;P6CHP0f4R:#2R<10:;R=g00UMR>#:R?#RR@%:?RA#:RB#:#:#:RC#RRD'fRE'1%22RF142:'3%KB#YRB#VRGf6RH/04#9,;7%PBRB36#=[^45'3f5RI/1;10HI,1=P3P7PHPICH\<[[P2%2Hf7R</0H/1E142<,3Ff9R=/04#9,;7=6GB#=[^45'3P0f8R0/0<RJ/1E1420,3Ff:RK/04#9,;7=6GB#=[^4511=<10K=R<,1J%20P3P7PKP=CH[[[P211<Ef;R<,42,3Ff=R3/04#9,;7=6GB#=[^45f<RJ/1K10<K103JRK'1%2<%2311KERK1423,3FRFf?R3/04R<#9,;7=6GB#=[^45RL'31_@DRM141@RN%2D141E[RO[RP%2@RQg00V2RRA^@D4UW<RD%2E\R^<QRQP4g00VN1]1@'LPNeO1RNPOg00W4RRg00\kRS#CRT#CRU,?5RV1?5T1?5SRS5>5RT5>5g00]JRW'G%\RRX3FRY%[RRZ1B56R[%Z5R\7<4%X5R]%W5R^1@5?R_1@5>R`55^Ra%P8R8P^1I51Rb=5^_P8A5^b`C8C81U^9R9P2P6g00W`Rcg00X@Rd'L1T26=6cddAS514ChR1b6b8b9X15X251142%26RdPd[[^15^25P2fCRcfARePHPJO4b5b0b7b0PKPLPMPPPDPQPNPOPYPZ1B5:?<6\RY1B5;RL7<4P]P^17`_RK%Q>,@5R>1@5ARA'7RJ55^P8P^1I5@%KC5g5RC95^JP8A5^KCC8C8P9P1b6b8b9X15X25X35X:51024106;RC'110;:/1E11CE[[^15^25^35^:5P2fBRCPcf@REPePIP0O6b5b0b7b0PMPPPDPQPNPOPXPZA<[4LP]P5AJ5_`/7>,7`g00YG17_>CA,E^P9P1b6b8b9X15X25X351D42/06,021046565^15^25^35P2PIPcfERLO3b5b0b7b01D3e/04,0e=65<P51DEC/06R<,0C%92,;7=6GB#=XI5PHP<PMPPPDPQPNPO%CURU,?5A>5VS5>5/GW%CU,?5=>5T/GW=FRX5FRPZ1B5I?<;\9<Y4P]P^A5^b>P5P>g00X`R]%Q?,@5R?CA,E^5O^P8P^17`?17_A55^P8P^PaP8AJ5`_/7>R>95^bP5P>P]PACA,E^5O^C8C8C8P9P1b6b8b9X15X25X35X:5X=5146:,3d104I106:'111;61D;:/0IR:#214:H'3[[[^15^25^35^:5^=5P2PcPLPHfFfDPIP0P=O8b5b0b7b0O210E6P2Eeb;XAFX45CNCNWDWCWBW>W@P4P2O2n2001000000121000000W;W?P4P2O2n2001000000121000000W;XH5XF5XG5XE5o"). Qed.

Lemma rta_live_block : forall p n, In (p, n) (live Σ) ->
  p mod 8 = 0 /\ 0 <= n /\ wr_at asegs m p (ru8 n) /\ bytes_at asegs m (shad p) (ushadow n) /\ p + ru8 n <= l_ACEIL L.
Proof.
  intros p n Hin. pose proof (ART_chunk Σ m HA) as [HP HS].
  destruct (geo_live Σ m HA p n Hin) as [(c & i & Hc & Hn & -> & X1 & X2 & X3 & X4 & X5)|(s & Hs & Hq & Hn' & -> & X1 & X5)].
  - pose proof (HP c i _ Hc Hn) as (Wr & _ & _ & B1 & _). pose proof (live_in_slot Σ m HA c i n Hc Hn) as (Y1 & Y2 & Y3 & Y4).
    destruct (slot_room c n Hc Y4 Y3) as (R1 & R2). pose proof (abeg_mod8 Σ m HA c i Hc) as M1.
    pose proof (rz_facts n) as (R3 & R4). pose proof (slot_geo Σ m HA c i _ Hc Hn) as (S1 & S2 & S3 & _).
    assert (M2 : rz_size n mod 8 = 0) by (apply (mod8_of _ 16 ltac:(lia) R3); exists 2; reflexivity).
    assert (Mp : p_ubeg SB c i n mod 8 = 0) by (rewrite <- Y1, Z.add_mod, M1, M2 by lia; reflexivity).
    split; [exact Mp|]. split; [exact Y4|]. split; [apply (wr_at_sub _ _ _ _ Wr); [lia | lia | unfold ru8; pose proof (Z.div_pos (n + 7) 8 ltac:(lia) ltac:(lia)); lia]|].
    split.
    + unfold pshadow_alloc in B1. apply bytes_at_app in B1 as [_ B1]. rewrite farun_len, Z.max_r in B1 by (apply Z.div_pos; lia).
      rewrite <- Y1. rewrite (shad_aligned_add (p_abeg SB c i) (rz_size n) M1 ltac:(lia)). exact B1.
    + pose proof (geo_grant Σ m HA (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as (_ & _ & G3 & _).
      pose proof (geo_prb Σ m HA) as (P1 & P2 & _). unfold rb, kUserCap in *. assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - destruct (In_nth_error _ _ Hs) as (k & Hk). pose proof (HS k s Hk) as (_ & Wr & _ & _ & _ & _ & B2 & _). rewrite Hq in B2.
    destruct (map_geo Σ m HA k s Hk) as (Hn & (G1 & G2 & G3 & G4 & G5) & _ & _ & Hroom).
    assert (M1 : s_mb s mod 8 = 0) by (apply (mod8_of _ 4096 ltac:(lia) G2); exists 512; reflexivity).
    unfold s_ubeg. rewrite <- Hn'. split; [apply Z.mod_divide; [lia|]; apply Z.mod_divide in M1; [|lia]; destruct M1 as [q Hq8]; rewrite Hq8; exists (q + 768); lia|].
    split; [lia|].
    split; [apply (wr_at_sub _ _ _ _ Wr); [lia | lia | unfold ru8; pose proof (Z.div_pos (s_n s + 7) 8 ltac:(lia) ltac:(lia)); lia]|].
    split; [replace (s_mb s + 4096 + 2048) with (s_mb s + 4096 + 2048) by ring; exact B2|]. lia.
Qed.

Lemma rta_acc_live : forall p n, In (p, n) (live Σ) -> wr_at asegs m p n /\ acc asegs m p n.
Proof.
  intros p n Hin. destruct (rta_live_block p n Hin) as (M & Hn & Wr & B & _). split.
  - apply (wr_at_sub _ _ _ _ Wr); [lia | unfold ru8; pose proof (Z.div_mod (n + 7) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)); lia | exact Hn].
  - pose proof (rta_live_range Σ m p n HA Hin) as (P0 & _). apply (acc_ushadow asegs m p n M ltac:(lia) Hn B).
Qed.

Lemma rta_live_slack : forall p n, In (p, n) (live Σ) ->
  exists slack, bytes_at asegs m (p + n) slack /\ (- (p + n)) mod 8 <= Z.of_nat (length slack) /\ p + n + Z.of_nat (length slack) <= rtA_sp0 Σ - STACK_WIN.
Proof.
  intros p n Hin. destruct (rta_live_block p n Hin) as (M & Hn & Wr & _ & Hc).
  assert (Hr : n <= ru8 n < n + 8) by (unfold ru8; pose proof (Z.div_mod (n + 7) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)); lia).
  pose proof (wr_at_stk _ _ Wr ltac:(lia)) as S. destruct (stk_split asegs m p (p + n) (p + ru8 n) S ltac:(lia)) as [_ S2].
  destruct (stk_bytes asegs m _ _ S2 ltac:(lia)) as (bs & Hl & Hb). exists bs. split; [exact Hb|]. rewrite Hl, Z2Nat.id by lia.
  split; [|unfold l_ACEIL, rtA_sp0 in *; lia].
  apply Z.mod_divide in M; [|lia]. destruct M as [q Hq]. subst p.
  assert (E : (- (q * 8 + n)) mod 8 = (- n) mod 8) by (replace (- (q * 8 + n)) with (- n + (- q) * 8) by ring; apply Z.mod_add; lia).
  rewrite E. unfold ru8.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma rta_acc_stack : forall a n, l_ACEIL L <= a -> a + n <= l_ceil L -> acc asegs m a n.
Proof.
  intros a n H1 H2 i Hi.
  destruct (ART_wf Σ m HA) as ((SPW & SP16 & _) & _).
  destruct (ART_shadow Σ m HA) as ((BC & B) & _ & _ & _).
  apply (bytes_at_app asegs) in B. destruct B as (BZ & _).
  assert (HCE : l_ceil L mod 8 = 0) by (unfold l_ceil; change (2 ^ 47) with 140737488355328; Z.div_mod_to_equations; lia).
  assert (HAE : l_ACEIL L mod 8 = 0) by (unfold l_ACEIL, STACK_WIN; Z.div_mod_to_equations; lia).
  set (j := shad (a + i) - shad (l_ACEIL L)).
  assert (Hj : 0 <= j < (l_ceil L - l_ACEIL L) / 8) by (unfold j, shad; Z.div_mod_to_equations; lia).
  exists z8. split.
  - pose proof (bytes_at_nth1 asegs m (shad (l_ACEIL L)) (zrun ((l_ceil L - l_ACEIL L) / 8)) (Z.to_nat j) z8 BZ) as X.
    rewrite Z2Nat.id in X by lia. unfold j in X.
    replace (shad (l_ACEIL L) + (shad (a + i) - shad (l_ACEIL L))) with (shad (a + i)) in X by lia.
    apply X. unfold zrun. apply nth_error_repeat. lia.
  - left. reflexivity.
Qed.

Lemma rta_live_disj : forall p1 n1 p2 n2 l1 l2, live Σ = l1 ++ (p1, n1) :: l2 -> In (p2, n2) (l1 ++ l2) -> p1 + n1 <= p2 \/ p2 + n2 <= p1.
Proof.
  intros p1 n1 p2 n2 l1 l2 E Hin. pose proof (geo_wf Σ m HA) as (_ & _ & HV & HS & _). destruct HV as (_ & HND & _).
  assert (H1 : In (p1, n1) (live Σ)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (H2 : In (p2, n2) (live Σ)) by (rewrite E; apply in_or_app; apply in_app_or in Hin as [X|X]; [left; exact X | right; right; exact X]).
  assert (Hne : p1 <> p2).
  { intros <-. rewrite E, map_app in HND. cbn [map fst] in HND. apply NoDup_ListNoDup in HND. apply NoDup_remove_2 in HND. apply HND. rewrite <- map_app.
    apply in_map_iff. exists (p1, n2). split; [reflexivity | exact Hin]. }
  destruct (geo_live Σ m HA p1 n1 H1) as [(c & i & Hc & Hn & -> & X1 & X2 & X3 & X4 & X5)|(s & Hs & Hq & Hn' & -> & X1 & X5)];
  destruct (geo_live Σ m HA p2 n2 H2) as [(c' & i' & Hc' & Hn2 & -> & Y1 & Y2 & Y3 & Y4 & Y5)|(s' & Hs' & Hq' & Hn2' & -> & Y1 & Y5)].
  - destruct (Z.eq_dec c c') as [<-|Hcc]; [destruct (Nat.eq_dec i i') as [<-|Hii]|].
    + rewrite Hn in Hn2. injection Hn2 as <-. exfalso. exact (Hne eq_refl).
    + destruct (slot_apart Σ m HA c i c i' _ _ Hc Hc' Hn Hn2 (or_intror Hii)); lia.
    + destruct (slot_apart Σ m HA c i c' i' _ _ Hc Hc' Hn Hn2 (or_introl Hcc)); lia.
  - pose proof (geo_prb Σ m HA) as (P1 & P2 & _). destruct HS as (_ & _ & _ & HSF & _).
    pose proof (proj1 (Forall_forall _ _) HSF s' Hs') as (_ & _ & Ha & _). unfold apart, s_ubeg, rb, kUserCap in *. rewrite <- Hn2' in Y1.
    assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - pose proof (geo_prb Σ m HA) as (P1 & P2 & _). destruct HS as (_ & _ & _ & HSF & _).
    pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (_ & _ & Ha & _). unfold apart, s_ubeg, rb, kUserCap in *. rewrite <- Hn' in X1.
    assert (c' * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - destruct HS as (_ & _ & _ & _ & HSP & _). destruct (In_nth_error _ _ Hs) as (k & Hk). destruct (In_nth_error _ _ Hs') as (k' & Hk').
    destruct (Nat.eq_dec k k') as [<-|Hkk].
    + rewrite Hk in Hk'. injection Hk' as <-. exfalso. exact (Hne eq_refl).
    + pose proof (HSP k k' s s' Hk Hk' Hkk) as Ha. unfold apart, s_ubeg in *. rewrite <- Hn' in X1. rewrite <- Hn2' in Y1. lia.
Qed.

Lemma rta_frames_range : forall f k, In (f, k) (frames Σ) ->
  0 < f /\ f + fs_size k <= rtA_sp0 Σ - STACK_WIN /\ (f + fs_size k <= 0x10000 \/ SEGTOP_A <= f)
  /\ forall p n, In (p, n) (live Σ) -> f + fs_size k <= p \/ p + n <= f.
Proof.
  intros f k Hin. destruct (sep_frame Σ m HA f k Hin) as (X1 & X2 & X3).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  unfold l_ACEIL, rtA_sp0 in *. split; [lia|]. split; [lia|]. split; [unfold SEGTOP_A in *; lia|].
  intros p n Hp. destruct (geo_live Σ m HA p n Hp) as [(c & i & Hc & _ & -> & Y1 & Y2 & Y3 & Y4 & Y5)|(s & Hs & _ & Hn' & -> & Y1 & Y5)].
  - pose proof (geo_prb Σ m HA) as (P1 & P2 & _). pose proof (geo_apart Σ m HA 0 5 _ _ ltac:(lia) eq_refl eq_refl) as Ha.
    cbn [fst snd] in Ha. unfold apart, rb, kUserCap in *. assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
    pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (_ & _ & _ & Ha & _). unfold apart, s_ubeg in *. rewrite <- Hn' in Y1. lia.
Qed.

End Facts.

Section Facts2.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).

Lemma busy_slot : forall f k, In (f, k) (frames Σ) ->
  (k = 0 \/ k = 2 \/ k = 1)%nat /\ exists p, 0 <= p < NF (Z.of_nat k) /\ f = frame_addr (l_FSB L) (Z.of_nat k) p
    /\ nth (Z.to_nat p) (fss_flags (fs_of Σ k)) 0 = 1.
Proof.
  intros f k Hin. pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (_ & _ & _ & HFr & _).
  exact (proj1 (Forall_forall _ _) HFr (f, k) Hin).
Qed.

Lemma rta_frames_align : forall f k, In (f, k) (frames Σ) -> f mod 64 = 0 /\ SEGTOP_A <= f.
Proof.
  intros f k Hin. destruct (busy_slot f k Hin) as (Hk & p & Hp & -> & _).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  pose proof (sep_frame Σ m HA _ _ Hin) as (X & _). unfold SEGTOP_A in *. split; [|lia].
  unfold frame_addr, fsz. apply Z.mod_divide in G2; [|lia]. destruct G2 as [q Hq]. rewrite Hq. apply Z.mod_divide; [lia|].
  destruct Hk as [ -> | [ -> | -> ] ]; cbn; [exists (q * 64 + 576 + p) | exists (q * 64 + 576 + 2 * 2 ^ 14 + 4 * p) | exists (q * 64 + 576 + 1 * 2 ^ 14 + 2 * p)]; lia.
Qed.

Lemma rta_frames_disj : forall f1 k1 f2 k2 l1 l2, frames Σ = l1 ++ (f1, k1) :: l2 -> In (f2, k2) (l1 ++ l2) ->
  f1 + fs_size k1 <= f2 \/ f2 + fs_size k2 <= f1.
Proof.
  intros f1 k1 f2 k2 l1 l2 E Hin. pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (_ & _ & _ & _ & HND & _).
  assert (H1 : In (f1, k1) (frames Σ)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (H2 : In (f2, k2) (frames Σ)) by (rewrite E; apply in_or_app; apply in_app_or in Hin as [X|X]; [left; exact X | right; right; exact X]).
  assert (Hne : (f1, k1) <> (f2, k2)).
  { intros Eq. rewrite E in HND. apply NoDup_ListNoDup in HND. apply NoDup_remove_2 in HND. apply HND. rewrite Eq. exact Hin. }
  destruct (busy_slot f1 k1 H1) as (Hk1 & p1 & Hp1 & -> & _). destruct (busy_slot f2 k2 H2) as (Hk2 & p2 & Hp2 & -> & _).
  assert (Hc1 : Z.of_nat k1 = 0 \/ Z.of_nat k1 = 2 \/ Z.of_nat k1 = 1) by (destruct Hk1 as [ -> | [ -> | -> ] ]; cbn; lia).
  assert (Hc2 : Z.of_nat k2 = 0 \/ Z.of_nat k2 = 2 \/ Z.of_nat k2 = 1) by (destruct Hk2 as [ -> | [ -> | -> ] ]; cbn; lia).
  rewrite !fs_size_fsz. apply (frame_apart _ _ _ _ _ Hc1 Hc2 Hp1 Hp2).
  destruct (Z.eq_dec (Z.of_nat k1) (Z.of_nat k2)) as [Ek|Ek]; [right|left; exact Ek]. intros Ep. apply Hne.
  apply Nat2Z.inj in Ek. subst k2 p2. reflexivity.
Qed.

Lemma rta_fshadow_apart : forall f k, In (f, k) (frames Σ) ->
  (forall p n, In (p, n) (live Σ) -> p + n <= shad f \/ shad (f + fs_size k) <= p)
  /\ (forall f' k', In (f', k') (frames Σ) -> f' + fs_size k' <= shad f \/ shad (f + fs_size k) <= f').
Proof.
  intros f k Hin. split; [intros p n Hp; exact (rta_live_fshadow Σ m p n f k HA Hp Hin)|].
  intros f' k' Hin'. destruct (sep_fshad Σ m HA f k Hin) as (X1 & X2). destruct (sep_frame Σ m HA f' k' Hin') as (Y1 & Y2 & _).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (_ & _ & _ & G4 & _).
  unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *. lia.
Qed.

Lemma rta_got_lib : ro_cells asegs m 0xc1ea8 [C8 (Z_to_bv 64 0xc0f60)] /\ ro_cells asegs m 0xc1ec0 [C8 (Z_to_bv 64 0x5fd1d8)].
Proof.
  (*                   (B 1.4, the ASan a18 edition's cure carried): the 1.4 GOT row of        's RT_rep (one cell,
             = [       ]), by hand from RT_rep.ART_consts (icells_rep, its 10th and 11th cells), as               's
     ASan proof does, so the proof does not depend on the shape of ART_A *)
  destruct (ART_consts Σ m HA) as (_ & _ & _ & _ & _ & _ & _ & IC).
  destruct IC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & G1 & G2 & _).
  exact (conj G1 G2).
Qed.

Lemma rta_acc_static_cs : forall r a n, In r CS_ACC -> fst r <= a -> a + n <= snd r -> acc asegs m a n.
Proof.
  intros r a n Hr H1 H2.
  destruct (ART_shadow Σ m HA) as (_ & _ & _ & SA).
  unfold static_acc in SA. rewrite Forall_forall in SA. pose proof (SA r Hr) as X. cbv beta in X.
  intros i Hi. destruct (X (a - fst r + i) ltac:(lia)) as (b & Hb & Hok).
  exists b. replace (a + i) with (fst r + (a - fst r + i)) by lia. split; assumption.
Qed.

End Facts2.

Lemma cs_acc_cover : forall x, client_static x -> ~ (0xc5af0 <= x < 0xc6ab0) -> exists r, In r CS_ACC /\ fst r <= x < snd r.
Proof.
  intros x (Hin & Hn) Hg. destruct Hin as (lo & hi & Hin & Hx). unfold CLIENT_STATIC in Hin.
  Ltac pick_r lo hi := exists (lo, hi); split; [unfold CS_ACC; repeat (first [left; reflexivity | right]) | cbn; lia].
  Ltac rt_no lo hi Hn := exfalso; apply Hn; exists lo, hi; split; [unfold RT_STATIC; repeat (first [left; reflexivity | right]) | lia].
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-|]); [..|destruct Hin].
  - destruct (Z_lt_le_dec x 0xc0f40); [pick_r 0xc0ea0 0xc0f40|].
    destruct (Z_lt_le_dec x 0xc0f60); [rt_no 0xc0f40 0xc0f60 Hn|].
    destruct (Z_lt_le_dec x 0xc0fb0); [pick_r 0xc0f60 0xc0fb0|].
    destruct (Z_lt_le_dec x 0xc0fe0); [rt_no 0xc0fb0 0xc0fe0 Hn|].
    destruct (Z_lt_le_dec x 0xc1000); [pick_r 0xc0fe0 0xc1000|].
    destruct (Z_lt_le_dec x 0xc1020); [rt_no 0xc1000 0xc1020 Hn|].
    destruct (Z_lt_le_dec x 0xc1040); [pick_r 0xc1020 0xc1040|].
    destruct (Z_lt_le_dec x 0xc1060); [rt_no 0xc1040 0xc1060 Hn|].
    destruct (Z_lt_le_dec x 0xc1080); [pick_r 0xc1060 0xc1080|].
    rt_no 0xc1080 0xc10a0 Hn.
  - destruct (Z_lt_le_dec x 0xc5af0); [pick_r 0xc57b8 0xc5af0|].
    destruct (Z_lt_le_dec x 0xc6ab0); [exfalso; lia|].
    pick_r 0xc6ab0 0xc6b18.
  - pick_r 0x5ec7d0 0x5fc7d0.
  - destruct (Z_lt_le_dec x 0x5fc7f8); [pick_r 0x5fc7d0 0x5fc7f8|].
    destruct (Z_lt_le_dec x 0x5fc7f8); [rt_no 0x5fc7f8 0x5fc7f8 Hn|].
    destruct (Z_lt_le_dec x 0x5fc800); [pick_r 0x5fc7f8 0x5fc800|].
    destruct (Z_lt_le_dec x 0x5fc800); [rt_no 0x5fc800 0x5fc800 Hn|].
    destruct (Z_lt_le_dec x 0x5fd0f8); [pick_r 0x5fc800 0x5fd0f8|].
    destruct (Z_lt_le_dec x 0x5fd100); [rt_no 0x5fd0f8 0x5fd100 Hn|].
    destruct (Z_lt_le_dec x 0x5fd148); [pick_r 0x5fd100 0x5fd148|].
    destruct (Z_lt_le_dec x 0x5fd168); [rt_no 0x5fd148 0x5fd168 Hn|].
    destruct (Z_lt_le_dec x 0x5fd170); [pick_r 0x5fd168 0x5fd170|].
    destruct (Z_lt_le_dec x 0x5fd180); [rt_no 0x5fd170 0x5fd180 Hn|].
    destruct (Z_lt_le_dec x 0x5fd458); [pick_r 0x5fd180 0x5fd458|].
    destruct (Z_lt_le_dec x 0x5fd460); [rt_no 0x5fd458 0x5fd460 Hn|].
    destruct (Z_lt_le_dec x 0x5fe540); [pick_r 0x5fd460 0x5fe540|].
    destruct (Z_lt_le_dec x 0x5fe548); [rt_no 0x5fe540 0x5fe548 Hn|].
    pick_r 0x5fe548 0x5fea78.
Qed.

Lemma rta_acc_static : forall Σ m a n, ART_A Σ m -> 0 <= a ->
  (forall i, 0 <= i < n -> client_static (a + i) /\ ~ (0xc5af0 <= a + i < 0xc6ab0)) -> acc asegs m a n.
Proof.
  intros Σ m a n HA Ha H i Hi. destruct (H i Hi) as [H1 H2]. destruct (cs_acc_cover _ H1 H2) as (r & Hr & Hx).
  pose proof (rta_acc_static_cs Σ m HA r (a + i) 1 Hr ltac:(lia) ltac:(lia) 0 ltac:(lia)) as (b & Hb & Ho).
  rewrite Z.add_0_r in Hb, Ho. exists b. split; assumption.
Qed.

Lemma rta_acc_lits : forall Σ m, ART_A Σ m -> Forall (fun r => acc asegs m (fst r) (snd r)) ACC_LITS.
Proof.
  intros Σ m HA. unfold ACC_LITS.
  repeat (apply Forall_cons; [cbv beta; cbn [fst snd];
    match goal with |- acc _ _ ?a ?n => apply (rta_acc_static_cs Σ m HA (a, a + n)); [unfold CS_ACC; solve [repeat (first [left; reflexivity | right])] | cbn; lia | cbn; lia] end|]).
  apply Forall_nil.
Qed.

