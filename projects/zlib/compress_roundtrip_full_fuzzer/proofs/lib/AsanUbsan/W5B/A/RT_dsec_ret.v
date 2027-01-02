(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (PURE): from                     md5           *)
(* w5b-carry (          ): A/RT_dsec_ret.v, from W5A md5                                  *)
(* kreplay_r: registers renamed (                ) *)
(* w5a-carry (            ): A/RT_dsec_ret.v, source md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrecycle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qdorec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qcbrec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_mmapordie.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_led.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_geo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_istmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_itemp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_nw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_art2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_drain_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_dsec_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_dsec_ret () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo06geo_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7live_wfI47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6s_quarI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6framesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7aclientC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_dsec_art26an_mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4s_mbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3s_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4smszC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBK47Corelib7Numbers7BinNums8positive02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9layout_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7regs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6sec_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5fs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3secC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8sec_nresI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic3notI47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5pg_dnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5pg_upI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_FSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state>startup_grantsI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List=Forall_forallC46Stdlib5Lists4List<nth_error_InC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5apartC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8grant_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=client_staticC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7in_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9in_fframeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface@in_fframe_shadowK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2or01K47Corelib4Init5Logic3and01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9in_rangesC46Stdlib5Lists4List2InK47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07C47Corelib5Lists7ListDef3mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6s_ubegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6p_ubegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_kit:dk_slot_inC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6p_abegC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass9ClassSizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2rbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6reg_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2caC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass8MaxCountC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_flC47Corelib4Init9Datatypes3appC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7ca_initC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7r_muserC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5r_mfaC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7ClassIDC56Stdlib6ZArith6BinInt1Z3mulK46Stdlib9micromega7EnvRing5PExpr01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_freelift;fl_rz_factsC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9LiaTuning9zify_doneC46Stdlib5Lists4List<In_nth_errorC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_kit6dk_mapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_led8smsz_bigC56Stdlib5Arith8PeanoNat3Nat6eq_decI47Corelib4Init6Specif7sumbool00C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic6eq_symC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7fs_sizeC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo07g_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PABC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DTVC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DNBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_SSBK47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo07g_grantK46Stdlib9micromega7EnvRing5PExpr04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_kit6dk_geoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_kit;dk_shad_rngC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2awK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init5Logic2ex00I35stdpp4base5NoDup00K46Stdlib9micromega5Tauto8GFormula06I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5secst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hiK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8kUserCapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6kFaCapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5kUMapI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4rtsA00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7SEC_MAXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface:USTACK_TOPK47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=CLIENT_STATICC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9RT_STATICC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8LIVE_MAXI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5regst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4reg0K:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst01K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_dsec_defs7svc_munI45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_uspC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_gpC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_s10C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_s11C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapordie8uod_regsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs4dl_FC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_fcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState5MSsvcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs4recsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_freestate4ARTcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapordie9uod_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_dsec_defs:ds_loopmemC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs4dl_NC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_istmt5dl_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_PMcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:mat_stableC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_Σ0K47Corelib7Numbers7BinNums1Z03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_sigC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6creditC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2qlC47Corelib5Lists7ListDef5skipnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop:geo_of_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop7dl_numsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs5SB_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs3r24C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs6rt_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs8quar_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9budget_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs8depot_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs3d_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs5d_totC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7dep_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs9rt_countPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop:hqb_of_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2qgC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState<unsigned_litC45stdpp9bitvector;definitions;bv_unsignedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:consts_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8prim_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9cache_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9chunk_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7sec_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8quar_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7dep_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6fs_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6ia_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:shadow_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9rtA_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7vis_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_geo9dg_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapordie:uod_B_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs4hideC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapordie:uod_B_specC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3mkRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState2MSC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs9wmono_butC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_m0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs9wmono_outC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs7dl_goneC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7rt_presC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r3C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r4C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r5C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r6C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r7C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r8C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r9C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec:drec_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs6qfirstC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs6qbatchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs:qcache_repc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_dsec_ret=ds_client_mapC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame7outsideC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame=disjoint_fromC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_memC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState;ret_pc_evenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_dsec_art29ds_art_nwC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewK47Corelib5Lists7ListDef6Forall02K47Corelib4Init5Logic2ex01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_itemp=rt_pres_transK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses;rew_iff_revC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_dsec_nw6rwc_nwK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs5qlastC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs6qbytesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs6qchainC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs>qcache_rep_iffC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_itemp>dl_batch_of_inC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_dsec_nw9qchain_nwC47Corelib4Init5Logic5proj2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs4bsumC47Corelib5Lists7ListDef6firstnI47Corelib4Init5Peano2le00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs:qbatch_iffC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_trans7dsj_subK46Stdlib9micromega7EnvRing5PExpr05C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:RT_dsec_nw6u64_nwC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec8evt_monoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS5nretAC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Arr6u64arrC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_dsec_ret7mun_effI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00C46Stdlib9micromega8ZifyInst7Inj_Z_ZC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapordie@sec_munmap_ecallC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7layoutA00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5batchK:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;img_hull_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;img_hull_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s>kHighShadowEndC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3ivlI46Stdlib5Lists4List6Exists00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma ds_client_map : forall Σ k s z a, geo_ok Σ -> live_wf Σ -> nth_error (sec Σ) k = Some s -> s_quar s = true ->
  l_ACEIL (lay Σ) <= z -> aclient (live Σ) (frames Σ) z a ->
  ~ (s_mb s <= a < s_mb s + smsz (s_n s)) /\ (z <= a \/ a < l_ACEIL (lay Σ)).
Proof.
  (*          re-derived by tactic from                                                            (statement EXACT); the stored proof no longer matched the relayed text. Statement unchanged. *)
  intros Σ k s z a HG Hlive Hk Hq Hz Ha.
  pose proof (an_map Σ k s HG Hk) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & G1 & G4 & G6 & G7 & G8).
  pose proof HG as (_ & _ & HSW & _). pose proof HSW as (_ & _ & _ & SW4 & SW5 & _).
  pose proof (proj1 (Forall_forall _ _) SW4 s (nth_error_In _ _ Hk)) as (_ & _ & _ & AF & _). unfold apart in AF.
  destruct Ha as [Hs|[Hcs|[Hl|[Hf|Hfs]]]].
  - split; [clear - Hs Hz M2; lia | left; lia].
  - destruct Hcs as ((lo0 & hi0 & Hin & Hx) & _). unfold CLIENT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; split; [clear - Hx M4; unfold SEGTOP_A in *; lia | right; clear - Hx G1; unfold SHB in *; lia]|]); destruct Hin.
  - destruct Hl as (p & n & Hin & Hx). destruct Hlive as (_ & _ & V3 & _). destruct (V3 p n Hin) as [(c' & i' & Hc' & Hn & Ep)|(t & Ht & Htq & Htn & Ep)].
    + pose proof (dk_slot_in Σ HG c' i' _ Hc' Hn) as (S1 & S2 & _).
      assert (Hfit : rz_size n + n <= ClassSize c' /\ 0 <= n).
      { pose proof HG as (_ & HR & _). destruct HR as (HR & _).
        pose proof (HR c' Hc') as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10 & _).
        pose proof (proj1 (Forall_forall _ _) W10 _ (nth_error_In _ _ Hn)) as X. cbv beta iota in X. lia. }
      pose proof (fl_rz_facts n) as (R1 & R2). subst p. unfold p_ubeg in Hx.
      split; [clear - Hx S1 S2 G7 M5 Hfit R1 R2; lia | right; clear - Hx S1 S2 G7 G4 Hfit R1 R2; lia].
    + subst p. unfold s_ubeg in Hx. rewrite <- Htn in Hx.
      destruct (In_nth_error _ _ Ht) as (jt & Hjt).
      pose proof (dk_map Σ HG _ t Hjt) as (T1 & T2 & _ & _ & _ & _ & _ & T8 & T9).
      pose proof (proj1 (Forall_forall _ _) SW4 t Ht) as ((Tn1 & _) & _). pose proof (smsz_big (s_n t) ltac:(lia)) as Tbig.
      destruct (Nat.eq_dec jt k) as [->|Hne].
      * rewrite Hk in Hjt. injection Hjt as <-. rewrite Hq in Htq. discriminate.
      * pose proof (T9 k s Hk (fun E => Hne (eq_sym E))) as A. unfold apart in A.
        split; [clear - Hx A Tbig Tn1; lia | right; clear - Hx T2 Tbig Tn1; lia].
  - destruct Hf as (f & k0 & Hin & Hx). destruct (g_frame Σ HG f k0 Hin) as (Y1 & Y2 & Y3).
    pose proof (g_grant Σ HG (l_FSB (lay Σ)) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (Q1 & _ & Q3 & _).
    split; [clear - Hx Y1 Y2 Y3 AF; lia | right; clear - Hx Y2 Y3 Q3; lia].
  - destruct Hfs as (f & k0 & Hin & Hx). destruct (g_frame Σ HG f k0 Hin) as (Y1 & Y2 & Y3).
    pose proof (g_grant Σ HG (l_FSB (lay Σ)) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (Q1 & _ & Q3 & _).
    pose proof (dk_geo Σ HG) as (Z1 & Z2 & _).
    pose proof (dk_shad_rng f ltac:(clear - Y1 Q1 Y2 Y3 Q3 Z2; lia)) as X1. pose proof (dk_shad_rng (f + fs_size k0) ltac:(clear - Y1 Q1 Y2 Y3 Q3 Z2; lia)) as X2.
    split; [clear - Hx X1 X2 M3; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia | right; clear - Hx X2 G1; lia].
Qed.

Section Ret.
Variables (p : dlp) (j : list byte) (b : Z) (ib : nat) (ents : list (Z * Z)) (i : nat) (rest : list batch) (Σk : rtsA) (k : nat)
  (s : secst).
Hypothesis HOK : dl_ok p.
Hypothesis HWP : rt_wfP Σk ((b, skipn i ents) :: rest).
Hypothesis HS : dl_sig p Σk.
Hypothesis Hk : nth_error (sec Σk) k = Some s.
Hypothesis Hq : s_quar s = true.
Hypothesis Hib : nth_error (r_st (pr Σk 24)) ib = Some CkBatch.
Hypothesis Eb : b = p_abeg (l_SB (lay Σk)) 24 ib.
#[local] Notation Σ0 := (dl_Σ0 p).
#[local] Notation usp := (dl_usp p).
#[local] Notation lo := (dl_lo p).
#[local] Notation C := (dl_usp p - 2288).
#[local] Notation L := (lay Σk).
#[local] Notation SB := (l_SB (lay Σk)).
#[local] Notation MB := (s_mb s).
#[local] Notation MSZ := (smsz (s_n s)).

Definition mun_eff : SyscallEffect := mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 (s_mb s), Z_to_bv 64 (smsz (s_n s)))] [] [].

Lemma ds_ret : forall ms0, svc_mun p j b ents i rest Σk k s ms0 -> evt asegs (dl_N p j b ents i rest (recs Σk k)) (nretA ms0 mun_eff).
Proof using HOK HWP HS Hk Hq Hib Eb.
  (*          re-derived by tactic from                                                            (statement EXACT); the stored proof no longer matched the relayed text. Statement unchanged. *)
  intros ms0 (t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & t3' & t4' & t5' & t6' & m' & -> & HA' & MI' & UF' & ST' & LM').
  pose proof HOK as (FDO & MST & HLO & HLO2 & HSP & HG0).
  pose proof HS as (El & Elv & Efr & Ecr & Eql & Einit).
  pose proof (geo_of_wfP _ _ HWP) as HG.
  pose proof (dl_nums p HLO HLO2 HSP HG0) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  assert (HLk : l_ACEIL L <= lo) by (rewrite El; exact N9).
  pose proof HWP as (_ & _ & Hlive & _ & _ & _ & _ & Hdep & _).
  pose proof (hqb_of_wfP _ _ HWP) as HQB.
  pose proof (an_map Σk k s HG Hk) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & G1 & G4 & G6 & G7 & G8).
  assert (RSP : bv_unsigned (Z_to_bv 64 (C - 112)) = C - 112) by (apply unsigned_lit; clear - N5 N6 N4; lia).
  pose proof (dg_consts L m' (proj1 HA')) as (_ & MMG' & _).
  eapply evt_mono.
  { unfold mun_eff.
    eapply (uod_B_spec (Z_to_bv 64 _) (Z_to_bv 64 (C - 112)) (dl_gp p) (Z_to_bv 64 tpA) t0' t1' t2' a2' a3' a4' a5' a6'
             (Z_to_bv 64 _) (Z_to_bv 64 b) (Z_to_bv 64 (2^37)) (Z_to_bv 64 (Z.of_nat (length ents)))
             (Z_to_bv 64 (b + 152 + 8 * Z.of_nat i)) (Z_to_bv 64 (Z.of_nat (length ents) + 16)) (Z_to_bv 64 (16 + Z.of_nat i))
             (dl_s10 p) (dl_s11 p) t3' t4' t5' t6' (dl_F p) (dl_fc p) m' (Z_to_bv 64 C) (Z_to_bv 64 INST) (Z_to_bv 64 _)
             MB MSZ lo); rewrite ?RSP.
    - exact M1. - exact M7. - clear - M2 HLk; lia.
    - unfold hide, img_hull_lo, img_hull_hi. clear - M4; unfold SEGTOP_A in *; lia.
    - exact UF'. - exact MMG'. - exact ST'.
    - clear - HLk G1 G8 G4. unfold kHighShadowEnd, K_HIGH_SHADOW_hi, SHB in *. lia.
    - clear - N5; lia. - clear - N6; lia. - exact MI'. }
  intros ms (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & m'' & -> & MU & WB & MI'' & ST'' & _).
  rewrite RSP in MU, ST''.
  pose proof LM' as ((G & WG & HGo) & RP & FR & QR & QB).

  assert (CLI : forall a, aclient (live Σ0) (frames Σ0) (C + 32) a -> outside [(MB, MB + MSZ); (C - 112 - 48, C - 112)] a).
  { intros a Ha. rewrite <- Elv, <- Efr in Ha.
    destruct (ds_client_map Σk k s (C + 32) a HG Hlive Hk Hq ltac:(clear - HLk N5; lia) Ha) as (X1 & X2).
    cbn [outside]. split; [exact X1|]. split; [|exact I]. clear - X2 HLk N5. lia. }
  assert (STA : forall a n0, C - 112 <= a -> 0 <= n0 -> disjoint_from [(MB, MB + MSZ); (C - 112 - 48, C - 112)] a n0).
  { intros a n0 H1 H2. cbn [disjoint_from]. clear - H1 H2 M2 HLk N5. split; [lia | split; [lia | exact I]]. }
  assert (SLA : forall j', nth_error (r_st (pr Σk 24)) j' = Some CkBatch -> disjoint_from [(MB, MB + MSZ); (C - 112 - 48, C - 112)] (p_abeg SB 24 j') 8192).
  { intros j' Hj'. pose proof (dk_slot_in Σk HG 24 j' _ ltac:(clear; lia) Hj') as (S1 & S2 & _). change (ClassSize 24) with 8192 in S1, S2.
    cbn [disjoint_from]. clear - S1 S2 M5 G7 G4 HLk N5. split; [lia | split; [lia | exact I]]. }
  eexists; exists y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, m''.
  split; [rewrite ret_pc_even; [reflexivity | clear; lia | reflexivity]|].
  split.
  -
    split; [exact (ds_art_nw Σk k s lo (C - 112) HG Hk HLk ltac:(clear - N5; lia) ltac:(clear - N6; lia) Hdep HQB m' m'' HA' MU)|].
    split; [exact MI''|]. split; [exact ST''|].
    split.
    { exists ((MB, MB + MSZ) :: G). split.
      - intros x Hx Ho. cbn [outside] in Ho. destruct Ho as (Ho1 & Ho2). apply (WB x); [clear - Ho1; lia | exact (WG x Hx Ho2)].
      - split; [|exact
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_dsec_fsb.dl_fsbk_cons_sec p Σk G
        m'' k s HS HG Hk
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_drain_fsb.dl_fsbk_lay p G m' m'' _
        (proj2 HGo) MU ltac:(rewrite <- El; apply
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_dsec_fsb.fsb_secmap Σk k s _ HG
        Hk); apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbgeo.fsb_stack (lay
        Σk) (proj1 HG)); [clear - HLk N5; lia | exact
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.fsb_miss_pair_nil _)])))].
        apply Forall_cons; [|exact (proj1 HGo)]. cbn [fst snd]. intros a Ha. split.
        + intros Hc. rewrite <- Elv, <- Efr in Hc.
          destruct (ds_client_map Σk k s (C + 32) a HG Hlive Hk Hq ltac:(clear - HLk N5; lia) Hc) as (X1 & _). exact (X1 Ha).
        + clear - Ha M2 HLk. lia. }
    split; [exact (rt_pres_trans _ _ _ _ m' m'' RP (fun a Ha => MU a (CLI _ Ha)))|].
    split.
    { pose proof FR as (FR1 & FR2 & FR3). split; [|split].
      - apply (rwc_nw _ m' m'' _ _ FR1 MU). apply STA; cbn [cells_size csize Nat.add Z.of_nat]; clear; lia.
      - apply (rwc_nw _ m' m'' _ _ FR2 MU). apply STA; cbn [cells_size csize Nat.add Z.of_nat]; clear; lia.
      - apply (rwc_nw _ m' m'' _ _ FR3 MU). apply STA; cbn [cells_size csize Nat.add Z.of_nat]; clear; lia. }
    apply (proj1 (qcache_rep_iff _ _ _)) in QR. destruct QR as (QH & QC).
    apply (proj2 (qcache_rep_iff _ _ _)). split.
    + apply (rwc_nw _ m' m'' _ _ QH MU). apply STA; cbn [cells_size csize Nat.add Z.of_nat]; clear; lia.
    + apply (qchain_nw _ m' m'' _ QC MU). apply Forall_forall. intros (b', ents') Hin.
      destruct (dl_batch_of_in Σk _ b' ents' HWP (or_intror Hin)) as (j' & Hj' & Eb'). cbn [fst]. rewrite Eb'. exact (SLA j' Hj').
  - apply (proj1 (qbatch_iff _ _ _ _)) in QB. destruct QB as (B1 & (ws & U & Hl & Hf) & Hn).
    apply (proj2 (qbatch_iff _ _ _ _)). split; [|split; [|exact Hn]].
    + apply (rwc_nw _ m' m'' _ _ B1 MU). cbn [cells_size csize Nat.add Z.of_nat]. rewrite Eb.
      apply (dsj_sub _ (p_abeg SB 24 ib) 8192); [exact (SLA ib Hib) | clear; lia | clear; lia].
    + exists ws. split; [|split; [exact Hl | exact Hf]]. apply (u64_nw _ m' m'' _ _ U MU). rewrite Hl. rewrite Eb.
      apply (dsj_sub _ (p_abeg SB 24 ib) 8192); [exact (SLA ib Hib) | clear; lia | clear; lia].
Qed.

End Ret.
