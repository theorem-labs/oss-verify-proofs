(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (PURE): from                          md5           *)
(* w5b-carry (          ): A/RT_malsec_front2.v, from W5A md5                                  *)
(* kreplay_r: registers renamed (                ) *)
(* w5a-carry (            ): A/RT_malsec_front2.v, source md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_mmapordie.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_secalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_comballoc2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_asan_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_allocate1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_maltail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malcore_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_placeP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vis.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malsec_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malsec_front.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_usage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_malsec_front2 () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_front9msec_sizeK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_asan_defs7needed2C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6moduloK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass<from_primaryI47Corelib4Init5Logic2eq00I47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4smszC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs6sa_mszC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs9roundup4kC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass6neededC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A;R_sizeclass7rz_sizeC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulK47Corelib4Init5Logic2eq01C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z6divideC56Stdlib6ZArith6BinInt1Z:mod_divideK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init5Logic2ex01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs<roundup4k_idK47Corelib4Init5Logic3and01K46Stdlib9micromega5Tauto8GFormula04I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malcore_stmt:core_entryK47Corelib7Numbers7BinNums1N02C45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3oppC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_front:front_postC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_front6fs_evtC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9rtA_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface4ARTMC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_freeliftBfl_ASTA_mat_stableC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS7ast_evtI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6D_defs8asegs_wxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6D_defs;asegs_belowI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3RTAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface4ASTAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;RT_sys_stmt9sgrant_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state4sgΣc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A@RT_malsec_front22fKI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS3cpsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6ART_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5rt_wfC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK47Corelib4Init9Datatypes6option02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state<sec_eager_sgC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2awC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct7A_bytesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_eagerC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9layout_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7regs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7live_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6sec_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7quar_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5fs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9budget_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DNBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_SSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs8depot_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs3d_nC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs5d_totC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7dep_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_countC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3secC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8sec_nresI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3s_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4s_mbC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8grant_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PRBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5apartC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_FSBI47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state>startup_grantsI47Corelib5Lists7ListDef6Forall00I47Corelib4Init9Datatypes6option00C46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5pg_dnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5pg_upC46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs?roundup4k_factsK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07I45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7rt_mapsK47Corelib4Init9Datatypes4prod01I46Stdlib7Sorting;Permutation;Permutation00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state7sec_newC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6secmapC46Stdlib7Sorting;Permutation@Permutation_reflC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state:rt_maps_sgC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state;rt_eager_sgK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z3b2zC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_secalloc@secalloc_A1_postK45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapordie8mod_regsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState5MSsvcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_secalloc8sa_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapordie9mod_frameC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs8sec_pageC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs:name_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Nodes4aregC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS5nretAC47Corelib4Init5Logic8eq_transK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega6VarMap1t03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingK46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A@RT_malsec_front27smsz_saI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9EAGER_MAXI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5secst00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7SEC_MAXI47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic4True00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7layoutA00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_comballoc2>comballoc_retSC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAK47Corelib4Init5Logic4True01I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_secalloc7sa_retAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs8sec_nameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_mmapordie>sec_mmap_ecallC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs5GSTATC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_sec_defs3SECC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state>sec_eager_roomC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface5mcostC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6creditC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct4A_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6pot_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5fa_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_sp0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_PABC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DTVC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_f0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_tidC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_al0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8maps0_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state>pairwise_apartC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state3shwC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof03C46Stdlib6ZArith4Zdiv:Z_mod_multK47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02K46Stdlib9micromega7EnvRing5PExpr04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6ARTM_Ac:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A@RT_malsec_front22fAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state4saΣC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS8revealedC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS3HIDC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct:eager_usedC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC46Stdlib5Lists4List6filterC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem3RunAsegments_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8artm_sysC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state9shw_bytesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_usage:usage_nodeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_vis;ast_allow_xC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS3ASTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:cps_conseqC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state<rtA_allow_sgC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A?RT_malsec_state<rtA_allow_saC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8rt_allowK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz05C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?K_LOW_SHADOW_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@K_HIGH_SHADOW_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7VMLIMITC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6E0_MAXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface:MCOST_PRIMC4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_loC4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_hiC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7AL0_MAXC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4vposI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8ShapeAlg8realizes00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A@RT_malsec_front28fc_allowC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS6cps_exC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS7cps_seqc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A@RT_malsec_front26fc_evtc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A@RT_malsec_front28fc_grantC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8ShapeAlg4TSet".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Section FrontCps.
Variables (Σ : rtsA) (PMc : Model -> Prop) (mX : mem) (B : Z) (gp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F : bvmap 5 word) (fc : bv 32) (n lo : Z).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis Hn : 64512 < n <= MALLOC_NMAX.
Hypothesis Hcr : mcost n <= credit Σ.
Hypothesis HA : ART_A Σ mX.
Hypothesis MI : mem_inv asegs mX.
Hypothesis ST : stk asegs mX lo (B + -144).
Hypothesis LOW : l_ACEIL (lay Σ) <= lo.
Hypothesis LOR : lo + 0x1000 <= B + -144.
Hypothesis SPT : B + 16 <= USTACK_TOP.
Hypothesis GN : grant_nodeV.

#[local] Notation fpost := (front_post B gp (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8)))
                             (Z_to_bv 64 7) (Z_to_bv 64 (l_T (lay Σ))) (Z_to_bv 64 1) F fc n lo mX).

Definition fK (P : Z) (ms' : machine_state) : Prop :=
  exists ms0, fpost ms0 /\ ms' = nretA ms0 (mkEffect (Z_to_bv 64 P) [] [(Z_to_bv 64 P, Z_to_bv 64 (smsz n))]).

Lemma smsz_sa : smsz n = sa_msz (needed2 n) /\ roundup4k (sa_msz (needed2 n)) = smsz n /\ smsz n mod 4096 = 0.
Proof using Hn.
ltac2:(KReplay.run1 (kr_t_RT_malsec_front2 ()) ["FrontCps"] "h01Hh11bh27__arithh34__ffh48__varmaph55__with64__x1h71ah81zh91Eh:2K1h;2K4h<1Mh=2_Hh>3_H0h?6__sat8p;2p;1p;3p;6p;4p;7p10000p4p7210R0g000\R1p4p710p8P0g0018R0p4p710p8g001Vj2bTg003Cj1;Tg003hj15Tg004Fj1aTg005mj2WTg006Ij26Tg006ij18Tg007Nj20Tg007kj2<Tg008Gj1GTg009oj3:Tg00:IR2j27Tg00:dj1XTg00<Ej1VTg00=jj1ATg00?Rj1UTg00A4j1TTg00BWj2@Tg00C4j29Tg00CQj2?TP0j6PTg00Ckj1OTg00DDj2>Tg00Ddj3NTg00EHj1MTg00Ehj1LTg00FHj1KTg00Ffj1JTg00GDj1ITg00Goj2=Tg00HRj4DTg00I=j6HTg00Iaj2QTg00JCj2RTg00Joj3STg00KNj4`Tg00L@j2_Tg00M1j2^Tg00MOj2YTg00N2j3CTg00NUj3ETg00O8j4ZTg00ORj2[TP1j6\Tg00Q=j4FTg00QXj7]Tf0R1#;#;p=1g00R<R0g00RZR37:1p=2%81#8p=3f1R4=:01p=4P4g00S8R5g00SWR6P6g00T7R7P1g00TWF]p=Bp,1nR8p,2Hn'bg00U7R9#;#1R:#1#1#1R;#;#1R<#1#1#5%a8R='WR>%5:,6=#2R:%8;#3#5,08,<=R;g00U\R?%G8R@g00V<RA3:RB'7RC'7RD'7P2P>PD%X8RE%V=R='4RF%A=/4ERG%5<R<,6E#2RH'7RI'7RJP1P2P:PCPJP1P2P;PBPJP1P?PA%U8RA%T8R8'0%89#3#3#3#3#3#5RJ'0RK/@<RL/9</0<RMP?P0P1P3P8n0100000020000,0A/0J/@</9</0<'4X1?1?0MP@P1EPPFePF%21#OR@P2f2R2/64#2f3RJ,>2RA[1>4216J2#2[R8f4/6J#2\AAN241P1n2001000000120000000UX10X70P8\@^10^70P1PMP<g00V\R@#MR8%L@R@%K0%J0RA%I0RJP5P6P6P7P01=0<R6g00WHR51=03CD,BJEH1QJ7R7P1P2g00WoRN,??1R12=:?NdAS034C`RNb3b4b5%2<g00XO[P1b2P0191<R?,4MX80%59RM,0L1_K<1<3K1<3<1<3L[[P8P@1^04PAP01Y09R9=C06=E06P51=0M9E09=C06CD,BJP7PNb3b4b5X6010?<101M/9<'4^60P1PLO1b2b?CZO4b0PHePHPFPIP4PGPHP0PE%A1/4EX801[E1P=P4E\P1CFCFb<b9X;BX>;P4P1O2n2001000000121000000X0CX=:P4P1O2n2001000000121000000X0DX:>P4P1O2n2001000000121000000b0o"). Qed.

Lemma fc_evt : cps asegs (ASTA RTA Σ PMc (eq (core_entry Σ B gp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n mX))) (ASTA RTA Σ PMc fpost).
Proof using MST Hn HA MI ST LOW LOR SPT.
ltac2:(KReplay.run1 (kr_t_RT_malsec_front2 ()) ["FrontCps"] "h02msh11Hh22W1h32mop;Bp;3p;1p;2p;>p;Jp;6p;:g00XllBDTg009oj3Cj2;Tg003Cj11Tg00ZZj15Tg00[8j20Tg003hj12Tg00[^j1:Tg007Nj26Tg006ij13Tg00\;j17Tg00][j18Tg00_;l>9Tg00`ij34Tg00bClJBTg000\j6ATg00cmj1<Tg00eSj3=Tg00:Ij2>Tg00g4j3?Tg00hfl:@Tg00jER0p,2ΣR1p,1BR2p,2gpR3p,2t0R4p,2t1R5p,2t2R6p,2a4R7p,2a5R8p,2a6R9p,2a7R:p,2t3R;p,2t4R<p,2t5R=p,2t6R>p,1FR?p,2fcR@p,1nRAp,2mXRBMBDRCf0RD5C0REP0PCg00kLRFP2P3g00U7RG#1#1#1RH#1#1#1#5RI/0Ag00m1,0I10I2g00RZ%2H#:'6,0I%3G#3#2,0I%71#8,0I%2G,0IP?P@PAp,2loRIPBM>9RG;4DX00P1PBP2P3P4P5P6P7P8P9P:P;P<P=P>P?P@PAPIp,2Hnp,2HAp,2MIp,2STp,3LOWp,3LORp,3SPTMJBf1RIPDEAW1W0A4FGI\E^00PFg00nVg010;g011^%<11;0Cg013Dg014:?=1Dp,3PMcRCPDO1'>W3PGp,3MST9?1CPDM:@b2o"). Qed.

Lemma fc_grant : cps asegs (ASTA RTA Σ PMc fpost)
                   (fun c => exists P, sgrant_ok Σ P (smsz n) /\ ASTA RTA (sgΣ Σ P n) PMc (fK P) c).
Proof using FDO MST Hn Hcr HA GN.
  (*              the stored proof is replaced by the A twin's written proof (same statement), with the NULL-hint split. *)
  (*              re-derived by tactic from                                                                 fc_grant l.56-75 (env94 statement EXACT); the stored proof no longer matched the relayed text. Statement unchanged. *)
  pose proof smsz_sa as (E1 & E2 & E3). pose proof (ART_wf Σ mX HA) as HW.
  pose proof (sec_eager_room Σ n HW ltac:(lia) Hcr) as (R1 & R2).
  pose proof (msec_size n Hn) as (K1 & K2 & K3 & K4).
  pose proof HW as (_ & _ & _ & (_ & HN & _) & _).
  assert (Hpos : 0 < smsz n) by (rewrite E1; unfold sa_msz; pose proof (roundup4k_facts (needed2 n) ltac:(lia)); lia).
  assert (Hle : smsz n <= 2 ^ 32) by (rewrite E1; unfold sa_msz; pose proof (roundup4k_facts (needed2 n) ltac:(lia)); unfold MALLOC_NMAX in Hn; lia).
  apply (GN Σ (fun P => sgΣ Σ P n) PMc fpost fK (smsz n) FDO MST HW Hpos E3 Hle).
    (*              this tree's sec_eager_room also counts the shadow window allowance A_bytes [shw P n] (>= 0 by
       shw_bytes), and the size bound needs MALLOC_NMAX unfolded; lia runs on the needed facts only. *)
  - specialize (R2 0). pose proof (shw_bytes 0 n ltac:(clear - Hn; unfold MALLOC_NMAX in Hn; lia)) as (SB0 & _). destruct HN as [X|X]; rewrite X in R2; clear - R2 SB0; unfold MCOST_PRIM in R2; lia.
  - intros P. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite rt_maps_sg; apply Permutation_refl|].
    rewrite rt_eager_sg. specialize (R2 P). pose proof (shw_bytes P n ltac:(clear - Hn; unfold MALLOC_NMAX in Hn; lia)) as (SB0 & _). destruct HN as [X|X]; rewrite X in R2; clear - R2 SB0; unfold MCOST_PRIM in R2; split; lia.
  - intros ms HP. pose proof HP as (m1 & _ & _ & _ & (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & m' & -> & _)).
    split; [reflexivity|]. split; [reflexivity|]. (*              the NULL hint, areg 10 *)
    split; [transitivity (Z_to_bv 64 (roundup4k (sa_msz (needed2 n)))); [reflexivity | rewrite E2; reflexivity]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros P _. exists (MSsvc (mod_regs (Z_to_bv 64 sa_retA) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (B + -192)) - 96)) gp (Z_to_bv 64 tpA)
                          t0' t1' t2' a6' (sa_msz (needed2 n)) (Z_to_bv 64 sec_name) (Z_to_bv 64 (needed2 n)) (Z_to_bv 64 (rz_size n))
                          (Z_to_bv 64 8) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 7) (Z_to_bv 64 7) (Z_to_bv 64 (l_T (lay Σ)))
                          (Z_to_bv 64 1) t3' t4' t5' t6') F (Z_to_bv 64 sec_mmap_ecall) (Z_to_bv 64 222) fc None m' (seg_rom asegs)).
    split; [exact HP | reflexivity].
Qed.

Definition fA (P : Z) (ms : machine_state) : Prop :=
  exists ms0 mo, (ARTM_A (sgΣ Σ P n) mo /\ PMc mo) /\ fK P ms0 /\ revealed (rtA_allow Σ) (shw P n :: rtA_allow Σ) mo ms0 ms
    /\ (forall a, HID (rtA_allow Σ) mo a = true -> ms_mem ms0 a = None /\ SEGTOP_A <= bv_unsigned a)
    /\ (forall a, HID (shw P n :: rtA_allow Σ) mo a = true -> ms_mem ms a = None).

Lemma fc_allow : forall P, sgrant_ok Σ P (smsz n) ->
  cps asegs (ASTA RTA (sgΣ Σ P n) PMc (fK P)) (ASTA RTA (saΣ Σ P n) PMc (fA P)).
Proof using Hn Hcr HA.
  (*          the stored proof is replaced by the A twin's written proof of fc_allow (same statement). *)
  (*              re-derived by tactic from                                                                 fc_allow l.96-123 (env94 statement EXACT); the stored proof no longer matched the relayed text. Statement unchanged. *)
  intros P (HG & _). pose proof smsz_sa as (E1 & E2 & E3). pose proof (ART_wf Σ mX HA) as HW.
  pose proof (msec_size n Hn) as (K1 & K2 & K3 & K4).
  pose proof (sec_eager_room Σ n HW ltac:(lia) Hcr) as (R1 & R2).
  pose proof HW as (HL & _ & _ & (_ & HN & _) & _ & _ & (B1 & _ & B3 & _) & _).
  pose proof (rtA_allow_bytes Σ HL) as HAB.
  unfold grant_ok in HG. destruct HG as (G1 & G2 & G3 & G4 & G5).
  unfold l_ACEIL, STACK_WIN in G3. pose proof HL as HL'. unfold layout_ok in HL'. destruct HL' as ((Hsp1 & Hsp2) & _).
  unfold sp_window_lo, sp_window_hi in *.
  assert (Hpos : 0 < smsz n) by (rewrite E1; unfold sa_msz; pose proof (roundup4k_facts (needed2 n) ltac:(lia)); lia).
  assert (Hle : smsz n <= 2 ^ 32) by (rewrite E1; unfold sa_msz; pose proof (roundup4k_facts (needed2 n) ltac:(lia)); unfold MALLOC_NMAX in Hn; lia).
  assert (HX : A_wf [shw P n] /\ A_bytes [shw P n] <= 2 ^ 30).
  { split.
    - unfold A_wf. apply Forall_cons; [|apply Forall_nil]. unfold shw, page_size. cbn [fst snd].
      split; [|split; [unfold pg_dn; apply Z_mod_mult | unfold pg_up; apply Z_mod_mult]].
      unfold pg_dn, pg_up, shad, SHB.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
    - unfold shw. cbn [A_bytes fst snd]. unfold pg_dn, pg_up, shad, SHB.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
  destruct HX as (HXw & HXb).
  unfold ASTA. cbn [rt_allow ARTM RTA]. rewrite rtA_allow_sa, rtA_allow_sg.
  eapply (cps_conseq asegs); [apply (ast_allow_x asegs SEGTOP_A (rtA_allow Σ) [shw P n]) | intros c Hc; exact Hc |].
  - exact HXw.
  (*              this tree's ARTM_A gives VMLIMIT <= vm_limit (env94's an equation) and its eager room counts the
     shadow window allowance: the bound goes through RT_state's usage_node at X := the eager use plus the allowance. *)
  - intros mo (HM & _). pose proof HM as (_ & _ & Elim & Heu & _). rewrite rt_eager_sg in Heu.
    specialize (R2 P).
    assert (UX : A_bytes (aw Σ) + (rt_eager Σ + smsz n + A_bytes [shw P n]) <= EAGER_MAX)
      by (destruct HN as [X|X]; rewrite X in R2; clear - R2; unfold MCOST_PRIM in R2; lia).
    pose proof (usage_node Σ _ HL UX) as UN. clear - Elim Heu UN. lia.
  - intros c Hc. exact Hc.
Qed.

Theorem fc_front : cps asegs (ASTA RTA Σ PMc (eq (core_entry Σ B gp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n mX)))
  (fun c => exists P, sgrant_ok Σ P (smsz n) /\ ASTA RTA (saΣ Σ P n) PMc (fA P) c).
Proof using FDO MST Hn Hcr HA MI ST LOW LOR SPT GN.
ltac2:(KReplay.run1 (kr_t_RT_malsec_front2 ()) ["FrontCps"] "h01Ph11ch22c'h31Hh42Hch53Hc'h62Hgh72Hkh81Th91xp;Bp;2p;4p;1p;>p;3p;6p;5g00XllBMTg009oj2LTg015Xj4<j5BTg003Cj12Tg00ZZj1KTg00[8j21Tg003hj17Tg00[^j1ETg007Nj2CTg006ij1>Tg00\;j1ATg00][j1@Tg00_;l>?Tg00:dj1JTg0179j33Tg03mVj3:Tg03koj19Tg00:IR0j24Tg01<1j2;Tg018bj36Tg01:Jj15Tg04YGj38Tg00Q=j4DTg00O8j4FTg04Zkj6GTg01<Kj3HTg04\Xj5ITg04^6j6=Tg014:R1f3R2f2R3f1R4f0R5DBp=0g00kLR6P1p,2ΣR7p,3PMcR8g00jEP7p,1BR9p,2gpR:p,2t0p,2t1p,2t2p,2a4p,2a5p,2a6p,2a7p,2t3p,2t4p,2t5p,2t6p,1FR;p,2fcR<p,1nR=p,2mXR>MBM'LC<P1P7P8P9P:g00U7R:#2#2#2R1#2#2#2#KR?/1=g00m1,1?11?9g00RZ%71#E'C,1?%>:#>#7,1?%A7#@,1?%7:,1?P;P<P=p,2loP>M>?C<R>g030QR<g00R<R;%J=R?9375R:A:75=R1P8%95R9P4C0'4X0;';R@W1RAg04_UP6P>A675=P8%55P4C0,4:X0;,;;X1<PAg04a@P6P;A374?A674=P8%54P5C0'4X1<R>X9;PAg04bmA373?A673=P8%53P5C0'4P0A372?A672=P8%52P4C0f5R09864\@^2<f4RB9862[P5A370?f6R0=67=P8%50PBC0f8R29864\@^2<P2P3f7P0P4f9R0=:7=P8%90P5C0P3P4P;P1P8P9P3C0,4:X0;f:R:A37:?A:7:=P8%9:P4C0PBP5CDCFO2W5X2<EGW7W4W6P4P5O2n2001000000120000000W3X1<W8AH6>AeX0;DIE=E=o"). Qed.
(* the same front over grant_nodeVP: the grant's post also carries place_at *)
Hypothesis GNP : grant_nodeVP.

Lemma fc_grantP : cps asegs (ASTA RTA Σ PMc fpost)
                   (fun c => exists P, sgrant_ok Σ P (smsz n) /\ place_at PMc Σ P (smsz n)
                                       /\ ASTA RTA (sgΣ Σ P n) PMc (fK P) c).
Proof using FDO MST Hn Hcr HA GNP.
  pose proof smsz_sa as (E1 & E2 & E3). pose proof (ART_wf Σ mX HA) as HW.
  pose proof (sec_eager_room Σ n HW ltac:(lia) Hcr) as (R1 & R2).
  pose proof (msec_size n Hn) as (K1 & K2 & K3 & K4).
  pose proof HW as (_ & _ & _ & (_ & HN & _) & _).
  assert (Hpos : 0 < smsz n) by (rewrite E1; unfold sa_msz; pose proof (roundup4k_facts (needed2 n) ltac:(lia)); lia).
  assert (Hle : smsz n <= 2 ^ 32) by (rewrite E1; unfold sa_msz; pose proof (roundup4k_facts (needed2 n) ltac:(lia)); unfold MALLOC_NMAX in Hn; lia).
  apply (GNP Σ (fun P => sgΣ Σ P n) PMc fpost fK (smsz n) FDO MST HW Hpos E3 Hle).
  - specialize (R2 0). pose proof (shw_bytes 0 n ltac:(clear - Hn; unfold MALLOC_NMAX in Hn; lia)) as (SB0 & _). destruct HN as [X|X]; rewrite X in R2; clear - R2 SB0; unfold MCOST_PRIM in R2; lia.
  - intros P. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite rt_maps_sg; apply Permutation_refl|].
    rewrite rt_eager_sg. specialize (R2 P). pose proof (shw_bytes P n ltac:(clear - Hn; unfold MALLOC_NMAX in Hn; lia)) as (SB0 & _). destruct HN as [X|X]; rewrite X in R2; clear - R2 SB0; unfold MCOST_PRIM in R2; split; lia.
  - intros ms HP. pose proof HP as (m1 & _ & _ & _ & (t0' & t1' & t2' & a6' & t3' & t4' & t5' & t6' & m' & -> & _)).
    split; [reflexivity|]. split; [reflexivity|].
    split; [transitivity (Z_to_bv 64 (roundup4k (sa_msz (needed2 n)))); [reflexivity | rewrite E2; reflexivity]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros P _. exists (MSsvc (mod_regs (Z_to_bv 64 sa_retA) (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (B + -192)) - 96)) gp (Z_to_bv 64 tpA)
                          t0' t1' t2' a6' (sa_msz (needed2 n)) (Z_to_bv 64 sec_name) (Z_to_bv 64 (needed2 n)) (Z_to_bv 64 (rz_size n))
                          (Z_to_bv 64 8) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 7) (Z_to_bv 64 7) (Z_to_bv 64 (l_T (lay Σ)))
                          (Z_to_bv 64 1) t3' t4' t5' t6') F (Z_to_bv 64 sec_mmap_ecall) (Z_to_bv 64 222) fc None m' (seg_rom asegs)).
    split; [exact HP | reflexivity].
Qed.

Theorem fc_frontP : cps asegs (ASTA RTA Σ PMc (eq (core_entry Σ B gp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n mX)))
  (fun c => exists P, sgrant_ok Σ P (smsz n) /\ place_at PMc Σ P (smsz n) /\ ASTA RTA (saΣ Σ P n) PMc (fA P) c).
Proof using FDO MST Hn Hcr HA MI ST LOW LOR SPT GNP.
  eapply (cps_seq asegs); [exact fc_evt|].
  eapply (cps_seq asegs); [exact fc_grantP|].
  apply (cps_ex asegs). intros P T c (HG & HPL & Hc) Hk.
  exact (fc_allow P HG T c Hc (fun c' Hc' => Hk c' (ex_intro _ P (conj HG (conj HPL Hc'))))).
Qed.

End FrontCps.
