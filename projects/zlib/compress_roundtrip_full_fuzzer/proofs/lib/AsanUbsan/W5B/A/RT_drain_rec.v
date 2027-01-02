(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (PURE): from                      md5           *)
(* w5b-carry (          ): A/RT_drain_rec.v, from W5A md5                                  *)
(* kreplay_r: registers renamed (                ) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): A/RT_drain_rec.v, source md5                                 , mover md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* reloc-w5rta                                  *)
(* kreplay (earlier pass): replayed numerals moved to the unpatched link;              re-runs remap for builtin_tls *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qput.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrecycle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qdorec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qcbrec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cdealloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_led.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_start.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_geo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_istmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_art4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_itemp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_drain_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_drain_rec () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5batchC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_freestate4ARTcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_m0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs9wmono_outC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs7dl_goneI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_Σ0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6framesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_uspK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface7rt_presC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A7RT_geo06geo_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_sigC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layI47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6creditC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2qlK47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7ca_initC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7live_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3depC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_DNBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_SSBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7l_ACEILC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs8depot_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2prC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4r_stC46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6p_abegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2qgC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_loC56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5munchC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC45stdpp9bitvector;definitions7Z_to_bvC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r3C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r4C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r5C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r6C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r7C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r8C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_r9C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec8drec_memC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_memC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec:drec_frameK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01K47Corelib4Init9Datatypes4list02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs:qcache_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_istmt5dl_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_PMcC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:mat_stableK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop7dl_numsC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs5SB_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs3r24C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_art48artc_stkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs?wmono_out_wmonoK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_art4:client_stkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_itemp=rt_pres_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsK46Stdlib9micromega5Tauto8GFormula04I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs:i_spacebegK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4rtsA00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3ivlI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7layoutA00I47Corelib4Init9Datatypes3nat00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst00K:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4ckst04I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs6rt_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_finC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop:geo_of_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9layout_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7regs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6sec_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs8quar_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5fs_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9budget_wfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop:hqb_of_wfPc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_rec4dl_EC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs4dl_RC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_gpC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_s10C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs6dl_s11C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3mkRC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs4dl_FC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs5dl_fcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState2MSK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec=drec_ret_postC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec?drec_empty_specC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MState6ret_pcK47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec8evt_monoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop6dl_evtI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS7cps_seqC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop;dl_batch_ofC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop8dl_bslotC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs:qwf_of_wfPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs3qwfC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6qbytesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs5qallPC47Corelib4Init9Datatypes6lengthK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Peano2le00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7qent_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs6qentsPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs6qbytesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_start9qbytes_eqC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs4dl_DC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s9m2s_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_leaves;stack_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=client_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:icells_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:consts_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8prim_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9cache_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep9chunk_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7sec_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8quar_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7dep_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6fs_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep6ia_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:shadow_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9rtA_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7vis_repC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6RIS_ofK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell04C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_prim_kit7rwc_appC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec<drec_at_dealK46Stdlib9micromega7EnvRing5PExpr07C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorecDdrec_first_deal_specC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_quar_defs6qfirstC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs6qbatchc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_drain_rec<dl_mem_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8rt_allowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface4ARTMC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:AST_conseqC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS:cps_conseqC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop9dl_from_BC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop9dl_cps_exC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_itemp=cps_pointwiseC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec;drec_at_qcbC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorecCdrec_first_qcb_specC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs4dl_QC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_loop:dl_from_Q0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface4ASTAC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS3cpsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7dep_invC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A=RT_drain_defs9rt_countPC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs3d_nC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_depot_defs5d_totC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Exec3evtC47Corelib5Lists7ListDef3mapC46Stdlib5Lists4List2InI35stdpp4base5NoDup00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A>RT_drain_ldefs4dl_BC47Corelib5Lists7ListDef3nthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep3RTAI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread3tpAC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_qrecycle<qdorec_entryC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6QMAX_LC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6QMAX_GC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;i_premappedK46Stdlib9micromega=RingMicromega3Op205C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs4INSTC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec>cdealloc_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A:R_cdealloc>cdealloc_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface8SEGTOP_AI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_qdorec<qcbrec_entry".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section DRec.
Variable p : dlp.
Hypothesis HOK : dl_ok p.
Hypothesis ITEM : item_stmt p.
Hypothesis BATCH : batch_stmt p.
#[local] Notation Σ0 := (dl_Σ0 p).
#[local] Notation usp := (dl_usp p).
#[local] Notation lo := (dl_lo p).
#[local] Notation PMc := (dl_PMc p).
#[local] Notation C := (dl_usp p - 2288).
#[local] Notation T := (l_T (lay (dl_Σ0 p))).
#[local] Notation SB := (l_SB (lay (dl_Σ0 p))).

Definition dl_E (tmp : list batch) (Σk : rtsA) : machine_state -> Prop :=
  fun ms => exists (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
    ms = MS (mkR (Z_to_bv 64 0x37df0) (Z_to_bv 64 C) (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 (dl_r0 p) (dl_r1 p) (Z_to_bv 64 QUAR)
                 (Z_to_bv 64 C) (Z_to_bv 64 (T + 208)) (Z_to_bv 64 (usp - 2128)) a4 a5 a6 a7 (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p)
                 (dl_r6 p) (dl_r7 p) (dl_r8 p) (dl_r9 p) (dl_s10 p) (dl_s11 p) t3 t4 t5 t6)
            (dl_F p) (Z_to_bv 64 qdorec_entry) (dl_fc p) None m (seg_rom asegs)
    /\ ARTc Σk m /\ qcache_rep m C tmp /\ stk asegs m lo C /\ mem_inv asegs m
    /\ (exists G, wmono_out G (dl_m0 p) m /\ dl_gone p G /\ dl_fsbk p G m) /\ rt_pres (live Σ0) (frames Σ0) (C + 32) (dl_m0 p) m.

Lemma dl_mem_entry : forall j Σk rest (m m' : mem) (W : list ivl), ARTc Σk m -> (exists G, wmono_out G (dl_m0 p) m /\ dl_gone p G /\ dl_fsbk p G m) ->
  rt_pres (live Σ0) (frames Σ0) (C + 32) (dl_m0 p) m -> geo_ok Σk -> dl_sig p Σk ->
  live_wf Σk -> depot_ok (dep Σk) (l_DNB (lay Σk)) (l_SSB (lay Σk)) (l_ACEIL (lay Σk)) ->
  Forall (fun b => exists j, nth_error (r_st (pr Σk 24)) j = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σk)) 24 j) (ql Σk ++ qg Σk) ->
  Forall (fun iv => lo <= fst iv /\ snd iv <= C + 32) W -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  stk asegs m' lo (C - 112) ->
  drec_mem m' C SB j (T + 208) (usp - 2128) (Z_to_bv 64 0x37df0) (dl_r0 p) (dl_r1 p) (dl_r2 p) (dl_r3 p) (dl_r4 p)
    (dl_r5 p) (dl_r6 p) (dl_r7 p) (dl_r8 p) (dl_r9 p) rest ->
  dl_mem p j Σk rest m'.
Proof using HOK.
  (*            re-derived by tactic from                                                        dl_mem_entry l.97-109 (donor statement up to relay-moved numerals (0 body place(s) mapped to this statement)); the stored proof no longer matched the relayed text. Statement unchanged. *)
  (*              re-derived by tactic from                                                             dl_mem_entry l.49-59 (env94 statement differs beyond numerals (1 hunk(s)); 0 body numeral place(s) mapped to this statement); the stored proof no longer matched the relayed text. Statement unchanged. *)
  intros j Σk rest m m' W A WM0 RP HG (El & Elv & Efr & _) Hlive Hdep HQB HW MU WM MI' ST' (FR' & _ & QR').
  pose proof HOK as (_ & _ & HLO & HLO2 & HSP & HG0).
  pose proof (dl_nums p HLO HLO2 HSP HG0) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  assert (HL : l_ACEIL (lay Σk) <= lo) by (rewrite El; exact N9).
  split; [exact (artc_stk Σk m m' W lo (C + 32) HG HL HW A Hdep HQB MU WM)|].
  split; [exact MI'|]. split; [exact ST'|].
  (*              this tree's dl_mem also carries dl_fsbk (env94's did not): the same step as dl_mem_step's (RT_drain_loop l.132: RT_drain_fsb.dl_fsbk_lay + fsb_artc_stk over artc_stk's W / lo / C + 32). *)
  split; [destruct WM0 as (G & WG & HGg & HGf); exists G; split; [exact (wmono_out_wmono G _ m m' WG WM) | split; [exact HGg | exact (RT_drain_fsb.dl_fsbk_lay p G m m' W HGf MU ltac:(rewrite <- El; exact (RT_drain_fsb.fsb_artc_stk Σk m m' W lo (C + 32) HG HL HW A Hdep HQB MU WM)))]]|].
  split; [|split; [exact FR' | exact QR']].
  pose proof (client_stk Σk m m' W lo (C + 32) HG HL ltac:(lia) HW Hlive MU) as RP'. rewrite Elv, Efr in RP'.
  exact (rt_pres_trans _ _ _ _ m m' RP RP').
Qed.

Theorem dl_from_E : forall Σk tmp, rt_wfP Σk tmp -> dl_sig p Σk -> cps asegs (ASTA RTA Σk PMc (dl_E tmp Σk)) (dl_fin p).
Proof using HOK ITEM BATCH.
  (*            re-derived by tactic from                                                        dl_from_E l.113-188 (donor statement EXACT); the stored proof no longer matched the relayed text. Statement unchanged. *)
  (*              re-derived by tactic from                                                             dl_from_E l.63-137 (env94 statement EXACT); the stored proof no longer matched the relayed text. Statement unchanged. *)
  intros Σk tmp HWP HS.
  pose proof HOK as (FDO & MST & HLO & HLO2 & HSP & HG0).
  pose proof (dl_nums p HLO HLO2 HSP HG0) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  pose proof HS as (El & Elv & Efr & _).
  pose proof (geo_of_wfP _ _ HWP) as HG. pose proof HWP as (_ & _ & Hlive & _ & _ & _ & _ & Hdep & _).
  pose proof (hqb_of_wfP _ _ HWP) as HQB.
  assert (HL : l_ACEIL (lay Σk) <= lo) by (rewrite El; exact N9).
  destruct tmp as [|[b ents] rest].
  -
    eapply (cps_seq asegs).
    + apply (dl_evt Σk PMc _ (dl_R p Σk) MST).
      intros ms (t0 & t1 & t2 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & A & QR & ST & MI & WM0 & RP).
      eapply evt_mono; [apply (drec_empty_spec _ (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 (dl_r0 p) (dl_r1 p) a4 a5 a6 a7
                                 (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p) (dl_r6 p) (dl_r7 p) (dl_r8 p) (dl_r9 p) (dl_s10 p) (dl_s11 p)
                                 t3 t4 t5 t6 (dl_F p) (dl_fc p) m C lo (T + 208) (usp - 2128))|].
      1: exact QR. 1: exact ST. 1: lia. 1: exact N4. 1: exact N6. 1: exact N7. 1: exact N8. 1: exact MI.
      intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & QR' & ST').
      exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. split; [reflexivity|].
      assert (HW : Forall (fun iv => lo <= fst iv /\ snd iv <= C + 32) [(C - 112, C)]) by (repeat constructor; cbn [fst snd]; lia).
      split; [exact (artc_stk Σk m m' _ lo (C + 32) HG HL HW A Hdep HQB MU WM)|].
      split; [exact MI'|]. split; [exact ST'|].
      (*              + this tree's dl_fsbk conjunct, as dl_mem_step's (RT_drain_loop l.132). *) split; [destruct WM0 as (G & WG & HGg & HGf); exists G; split; [exact (wmono_out_wmono G _ m m' WG WM) | split; [exact HGg | exact (RT_drain_fsb.dl_fsbk_lay p G m m' _ HGf MU ltac:(rewrite <- El; exact (RT_drain_fsb.fsb_artc_stk Σk m m' _ lo (C + 32) HG HL HW A Hdep HQB MU WM)))]]|].
      split; [|exact QR'].
      pose proof (client_stk Σk m m' _ lo (C + 32) HG HL ltac:(lia) HW Hlive MU) as RP'. rewrite Elv, Efr in RP'.
      exact (rt_pres_trans _ _ _ _ m m' RP RP').
    + intros T0 cf Hcf Hk. apply Hk. exists Σk. split; [exact Hcf | split; [exact HWP | exact HS]].
  - destruct (dl_batch_of Σk b ents rest HWP) as (ib & Hib & Eb).
    pose proof (dl_bslot p HLO HLO2 HSP HG0 Σk ib HG El Hib) as (B1 & B2 & B3 & B4).
    assert (QW : qwf SB ((b, ents) :: rest)) by (pose proof (qwf_of_wfP _ _ HWP) as X; rewrite El in X; exact X).
    assert (QB : RT_state.qbytes ((b, ents) :: rest) <= 2 ^ 40) by (destruct HWP as (_ & _ & _ & _ & (_ & _ & X & _) & _); exact X).
    rewrite qbytes_eq in QB.
    assert (HW : Forall (fun iv => lo <= fst iv /\ snd iv <= C + 32) [(C - 112, C + 32)]) by (repeat constructor; cbn [fst snd]; lia).
    destruct ents as [|e es].
    +
      eapply (cps_seq asegs).
      * apply (dl_evt Σk PMc _ (fun ms => exists j, dl_D p j b [] rest Σk ms) MST).
        intros ms (t0 & t1 & t2 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & A & QR & ST & MI & WM0 & RP).
        pose proof (proj1 (proj1 A)) as (IC1 & _). rewrite El in IC1.
        apply (proj1 (rwc_app asegs m _ [C8 (Z_to_bv 64 SB)] [C8 (Z_to_bv 64 0xffffffff); C8 (Z_to_bv 64 (RIS_of SB))])) in IC1.
        destruct IC1 as (SBC & _).
        eapply evt_mono; [apply (drec_first_deal_spec _ (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 (dl_r0 p) (dl_r1 p) a4 a5 a6 a7
                                   (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p) (dl_r6 p) (dl_r7 p) (dl_r8 p) (dl_r9 p) (dl_s10 p) (dl_s11 p)
                                   t3 t4 t5 t6 (dl_F p) (dl_fc p) m (l_ACEIL (lay Σ0)) C SB lo (T + 208) (usp - 2128) b rest)|].
        1: exact QW. 1: lia. 1: exact N2. 1: exact QR. 1: exact SBC. 1: exact ST. 1: lia. 1: exact N3. 1: exact N4. 1: exact N6.
        1: exact N7. 1: exact N8. 1: exact MI.
        intros ms' (j & t0' & t1' & t2' & a4' & a5' & a6' & a7' & s6' & s7' & s8' & s9' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & DM' & QB' & ST').
        exists j, t0', t1', t2', a4', a5', a6', a7', s6', s7', s8', s9', t3', t4', t5', t6', m'. split; [reflexivity|]. split; [|exact QB'].
        exact (dl_mem_entry j Σk rest m m' _ A WM0 RP HG HS Hlive Hdep HQB HW MU WM MI' ST' DM').
      * apply cps_pointwise. intros ms (j & X).
        eapply (cps_seq asegs).
        -- eapply (cps_conseq asegs); [exact (BATCH j Σk b ib [] rest HWP HS Hib Eb) | | intros cf Hcf; exact Hcf].
           intros cf Hcf. unfold ASTA in *. eapply AST_conseq; [exact Hcf | intros ms' <-; exact X | intros mo Y; exact Y].
        -- apply dl_cps_ex. intros Σk' (HWP' & HS'). exact (dl_from_B p MST HLO HLO2 HSP HG0 ITEM BATCH j rest Σk' HWP' HS').
    +
      eapply (cps_seq asegs).
      * apply (dl_evt Σk PMc _ (fun ms => exists j, dl_Q p j b (e :: es) 0 rest Σk ms) MST).
        intros ms (t0 & t1 & t2 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & A & QR & ST & MI & WM0 & RP).
        pose proof (proj1 (proj1 A)) as (IC1 & _). rewrite El in IC1.
        apply (proj1 (rwc_app asegs m _ [C8 (Z_to_bv 64 SB)] [C8 (Z_to_bv 64 0xffffffff); C8 (Z_to_bv 64 (RIS_of SB))])) in IC1.
        destruct IC1 as (SBC & _).
        eapply evt_mono; [apply (drec_first_qcb_spec _ (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 (dl_r0 p) (dl_r1 p) a4 a5 a6 a7
                                   (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p) (dl_r6 p) (dl_r7 p) (dl_r8 p) (dl_r9 p) (dl_s10 p) (dl_s11 p)
                                   t3 t4 t5 t6 (dl_F p) (dl_fc p) m C SB lo (T + 208) (usp - 2128) b (e :: es) rest)|].
        1: discriminate. 1: exact QW. 1: lia. 1: exact N1. 1: exact QR. 1: exact SBC. 1: exact ST. 1: lia. 1: exact N3. 1: exact N4. 1: exact N6.
        1: exact N7. 1: exact N8. 1: exact MI.
        intros ms' (j & t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & DM' & QB' & ST').
        exists j, t0', t1', t2', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. split; [reflexivity|]. split; [|exact QB'].
        exact (dl_mem_entry j Σk rest m m' _ A WM0 RP HG HS Hlive Hdep HQB HW MU WM MI' ST' DM').
      * apply cps_pointwise. intros ms (j & X).
        eapply (cps_seq asegs).
        -- eapply (cps_conseq asegs); [exact (dl_from_Q0 p MST HLO HLO2 HSP HG0 ITEM BATCH j Σk b ib (e :: es) rest ltac:(discriminate) HWP HS Hib Eb)
                                      | | intros cf Hcf; exact Hcf].
           intros cf Hcf. unfold ASTA in *. eapply AST_conseq; [exact Hcf | intros ms' <-; exact X | intros mo Y; exact Y].
        -- apply dl_cps_ex. intros Σk' (HWP' & HS'). exact (dl_from_B p MST HLO HLO2 HSP HG0 ITEM BATCH j rest Σk' HWP' HS').
Qed.

End DRec.
