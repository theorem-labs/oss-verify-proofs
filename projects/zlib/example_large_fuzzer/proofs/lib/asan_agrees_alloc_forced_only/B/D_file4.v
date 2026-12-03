(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA Image.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog ZApiL ZHarnessL ZInstL ProgDetTarget.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_loopdefs D_hdr D_trpro D_trwalk D_trdefs D_tr1 D_tr3 D_file3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_D_file4 () := "C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib5Lists7ListDef6repeatC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List3revC46Stdlib5Lists4List:length_mapC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC46Stdlib5Lists4List:firstn_mapK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon4mkCTC56Stdlib6ZArith6BinInt1Z3ltbC45stdpp9bitvector;definitions;bv_unsignedC47Corelib5Lists7ListDef3mapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon7cfg_lenC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon:payload_ofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9cfg_callsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon<harness_msgsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon;call_chunksK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon6ctrace01I47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic5proj2C56Stdlib6ZArith6BinInt1Z6leb_gtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon:file_traceK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon6ctrace00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon;msg_too_bigC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon=msg_short_hdrI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon?msg_cfg_overrunK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4bool02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file44cfgLK47Corelib4Init9Datatypes4list02I47Corelib4Init5Logic3and00K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z6ltb_geK46Stdlib9micromega5Tauto8GFormula03c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file4<cfg_len_consK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_trpro8tr_callsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec6Prelim4znthC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z6to_natC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z;land_nonnegC56Stdlib6ZArith6BinInt1Z4landI47Corelib4Init5Logic2or00C47Corelib4Init5Logic3iffK46Stdlib9micromega5Tauto8GFormula07K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula09K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon4evwsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon3evwC46Stdlib5Lists4List6concatC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9evws_consC47Corelib4Init9Datatypes7nat_indI4ELinuxProcessSemantics?LinuxProcessSem5State5event00C47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec=ProgDetTarget8ev_afterC47Corelib4Init3Nat3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9zeros_outC46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec9ZHarnessLBharness_msgsL_fromC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith6BinInt1Z8max_specK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec=ProgDetTargetBevws_call_chunks_SC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec6ZInstL9the_zapiLC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC47Corelib5Lists7ListDef5skipnC46Stdlib5Lists4List9skipn_mapC45stdpp9bitvector;definitions7Z_to_bvK4ELinuxProcessSemantics?LinuxProcessSem5State5event02C46Stdlib5Lists4List7map_appI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4fds0I47Corelib4Init5Peano2le00I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01C56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_loopdefs5RDONEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon7ct_codeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4EXITC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_loopdefs2FDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4PMfdC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_loopdefs4DCTXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_loopdefs5LOOPSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_loopdefs6cap_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7MAINCTXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs6path_bC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8argv_repC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs:main_frameC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface<af_sp0_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rt_liveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_cost9loop_costC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_creditC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_loopdefs<cap_ok_rangeC46Stdlib5Lists4List2InK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface=af_live_rangeC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry02K47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic9False_indC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_insertC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_rlkitEfd_lookup_insert_sameC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC47Corelib7Classes?RelationClasses;reflexivityC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_emitC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_removeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6ret_stC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface4ASTAc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file4<fd_remove_FDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_clx9CLX_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit>agree_of_munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_rlkit@main_frame_agreeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit>bytes_at_agreeK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file34FCTXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs:drv_constsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs<stderr_cellsK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file48ft_shortC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_hdr>hdr_short_walkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs8asta_evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3:s_short_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3>diag_tail_cpsEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS<cps_realizesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file46list3'C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file47ft_overC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_hdr=hdr_over_walkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file39s_over_atK47Corelib4Init5Logic2or02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file47ft_goodC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_tr1>tr_calls_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_hdr=hdr_good_walkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3sxbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8entry_stC47Corelib4Init5Logic8iff_reflC46Stdlib5Lists4List<length_skipnC47Corelib5Lists7ListDef6firstnC46Stdlib5Lists4List<firstn_skipnC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem<bytes_at_appC47Corelib4Init3Nat3minC46Stdlib5Lists4List=length_firstnC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith6BinInt1Z3minC46Stdlib9micromega;ZifyClasses3injC56Stdlib6ZArith6BinInt1Z8min_specC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow=bytes_at_nth1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8D_trdefs4TRETC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs3CLXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_hdr;tr_ret_walkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8so_linesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3=ret_tail_cpsEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_hdrAtr_ret_walk_countC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_tr3?target_run_cpsEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:t_emit_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8t_eq_symK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes03c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file4Fevws_call_chunks_splitc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file4?payload_of_consC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS4cpsEI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9ct_chunksC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_iface:musl_afterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_iface7e_closeI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio;stdout_initC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs:CREDIT_DRVI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_iface7GOT_SSPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs<GOT_LLVMINITC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs7S_SHORTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs6S_OVERC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8e_fwriteC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3;s_short_lenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3:s_over_lenC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z7inj_minC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface6e_freeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6D_defs4TP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout<g_read_stageC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AC56Stdlib6ZArith6BinInt1Z;le_preorderI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_iface9SSP_GUARDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface;STDERR_FILEC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file37s_shortC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3;s_short_msgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file36s_overC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7D_file3:s_over_msgI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C46Stdlib9micromega8ZifyInst7Inj_Z_ZI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Lemma ft_short : forall (data : list byte), Z.of_nat (length data) < 6 -> file_trace (map bv_unsigned data) = mkCT 2 msg_short_hdr 2.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h04__x1h17__arithh24__ffh38__varmaph45__with51bh64cstrh71Hh84datah91np;1p;2p;3p;4p;6p;7p;8p10000p4p70R0p1000`p4p710R1p8P0g001<R0p4p710R2p8p1001Zp4p70R3p1002Hp4p710p8P3P2p8P3p1002gp4p710p8P3p1003Dp4p710p8P3g003\R3p4p7210R4p8p1004;p4p7210R5P1p8P5P2p8P4P1p8p1004gp4p7210P2p8g005Fj10Tg005kj1QTg006Ij1GTg006lj1DTg007Lj24Tg007lj16Tg008Lj1PTg0091j17Tg009Oj21Tg009kj29Tg00:Hj3;Tg00;gj25Tg00<Dj1^Tg00<nj4?Tg00=Jj1YTg00>lj2WTg00?Ij1VTg00@nj1UTg00BRj2TTg00D9j1RTg00E_j2OTg00GBj32Tg00G\j2=Tg00H6j2LTg00HVj1KTg00I;j2HTg00IWj1ITg00J7j2JTg00JUj1FTg00K3j1MTg00K^j2NTg00LAj2<Tg00Ldj4BTg00MOj1ETg00N1j2STg00NSj2aTg00O?j3`Tg00O^j4_Tg00PPj4ATP0j6:Tg00Pkj2]TP3j4ZTg00QKj1[Tg00S0j7\Tg00STj8XTf0R3#0#0p=C%03#0#0#0p=3g00T8R0g00TXR2723p=8f1R1g00U8R4g00UWR5P5g00V7R6P3g00VWF\p=@f3R7P4P5P5P6f2R4P1P3GXp=>g00W7R8#0R9#CR:#QR;#GR<#D14<3#6%P8#0#7R='1g00W\R>14<1R?g00X;R@P0P@%0:#C#3#3#3#3#3#7R:%63RA'9%79R9g00Y^;;9RBP0P@15A=g00[D=;99RCP0P@P<g00\lRD%^;R;P4C?RE#Y,W=RF,5Ag00]J=;99R9%VE%UE'T#Rg00_4RE'ORAn0100000020000n0100000020000n0100000020000;2CX9>P0g00_RR>P0P@P3PBP0P@14<4#6RB/5=RGPCP0P@15BFP9PAn0100000020000RAn0100000020000n0100000020000=2@CX50P0P2P0P@P3PCPAn0100000020000=2@CX501=@C%6?RA/5=R9%8911B=[11A=%8G[1LA=%K?R?1HEARGg00`2R9#IRF%D9R91JD1RH%FDRI%MDRJPD1ND8R8g00`^RK1<D=CB,@JRL%E5R5PLC>1SJ6R6P3P41=021a34#8dA`DE1C_REb2b3b4X0D113=R2111=[^0DP314<7#6P4O2R4b1b6CAE:19:AR7A207>11B:[11A:19:B=20>[1]:AP?PGPFP9PHPIPJPLP5PDP8PK1<D:CB,@JC>P6PEb2b3b4X0D111:\2^0DP4b1b6CAE:P<PDP;P1C?R4,4DP<PDP;P1CZE:%[4=2@CeW7W8o"). Qed.

Definition cfgL (d0 d1 : byte) : Z := Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767.

Lemma cfg_len_cons : forall (d0 d1 : byte) (rest : list byte), cfg_len (map bv_unsigned (d0 :: d1 :: rest)) = cfgL d0 d1.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h02d0h12d1h24restp;1p;2g005Fj10Tg005kj15Tg006Ij12Tg006lj11Tg00aEj24Tg00G\j23Tg00W7#0#0#0#5#2R0%10g00\lf2f1'4'3W2X10W0o"). Qed.

Lemma ft_over : forall (d0 d1 : byte) (rest : list byte), 6 <= Z.of_nat (length (d0 :: d1 :: rest)) < 67108864 ->
  Z.of_nat (length (d0 :: d1 :: rest)) < 6 + cfgL d0 d1 ->
  file_trace (map bv_unsigned (d0 :: d1 :: rest)) = mkCT 2 msg_cfg_overrun 2.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h04__x1h14__p1h27__arithh34__ffh48__varmaph55__with61bh74cstrh84__x2h92H1h:2H2h;2d0h<2d1h=1nh>4resth?1zp;1p;3p;2p;4p;6p;7p;8g005Fj12Tg005kj1]Tg006Ij1VTg006lj1OTg008Lj1dTg0091j1?Tg00bcj31Tg007Lj26Tg007lj18Tg00I;j24Tg009Oj20Tg00cCj2FTg00aEj2;Tg00>lj25Tg009kj2DTg00:Hj3BTg00;gj23Tg00<Dj1`Tg00<nj4MTg00=Jj1JTg00?Ij1\Tg00@nj1[Tg00BRj2ZTg00D9j1YTg00E_j2XTg00G\j2ITg00H6j2WTg00HVj1UTg00IWj1TTg00J7j2LTg00c^j1STg00d<j4RTg00JUj1QTg00K3j1PTg00K^j2GTg00LAj2HTg00dZj3nTg00Ldj4=Tg00MOj1mTg00N1j2lTg00NSj2kTg00O?j3jTg00O^j4hTg00PPj4@Tg001<j6:Tg00e=j2cTg00e]j6bTg00Pkj2aTg00fAj3eTg003\j4fTg00QKj1_Tg00GBj3ATg00S0j7gTg00STj8^Tg00ggj7iTf0R0#2#2p=N%20#2#2#2p=9g00X;R1f1R2;A0p=7g00T8R3g00TXR47A0p=CP2g00U8R5g00UWR6P6g00V7R7P0g00VWFgp=>f3R8P5P6P6P7f2R9P2P0G^p=Eg00_RR:9A30p=<P9P5P6P6P7P2P0Fip=Kg00W7R;#2R<#NR=#]R>#VR?%O?%d;#2#?R@A1?2091?9,6?#8RA'4%2=#N#9#9#9#9#9#?R=,0A'FA1?9291?8,6?#81;89,5@'0g00W\RAf4RBA1?8951?RC,6?RDP3P1%80RE,D=%?<RFg00Y^;BFRGP3P113E@g00[D=BFFRHP3P1P?g00\lRI%`>R>f5RJA1?B851?RKCMRL#J,5@,3Eg00]J=BFFRF%\L%[L'Z#Yg00_4RL'XREn0100000020000n0100000020000n0100000020000/7FX=API1;B8RAP3P116?K#8RK,D=RMPGP3P113K@RNPHP3P115@0,3KPFPEn0100000020000n0100000020000n0100000020000/7FX?IP3P:P3P1P0PGP3P1PNPHP3P11;JB,5@RG,3KROPFPEn0100000020000RPn0100000020000n0100000020000/7FX63P3P:P3P1P0PHPPn0100000020000/7FX63P3P4P3P1P0PFPEn0100000020000/7FX631I1F%8DR115@ARA'3RE%CE10KG[101A%CO[1W1A%UDRD14L1RAg00`2RO#TRG%OOROPI1LI9P2%SICR%QIRE%PIRPPI1GI;R;g00`^RH1HI@R:1GI<5nIC=,>PR<%m6RQP<CE1lP7R<P0P91I341k09#CdAjIL2ChRLb3b4b5X0IX8I15@2,0015@9,02[^0I^8IP0f6R4/;JA1?JB91?4,6?#8R4P9O3b2b7C@E:131@RJ%<J14@K[14@1%<N[1c1@PDPAp-0RNPGPO1LI2RJPEPPPIP:g00hKP;C=,>PR:PPP5P6P6P7P8EbR75KPPQP:CEP<PLb3b4b5X0IW114@0/F214@2[^0I^1NP0104=P4P8O3b2b7C@E:1D=1R:%<:10K=[101=%<M[1a=1PDPAPGPOPJPEPPPIP;PH1HI=C=,>PRH9KP7PQPHCEP<PLb3b4b5X0IX1N100=,F2102=[^0I^1NP014@4P4P8O3b2b7C@E:P?PIP>PCCMR4#JAeB89E:16I4P?PIP>PCCfE:%_4/7FeW:W9W>X<?W;o"). Qed.

Lemma ft_good : forall (d0 d1 d2 : byte) (rest : list byte), Z.of_nat (length (d0 :: d1 :: d2 :: rest)) < 67108864 ->
  6 + cfgL d0 d1 <= Z.of_nat (length (d0 :: d1 :: d2 :: rest)) ->
  file_trace (map bv_unsigned (d0 :: d1 :: d2 :: rest))
  = mkCTc (call_chunks (harness_msgs (payload_of (map bv_unsigned (d0 :: d1 :: d2 :: rest))) (Z.to_nat (tr_calls (cfgL d0 d1) d2)))) 0.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "p'0h04__x1h11bi001bh27__arithh34__ffh44__p1h58__varmaph65__with74__x2h84cstrh91zh:1Eh;1Hh<2H1h=2H2h>2d0h?2d1h@2d2hA1ni011nhB1ri021rhC4resti031ep&0p;1p;2p;3p;4p;6p;7p;8g005Fj16Tg005kj1~Tg006Ij1rTg006lj1nTg007Lj2:Tg007lj1=Tg0091j1?Tg009Oj29Tg008Lj1MTg00aEj2<Tg00>lj20Tg00I;j24Tg00bcj3>Tg009kj2ZTg00:Hj3YTg00;gj23Tg00<Dk105j2@Tg00<nj4HTg00=Jj1eTg00?Ij1FTg00@nj1cTg00BRj2GTg00i2j2fTg00jTj2QTg00l4j2^Tg00lQj2qTg00m3R0j2pTg00mVj1]Tg00G\j2VTg001<j6ETg00n6k10=Tg00nOj2UTg00nlj2mTg00oQj2ITg00ooj2STg010Ij2KTg00H6k20;Tg00HVj1[Tg00IWk10:Tg00J7j2lTg00JUk108Tg00K3k107Tg00LAj2TTg00K^j2kTg00MOk104Tg00Ldj4RTg010bk603Tg00N1k202Tg00NSj2}Tg00O?j3|Tg00O^j4{Tg00PPj4NTg00fAj3zTg00e=j2bTg00c^j1yTg00d<j4xTg00dZj3aTg011Fj1dTg011ej2WTg012Nj3`Tg0137j2wTg00Pkj2vTg003\k400Tg00QKk101Tg00D9j1_Tg00E_j2jTg00GBj3PTg00S0j7uTg00e]j6tTg013ck706Tg014Gj7sTg00STk809Tf0R1#6#6p=of6R2f5R3f4R4f3R5f2R6f1R7;>13>3>p=8%61#6#6#6p=JA>6719>45p>0<%_1g00_4R8'jp=O%]1,G7#_/j8p=5g00X;R9?P71p=21I67/01p=;g00\lR:?P18p=L%M1#Mp=A1481p=1g00T8R;g00TXR<7P1p=\P:P7g00hKP1CRp=DP7g00U8R=g00UWR>P>g00V7R?P1g00VWFup=7P7P=P>P>P?P1Etp=iP6P=P>P>P?P7P1K06p=hP6P=P>P>P?P7P1Fsp=gP5P=P>P>P?P6P7P1L09p=Bg00_RR@9P;1p=CP;P@P5P6P7P1EEp=Xg00W7R@#6RA#oRB#~RC#rRD%nDPDP5PDP6PDP7P1F8,:D#=%6B#JRB#o#J#J#J#J#?RE'9%M@RF#6#?RG1<45'0PDP4PDP5PDP6P7F8,:D#='4g00W\RHPDP3PDP4A>D56RII0<RJ,:DRKP;P9%=1RL,ZE%?ARMg00Y^;YMRNP;P913LGg00[D=YMMROP;P9PDP:&05CRPPDP2PDP3PDP4P5F8RQCHRR#e,0G,3Lg00]J=YMMRL%FRRS%cR'G#ORTn0100000020000n0100000020000n01000000200001<23RU/f4,5SRV'2XAHP:1<34RHP;P91:DQRQ#=RW,ZERXPNP;P913WGRYPOP;P910G1RZ,3WPLPTn0100000020000n0100000020000n0100000020001/2VX9:P;P9P1PNP;P9PYPOP;P910GURN,3WR[PLPTn0100000020000R\n0100000020000n0100000020001/2VX1;P;P9P1POP\n0100000020000/2VX1;P;P9P1PLPTn0100000020000/2VX1;P:PHP;P:1381RV1QRMP8n0100000020000%?FRR%?@RT3;,5SP;P:1^U8RUPT1@C4RL?;RTn0100000020000,5S'2X9:1qH8%LH1^H8'pPUP;P0f7R0/<2RU#LPDP:PPPDf9RSPDf8R\PDP0P2F8CHRO#FR]P;P:1<S\R^,381QOMP8n0100000020000?;RT'5P;P:P7PT1@C0RO?;RTn0100000020000,5]'2P71<\0#LR_P:P8PDP:PPPDf:R`PDPSPDP\P0F8RaCHRb#FRcP;P:PV1QbMP8n0100000020000?;RT'5%]TRb,Gc#O'2X9:1G]b#O,V9P^P1EEW:P1O1&0=_1@CSR_1@C\R^%?BRB'U'0Rb%MF#A#A#A#A#A#A#?RF'm1IbF#1%1b%1FRb'S'KP;P<PDP:PPPDf;R]PDP`PDPSP\F8CHRV#FRdP;P:P11QVMP8n0100000020000?;RT'5A;_RT,5d'2X1;A;^RT,5c,V91<`SRS,38R9%\91<]`R`,98[198SR9138`#\[20;8S1:DaRa#[%=a#1p-0Rag00`2RS$0:R`%nSRc1l:7RT&08:RR&07:Rd1T:8R_1k:@R@'D,7d1id51T:F,D_,7dRV5hd5gd&04>RMPdPdP=P>P>P?P:P@g014kP_CR,7dJ03PMP:P_g00`^R>P@CR,7dCBCB202d?R?P1P61V;<1}16#\dA|:87C{R<b3b5b6X0:W4%111S7b'K%L7g015R[1986[[^0:^4aP1f<,@C1@C]/UB'0R]#11I]FP6P5O4b2b8P9eCNEEb;W:P1O1n10210010200021110311101b1bBPDP:PPPJCHR9#eR]Az34IRIEE%F9R8%c9'G#O1fH5,58R8'2e%=KR;10GHRH'3R=%C=14NW[14H;%C[[1b;H%[KRK%1;RHP`PcP:1l:6P7%y:CxR[PRPd1T:GRN=a:@1k:ARA'D,7dR=PMP=CBP?P<b3b5b6X0:X7:14Z710G7/46[^0:^7:P1PDP0PDP2PDP3P4F8,:D#=RZPUP6O3b2b8CNCX13;GRU%CU14GW[14G;RU%CY[1b;G1@C31ULB'0RL/mF1ILF#1%1L/Sb'K%[Q%1Wg015oRQ#dRL#d,W:1W:L1W:Q5`:5`:g016N'w=>S`PcP[PRPd1D_A,7d1id4=hdV5gdPMPdAa:NA/D@,7dPM1DN@,7dCBCBP?P<b3b5b6X0:X7:X4a%171S6b'K10G6/4714G6[[^0:^7:^4aP11UOB,0^R^#11I^FPDP\PDP0PDP2P3F8,:D#=P6P5O5b2b8b;PUeCNCX1ZE;RU%CU19WE[19;E%CX[1vE;PKPHP`PcPTPRPdP:P@P>1T:ECR,7dRdPMPdCBP?P<b3b5b6X0:191E197E[^0:P1PZP5O2b2b8CNCXP]PIEE1::9PDP:PPPJH00EE&019/28eW=W<WCX@DX?DW>o"). Qed.

Lemma evws_repeat : forall fd M k, evws (repeat (fd, M) k) = concat (repeat (evw fd M) k).
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h01kh11lh22IHh31Mh42fdp;1p;2p;4p;3p;6g006lj1;Tg017:j2@Tg017Zj46Tg002Hj30Tg018:j15Tg019Yj21Tg01;7j22Tg00GBj33Tg00G\j29Tg01;Rj38Tg01;oj37Tg002gj34Tg001<j6:Tg00bcj3?Tg01<Lj2>Tg011Fj1=Tg01>0j4<Tg00\lR0%;0R1g00W\R2g01>QR3#;R41@01R5P0P1f3R6f2R7C6f0R830#51167=048,2333R9X02f1R:,17g015o504,23,94P4P0P1f4R;P6C6R<9801A701<'1A05<:R=#5R>543f5R?/1;R@A04@7,23543R@9348X14P411;6R6=04:,23R7P0P1P?P;C6R;9801A701;'1=438=34@X14A4367,94P>P8E:A?5<=#51><=E:%=:R:905<#5A046:,23534eX29X02P8C<W0W3W4o"). Qed.

Lemma evws_call_chunks_split : forall (payload : list Z) k, (0 < k)%nat ->
  evws (call_chunks (harness_msgs payload k)) = ev_after (harness_msgsL_from the_zapiL (zlength payload) k 0) ++ evw 1 (zeros_out (k - 1)).
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "p'0h02H0h14__p1h21Hh37__arithh44__ffh58__varmaph65__with74__x1h84__x2h91ni001nh:1xh;4cstrh<1kh=2k0h>1lh?1mh@7payloadhA1yhB2z0p;1p;2p;3p;4p;<p;7p;6p;8p;Bg006lj1NTg01?GR0j2;Tg00BRj2ATg00D9j1<Tg018:j1CTg01?_j2?Tg01ABj18Tg0091j1^Tg011FR1j11Tg01Bmj2=Tg01CDj16Tg019Yj27Tg00GBj30j1OTg009OR2j2FTg00G\j29Tg01Dhj4STg00IWj1gTg00c^j1eTg00JUj1dTg00K3j1cTg00LAj2VTg00Ldj4ETg00MOj1\Tg00N1j2[Tg00NSj2ZTg00O?j3YTg00O^j4XTg01EOj4PTg007lR3j14Tg00>lj2:Tg01G@j23Tg01G]j2DTg01H:j2WTg01H]j3|Tg01I:l<LTg00HVj1xTg00I;j2GTg01I_j2uTg00cCj2>Tg00ooj2UTg011ej2@Tg01JAj1qTg01J_j2oTg01K@j3nTg012Nj3BTg0137j2ITg00bcj3JTg00J7j2kTg00d<j4fTg005Fj1hTg00K^j2RTg00dZj3iTg01Kij3jTg013cj7lTg01LLj4mTg01M7j2bTg001<j6aTg000`j6rTg002gj3`Tg00S0j7sTg00e]j6tTg00STj8_Tg01Nll<vTg01OQlBwTg00ggj7]Tg01P7R4f1R5f0R6g00_4R7CPp=Kg01>QR8?`56p=5g00W\R9g00\lR:P0P3P2g01Q\R;g015oR<P7P5P<P7P6M<Lp=pP5g00U8R=g00UWR>P>g00V7R?P6g00VWFsp=2P5P=P>P>P?P6Etp=Qf3R@P=P>P>P?f2RAP5P6G_p=HP9P9P:P:P1P3P3P@g01R>PAP5P6M<vp={P9P9P9P:P:P:g01RbP3P3P3f6R1g01SBf5RBf4RCP@PAP5P6MBwp=zP9P:P0P3P2P;P<P7P@PAP5P6M<Lp=yP:P5g014kP6CEp=MPAP=P>P>P?P5P6F]p=T%N:P91;<6%N8R81A@5#<#C1?:@/K5#8g00W7R;#^R2%1<R0,=5#6'7'530[P61;<<RDPD1F77RD19:7RE/pEP6CSPDp-0RFg00`2RG#gRH%NGRI%e:RJ%d:RK%c:RLP:1V:7RMg00`^PMCE,2L%\>RN1QLACH1[L?ROP6PAg00T8RPg00TXRQ'91Z6A=0PQdAY:75CXRQb4b5b6W1P5\D^1FP61AC<#<#CP41?:CP<P7CP#81=<0#6,72'5508P5O2b3b0W2%16,;<%15R4/=0RD9095RP%45RR1:R2RS/32,D7RT50:P9P:%O9P3%O:%4690:RA09561W563|XA9X:9P5PR19:RR3PDPT1356,D7X?:X9:P4PS1:62RTX::RDP5PRP3C{R3P0P219:2FzM<L1;<41F7SRSPEP4PDPRO1P3CyP6CSPS%xA%4A,G7%4@/:2/32RS,u71F7S1D7SR3=0:S'>1GS7A0:37'>'U%4C/:2/32,D7P:%10R3#1,@:%q;,o:1@:3R35n:1@:<R<5B:RS5B:g016NRR'I1@:0=B:<9B:3/IR1ISR=JGH5JG5JGPIP:1k:AP5PJCfPKPLPLP=P>P>P?1QLC%h;,R:RC1R:;R;1V:2R?5i:=j:?R?'M,2L5TLP:P?g00hKR?PMCE,2L1MCM,2L5TLFlPNPLP:PMP?P;CE,2LPN1M;C,2LCHCHPOPQb4b5b6X7:X8:X1F13T2RT90:5,>A1GT7A0:57'>'U1G75A0:A@[[^7:^8:^1FP6%41RF/:2/32,F7P5PFPAP@O5b3bBb0b;b0CmPPP9PA%1@RP,A1#<#C1?:1/KP#8RP%66,72'5508X99P8%1AR1,ABRF#8%6A,72R5'5%6@,72,5P9086X>81?:B/K1#8/55,98%<F#C1bBAEa1=10P6Erb0W2X<9P6O1n0110000020011100X=9W@o"). Qed.

Lemma payload_of_cons : forall (d0 d1 : byte) (rest : list byte),
  payload_of (map bv_unsigned (d0 :: d1 :: rest)) = map bv_unsigned (skipn (Z.to_nat (6 + cfgL d0 d1)) (d0 :: d1 :: rest)).
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h02d0h12d1h21lh34resth41zp;1p;2p;3p;4p;5p;6g005Fj11Tg005kj1CTg006Ij1;Tg006lj17Tg00aEj29Tg008Lj1=Tg0091j1<Tg00>lj25Tg00mVj14Tg00<Dj1:Tg00bcj30Tg00<nj42Tg01Sij33Tg00GBj36Tg00G\j2BTg01TGj5ATg001<j68Tg00=Jj1>Tg00fAj3?Tg00?Ij1@Tg00W7R0#1#1#1#CR1#;R2%72g00\lR3f2R4f1R5'9R6%73R7%=0#1#<R0f0R8'5#4P2P3%:1R1f3R9A0245502R:C2533P2P3P11994,50#4=32:C2R:36X43P7P2P3P11506#4R0A02589024R6532C2R9A678:X271B79P2P3P1P6C2R:9330P2P3P1P0P6DAE8%>:A?458E8%@:=679eW3X12W0o"). Qed.

Lemma zeros_out_split : forall k, (0 < k)%nat -> evw 1 (zeros_out k) = evw 1 [48; 10] ++ evw 1 (zeros_out (k - 1)).
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "p'0h02H0h14__p1h21Hh37__arithh44__ffh58__varmaph65__with74__x1h84__x2h91ni001nh:1xh;1bh<4cstrh=1kh>2k0h?1lh@1mhA1yhB2z0p;2p;1p;3p;4p;<p;7p;6p;5p;8p;Bg01?GR0j2ATg006lj1KTg0091j1FTg01CDj13Tg019Yj25Tg008Lj1VTg005Fj11Tg00IWj1WTg00bcj3<Tg011FR1j19Tg01Bmj2?Tg002gj32Tg00GBj30j1YTg009OR2j2DTg00G\j2:Tg01Dhj4UTg00c^j1mTg00JUj1iTg00K3j1fTg00LAj2RTg00Ldj4ETg00MOj1`Tg00N1j2^Tg00NSj2]Tg00O?j3\Tg00O^j4[Tg005kj1NTg01Tej2MTg01UKj2ZTg002Hj3LTg01;7j2QTg007lR3j18Tg00>lj2;Tg01G@j27Tg01G]j2=Tg01H:j2{Tg01H]j3zTg01I:l<JTg00HVj1pTg00I;j2BTg01I_j2nTg00cCj2@Tg00ooj2OTg011ej2>Tg01JAj1lTg01J_j2kTg01K@j3hTg012Nj3CTg0137j2HTg00J7j2eTg00d<j4gTg00K^j2STg00dZj3dTg01Kij3jTg013cj7cTg01LLj4oTg000`j6PTg01VAj5bTg00S0j7aTg00e]j6qTg00STj8rTg00<nj4sTg01Nll<_Tg01OQlBvTg00ggj7wTg00W\R4g00\lR5P0P3P2g01Q\R6g015oR7g00_4R8f1R9P7P8f0R:M<Jp=uP9g00U8R;g00UWR<P<g00V7R=P:g00VWFap=6P9P;P<P<P=P:Eqp=Xf3R>P;P<P<P=f2R?P9P:Grp=GP5g01>QR@P9P:Csp=4P4P4P5P5P1P3P3P>g01R>P?P9P:M<_p=yP4P4P4P5P5P5g01RbP3P3P3f6R1g01SBf5f4RAP>P?P9P:MBvp=xP4P5P0P3P2P6P7P8P>P?P9P:M<Jp=tP5P9g014kP:CEp=IP?P;P<P<P=P9P:Fwp=TP41A7:%K@R6g00W7R2#FR0%39'5%V2#1#1#1#1#F%12RB#V#1#F%W55<55<5RC,50RD%97RE,?9#3,5052@30[P:1A77RFPF1D88RF1:58RG/uGP:CUPFp-0RHg00`2RI#WRJ%KIRK%m5RL%i5RM%f5RNP51R58ROg00`^POCE,6N%`<RP1XN?CG1^N=RQP:P?g00T8RRg00TXRS':1]:?=0RSdA\589C[RSb4b5b6W1P9\F^1HP:%37,501?7E#3,5092@D506P9O2b3b0W2%9:,A7P6%1B#1RF#1#1#1#N/M0%NF/M:'ZX;5RF%99RR/?ERT#3RU925C'4%K5RV?LC?,Q5925C,4F=06:X?6A049TRW%89RX1;X0RY/70,=8RZ505P4P5%Y4P3%Y5%8:905XA049:1{9:3zXA4X:4P9PX1:5XR3PTPZ179:,=8X@5X95PRPY1;:0RZX:5RTP9PXP3CyR3PEP01:50FxM<J1A7R1D8YRYPGPRPTPXO1P3CtP:CUPY%p?%8?,B8%8>/;0/70RY,n81D8Y1=8YR3=05Y'@1BY8A0538'@'O%8A/;0/70,=8P5%9ER3#9,>5%l2,k51>53R35h51>57R75C5RY5C5g016NRX'H1>5E=C579C53/HX1HYX=<IJ5<I5<IPKP51e5?P9PLCgPMPNPNP;P<P<P=1XNA1S5BRB1S52R21R50RA5d5=j5ARA'I,6N5TNP5PAg00hKRAPOCE,6N1IBO,6N5TNFcPPPNP5POPAP2CE,6NPP1I2B,6NCGCGPQPSb4b5b6X75X85X1H17Z0RZ9059,@?1BZ8A0598'@'O1B89A05?>[[^75^85^1HP:%81R1/;0/70,D8P9P1P?P>O5b3bBb0b<b0CoPWP4P?ALVC>,Q5925C,4F%3:925C,4F506X94%3?925C,4F,:6%9?/?EP:EPb014FC14FU52@REP5P@PFPCPUDbEP%3RRR,4F=06Ee150R150U92@D506eW2X=4P:O1n0110000020011100X>4o"). Qed.

Lemma fd_remove_FD : forall argvb n, fd_remove (FD argvb n) (Z_to_bv 64 3) = fds0.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h05argvbh11np;1p;2g005Fj10Tg005kj13Tg006Ij12Tg006lj11Tg017:j25Tg00G\j24Tg00W7#0#0#0R0#3#2#1#1g00\l%00#0#0#3#2g01V]'5#1g01WU'4W1W0o"). Qed.

Lemma list3' : forall (l : list byte), (3 <= length l)%nat -> exists d0 d1 d2 r, l = d0 :: d1 :: d2 :: r.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "p'0h01rh12d2h22d1h31Hh42d0h54__p1h62H0h77__arithh84__ffh98__varmaph:5__with;1li001li011bp;1p;2p;3p;4p;6p;<p;7p;8g005Fj1@Tg005kj1TTg006Ij1MTg006lR0j1DTg011Fj1>Tg007Lj25Tg01Y2R1j23Tg00bcj31Tg00GBj32Tg01YLj20Tg00IWj1ATg008Lj1FTg0091j19Tg00I;R2j2?Tg00G\j26Tg01Dhj4=Tg00c^j1RTg00JUj1QTg00K3j1NTg00LAj28Tg00MOj1LTg00e]j6KTg00N1j2ITg00NSj2HTg00O?j3GTg00O^j4JTg01Yfj47Tg01I:l<CTg00Ldj4ETg00S0j7OTg00STj8PTg00W\R3g00\lR4P1g007lR5P2g01Z@R6f3R7f2R8f1R9g015oR:g00_4R;f0R<M<Cp=SP4P9g00hKP<CEp=<P9g00U8R=g00UWR>P>g00V7R?P<g00VWFOp=;P7P=P>P>P?P8P9P<GPp=:P3P4P1P5P2P6f5R6f4R2P7P8P9P<M<Cp=BA189<9127p=4g00W7R5#@R1#@#@#T#MR3#DR@%>:RA#>RB#>RC153<'3RDP0P3A139<RE9138RF9137RG92@6X0@,0@X13,03X23,03X43,03^3DP9%A3RD,53,3C13C:%F5#9R:/?;RHPCP:164:RI164;CSP<C=PHp-0RJg00`2RK#ARL%DKRK%R4RM%Q4RN%N4RO184:RP184;'<,;O%L>RQPOP=P>P>P?P8EKR>C:1IO?R?P<P8g00T8R=g00TXRR'61H<8=2=RdAG4;9CJR;b8b9b:W5P9\H^5JP<A2@DGX0@,0@X13,03X23,03X43,03P9O2b7b6W3P0P3A138<RH,53,3Cf7RR=136R==2@GX0@,0@X13,03X23,03X43,03]3P<A139DRS,53,3C13CA%95R5,?:RTPCP:PIPAP51645EBP<C=PTPLPKPMPNPO1845,<P,;OPQP>C:P?P;b8b9b:X5JP9\T^5JP<f8RT=13DRD=2@GX0@,0@X13,03X23,03X43,03P9O2b7b6W3P0P3f6R0=13H,53,3Cf;RH=13==2@GX0@,0@X13,03X23,03X43,03]3P<A136S,53,3C13CB%91R1,?:RSPCP:PIPBP11641EBP<C=PSPLPKPMPNPO1841,<P,;OPQP>C:P?P;b8b9b:X5JP9\S^5JP<f<RJ=13D=2@GX0@,0@X13,03X23,03X43,03P9O2b7b6W3P3f9RDP3P6PED4,53,3CP3P3f>P3f:RCA1306D4=2@GX0@,0@X13,03X23,03X43PCP3P3f=RGP3PDA1362D4A13GF52@X0@,0@X13,03X23P0P3P3PJP3PTA1327D4P3PJP3PTPED452@X0@,0@X13P8P@P3PHP3PRA1378D4P3PHP3PRA137<D452@X0@P9P3PCP3P0A1389D4,6@C7C7C7C7W3X0@X13P9P<O2n10110000020121101100X;@X23P9P<O2n10110000020121101100X;@X43P9P<O2n10110000020121101100P<O1W3W;o"). Qed.

Section File4.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
Variable data : list byte.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis CLS : close_contract RT.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FRN : free_null_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis FWR : fwrite_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FUZZ : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB.
Hypothesis VPR : vprintf_emit0_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage, S_SHORT, S_OVER in *; lia.

Theorem done_cpsE : Z.of_nat (length data) < 67108864 ->
  cpsE bsegs (RDONE RT OUT_rep ERR_rep XENV LIB argvb fs data)
    (evws (ct_chunks (file_trace (map bv_unsigned data))))
    (EXIT fs (ct_code (file_trace (map bv_unsigned data)))).
Proof using AF AF_DRV CLS MAL FRE FRN MCP FWR FUZZ VPR EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros Hbig T c HR Hk.
  destruct HR as (Σ & usp & ap & path & buf & cap & gp & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s8 & s9 & s10 & s11
                  & t3 & t4 & t5 & t6 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & F & fc & m & HA & HD & HLS & HBUF & Hdc & HCAP).
  pose proof HD as ((ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0) & HB & Hap & Hhi & SPW).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof HLS as (LV & FRS & CR & USP0').
  pose proof (cap_ok_range cap HCAP) as CAPR.
  assert (INB : In (buf, cap) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m buf cap ART0 INB) as (PR1 & PR2 & PR3).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  set (n := Z.of_nat (length data)) in *.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (UTOP : usp + 16 <= USTACK_TOP) by ul.

  apply (CLS Σ (FD argvb n) fs (Z_to_bv 64 0x8495c) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2)
           (Z_to_bv 64 buf) (Z_to_bv 64 3) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 n) (Z_to_bv 64 3) (Z_to_bv 64 cap)
           (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3 t4 t5 t6 F fc m 3 lo); try reflexivity; try assumption.
  - lia.
  - unfold FD. rewrite fd_lookup_insert_same. discriminate.
  - rewrite EU. exact ST0.
  - rewrite EU. ul.
  - ul.
  - intros cf1 (m1 & Hc1). rewrite fd_remove_FD in Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (RS1 & (ART1 & MI1 & WM1 & ST1 & MU1)) & Hc1').
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EU in ST1, MU1.
    rewrite (ret_pc_even 0x8495c) in Hc1' by lia.
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1).
    { apply (CLX_munch OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _ CLX0 MU1 WM1).
      intros x Hx. cbn. split; [ul| exact I]. }
    assert (FR1 : main_frame m1 usp c0 c1 c2 c3 c4 c5 c6 c7).
    { apply (main_frame_agree m m1 usp _ _ _ _ _ _ _ _ FR0); [| exact WM1]. apply (agree_of_munch _ _ _ _ MU1).
      intros x Hx. cbn. split; [lia| exact I]. }
    assert (HBUF1 : bytes_at bsegs m1 buf data).
    { apply (bytes_at_agree bsegs m m1 _ _ HBUF). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [ul| exact I]. }
    assert (FC1 : FCTX RT OUT_rep ERR_rep XENV LIB Σ stdout_init usp buf cap c0 c1 c2 c3 c4 c5 c6 c7 m1).
    { split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|]. split; [exact FR1|]. split; [exact ST1|].
      split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [rewrite LV; left; reflexivity|].
      split; [exact FRS| exact UTOP]. }
    pose proof (AF_DRV Σ m1 ART1) as (SC1 & _ & _ & ACS & ACO).
    destruct (Z.ltb_spec n 6) as [SHORT|LONG].
    +
      rewrite (ft_short data SHORT) in Hk |- *. unfold mkCT in Hk |- *. cbn [ct_chunks ct_code evws fst snd] in Hk |- *.
      pose proof (hdr_short_walk usp n gp t0' t1' t2' (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 buf) (Z_to_bv 64 path)
                    (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m1
                    ltac:(lia) SC1 MI1) as W1.
      lazymatch type of W1 with evt bsegs _ ?X =>
        assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
      clear W1.
      rewrite <- s_short_msg.
      apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
      intros cf2 Hc2.
      destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & <- & Hc2').
      rewrite <- s_short_len in Hc2'.
      exact (diag_tail_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV FRE FWR EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
               Σ usp buf cap S_SHORT s_short gp t0' t1' t2' a4' a5' a6' a7' (Z_to_bv 64 path) (Z_to_bv 64 n) (Z_to_bv 64 3) (Z_to_bv 64 cap)
               (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m1
               FC1 (s_short_at m1 MI1) ltac:(rewrite s_short_len; exact ACS) ltac:(ul) ltac:(rewrite s_short_len; ul) ltac:(rewrite s_short_len; lia)
               (or_introl eq_refl) T cf2 Hc2' Hk).
    +
      destruct (list3' data ltac:(lia)) as (d0 & d1 & d2 & rest & ED). subst data.
      set (L := cfgL d0 d1) in *.
      assert (LR : 0 <= L < 32768).
      { unfold L, cfgL. change 32767 with (Z.ones 15). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
      destruct (Z.ltb_spec n (6 + L)) as [OVER|GOOD].
      *
        rewrite (ft_over d0 d1 (d2 :: rest) ltac:(lia) OVER) in Hk |- *. unfold mkCT in Hk |- *. cbn [ct_chunks ct_code evws fst snd] in Hk |- *.
        pose proof (hdr_over_walk usp buf n d0 d1 (d2 :: rest) gp t0' t1' t2' (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 path) (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                      t3' t4' t5' t6' F' fc' m1 ltac:(lia) ltac:(lia) ltac:(ul) HBUF1 OVER SC1 MI1) as W1.
        lazymatch type of W1 with evt bsegs _ ?X =>
          assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
        clear W1.
        rewrite <- s_over_msg.
        apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
        intros cf2 Hc2.
        destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (b0 & b1 & ->) & Hc2').
        rewrite <- s_over_len in Hc2'.
        exact (diag_tail_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV FRE FWR EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                 Σ usp buf cap S_OVER s_over gp t0' t1' t2' a4' a5' a6' a7' b0 (Z_to_bv 64 n) (Z_to_bv 64 3) b1
                 (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m1
                 FC1 (s_over_at m1 MI1) ltac:(rewrite s_over_len; exact ACO) ltac:(ul) ltac:(rewrite s_over_len; ul) ltac:(rewrite s_over_len; lia)
                 (or_intror eq_refl) T cf2 Hc2' Hk).
      *
        rewrite (ft_good d0 d1 d2 rest ltac:(lia) GOOD) in Hk |- *. rewrite payload_of_cons in Hk |- *.
        fold L in Hk |- *.
        set (calls := tr_calls L d2) in *.
        pose proof (tr_calls_range L d2) as TCR. fold calls in TCR.
        pose proof (hdr_good_walk usp buf n d0 d1 (d2 :: rest) gp t0' t1' t2' (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 path) (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                      t3' t4' t5' t6' F' fc' m1 ltac:(lia) ltac:(lia) ltac:(ul) HBUF1 eq_refl GOOD MI1) as W1.
        lazymatch type of W1 with evt bsegs _ ?X =>
          assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
        clear W1.
        apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
        intros cf2 Hc2.
        destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (b0 & ->) & Hc2').
        fold L in Hc2'.

        set (payload := skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in *.
        assert (LPL : Z.of_nat (length payload) = n - 6 - L) by (unfold payload; rewrite length_skipn; lia).
        assert (BPL : bytes_at bsegs m1 (buf + 6 + L) payload).
        { pose proof HBUF1 as X. rewrite <- (firstn_skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in X.
          apply bytes_at_app in X. destruct X as [_ X]. rewrite length_firstn in X.
          replace (buf + Z.of_nat (Nat.min (Z.to_nat (6 + L)) (length (d0 :: d1 :: d2 :: rest)))) with (buf + 6 + L) in X by lia. exact X. }
        assert (BC : bytes_at bsegs m1 (buf + 2) [d2]).
        { pose proof (bytes_at_nth1 bsegs m1 buf (d0 :: d1 :: d2 :: rest) 2 d2 HBUF1 eq_refl) as X. exact X. }
        assert (HPRE : TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap (buf + 2) L (buf + 6 + L) (n - 6 - L) d2 payload c0 c1 c2 c3 c4 c5 c6 c7 m1).
        { split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|]. split; [exact FR1|]. split; [exact ST1|].
          split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [exact LV|].
          split; [exact FRS|]. split; [exact CR|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [intros _; exact BC|].
          split; [exact LR|]. split; [lia|]. split; [lia|]. split; [exact BPL|]. split; [lia|]. split; [lia| exact UTOP]. }

        cbn [ct_chunks ct_code] in Hk |- *.
        rewrite (evws_call_chunks_split _ (Z.to_nat calls) ltac:(lia)).
        unfold zlength. rewrite length_map, LPL.
        eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
        eapply (target_run_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV MAL FRE FRN MCP FUZZ VPR OUT_loc ERR_loc XENV_loc
                  LIB_loc IO_img XENV_img XTR Σ usp buf cap (buf + 2) L (buf + 6 + L) (n - 6 - L) d2 payload gp t0' t1' t2' b0 a5' a6' a7'
                  (Z_to_bv 64 (buf + 2)) (Z_to_bv 64 buf) (Z_to_bv 64 L) (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1)
                  (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m1 HPRE); [exact Hc2'|].
        intros cf3 (Σ3 & gp3 & u0 & u1 & u2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v6 & v7 & v8 & v9 & v10 & v11 & u3 & u4 & u5 & u6
                    & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & F3 & fc3 & m3 & Hc3 & ART3 & MI3 & CLX3 & FR3 & ST3 & B16' & ULO3 & USP3
                    & SPW3 & LV3 & FRS3 & UT3).
        assert (FC3 : FCTX RT OUT_rep ERR_rep XENV LIB Σ3 (so_lines (Z.to_nat calls - 1)) usp buf cap e0 e1 e2 e3 e4 e5 e6 e7 m3).
        { split; [exact ART3|]. split; [exact MI3|]. split; [exact CLX3|]. split; [exact FR3|]. split; [exact ST3|].
          split; [exact B16'|]. split; [exact ULO3|]. split; [exact USP3|]. split; [exact SPW3|]. split; [exact LV3|].
          split; [exact FRS3| exact UT3]. }
        destruct (Z.ltb_spec (bv_unsigned d1) 128) as [NC|CNT].
        -- pose proof (tr_ret_walk usp d1 gp3 u0 u1 u2 (Z_to_bv 64 (buf + 2)) (Z_to_bv 64 buf) (Z_to_bv 64 0) w1 w2 w3 w4 w5 w6 w7
                         (Z_to_bv 64 L) (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 F3 fc3 m3
                         NC MI3) as W3.
           lazymatch type of W3 with evt bsegs _ ?X =>
             assert (W3' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W3) end.
           clear W3.
           apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ3 fds0 fs _ _ W3') Hc3).
           intros cf4 Hc4.
           destruct (ASTA_unpack RT Σ3 _ _ cf4 Hc4) as (ms4 & <- & Hc4').
           exact (ret_tail_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV FRE EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                    Σ3 (so_lines (Z.to_nat calls - 1)) 0 usp buf cap gp3 u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 e0 e1 e2 e3 e4 e5 e6 e7
                    F3 fc3 m3 FC3 ltac:(lia) ltac:(right; eexists; split; [| reflexivity]; lia)
                    T cf4 Hc4' Hk).
        -- pose proof (tr_ret_walk_count usp d1 gp3 u0 u1 u2 (Z_to_bv 64 (buf + 2)) (Z_to_bv 64 buf) (Z_to_bv 64 0) w1 w2 w3 w4 w5 w6 w7
                         (Z_to_bv 64 L) (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 F3 fc3 m3
                         CNT MI3) as W3.
           lazymatch type of W3 with evt bsegs _ ?X =>
             assert (W3' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W3) end.
           clear W3.
           apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ3 fds0 fs _ _ W3') Hc3).
           intros cf4 Hc4.
           destruct (ASTA_unpack RT Σ3 _ _ cf4 Hc4) as (ms4 & <- & Hc4').
           exact (ret_tail_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV FRE EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                    Σ3 (so_lines (Z.to_nat calls - 1)) 0 usp buf cap gp3 u0 u1 u2 (Z_to_bv 64 251) w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 e0 e1 e2 e3 e4 e5 e6 e7
                    F3 fc3 m3 FC3 ltac:(lia) ltac:(right; eexists; split; [| reflexivity]; lia)
                    T cf4 Hc4' Hk).
Qed.

End File4.
