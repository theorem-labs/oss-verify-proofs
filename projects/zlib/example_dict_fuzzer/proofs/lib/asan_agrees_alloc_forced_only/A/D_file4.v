(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit
  D_loopdefs D_hdr D_trpro D_trwalk D_trdefs D_tr1 D_tr3 D_file3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_D_file4 () := "C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8nil_consC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib5Lists7ListDef6repeatC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List3revC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC46Stdlib5Lists4List:firstn_mapK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon4mkCTC56Stdlib6ZArith6BinInt1Z3ltbC45stdpp9bitvector;definitions;bv_unsignedC47Corelib5Lists7ListDef3mapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon7cfg_lenC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon:payload_ofC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon;harness_msgC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9cfg_callsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon;call_chunksK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon6ctrace01I47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic5proj2C56Stdlib6ZArith6BinInt1Z6leb_gtC46Stdlib5Lists4List:length_mapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon:file_traceK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon6ctrace00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon;msg_too_bigC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon=msg_short_hdrI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon?msg_cfg_overrunK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4bool02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file44cfgLK47Corelib4Init9Datatypes4list02I47Corelib4Init5Logic3and00K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z6ltb_geK46Stdlib9micromega5Tauto8GFormula03c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file4<cfg_len_consK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_trpro8tr_callsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec6Prelim4znthC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z6to_natC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z;land_nonnegC56Stdlib6ZArith6BinInt1Z4landI47Corelib4Init5Logic2or00C47Corelib4Init5Logic3iffK46Stdlib9micromega5Tauto8GFormula07K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula09K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon4evwsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon3evwC46Stdlib5Lists4List6concatC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9evws_consC47Corelib4Init9Datatypes7nat_indI4ELinuxProcessSemantics?LinuxProcessSem5State5event00C47Corelib4Init5Peano2ltC47Corelib4Init3Nat3subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9zeros_outC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith6BinInt1Z8max_specK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List9app_assocC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file49evws_one_c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file4;evws_repeatC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon8evws_appC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC47Corelib5Lists7ListDef5skipnC46Stdlib5Lists4List9skipn_mapI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs4fds0I47Corelib4Init5Peano2le00I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01C56Stdlib6ZArith4Znat5Nat2Z6inj_leC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_loopdefs5RDONEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon7ct_codeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs4EXITC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_loopdefs2FDC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface4PMfdC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_loopdefs4DCTXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_loopdefs5LOOPSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_loopdefs6cap_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7MAINCTXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs6path_bC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8argv_repC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs:main_frameC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface<af_sp0_rangeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_creditC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_loopdefs<cap_ok_rangeC46Stdlib5Lists4List2InK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=af_live_rangeC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry02K47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic9False_indC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_insertC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkitEfd_lookup_insert_sameC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC47Corelib7Classes?RelationClasses;reflexivityC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_emitC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_removeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6ret_stC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface4ASTAc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file4<fd_remove_FDC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx9CLX_munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>agree_of_munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit@main_frame_agreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>bytes_at_agreeK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file34FCTXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs:drv_constsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs<stderr_cellsK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file48ft_shortC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_hdr>hdr_short_walkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8asta_evtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file3:s_short_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file3>diag_tail_cpsEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS<cps_realizesc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file46list3'C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file47ft_overC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_hdr=hdr_over_walkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file39s_over_atK47Corelib4Init5Logic2or02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file47ft_goodC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_tr1>tr_calls_rangeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_hdr=hdr_good_walkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3sxbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8entry_stC47Corelib4Init5Logic8iff_reflC46Stdlib5Lists4List<length_skipnC47Corelib5Lists7ListDef6firstnC46Stdlib5Lists4List<firstn_skipnC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem<bytes_at_appC47Corelib4Init3Nat3minC46Stdlib5Lists4List=length_firstnC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith6BinInt1Z3minC46Stdlib9micromega;ZifyClasses3injC56Stdlib6ZArith6BinInt1Z8min_specC46Stdlib5Lists4List9nth_errorC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow=bytes_at_nth1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8D_trdefs4TRETC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs3CLXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_hdr;tr_ret_walkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8so_linesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file3=ret_tail_cpsEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_hdrAtr_ret_walk_countC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_tr3?target_run_cpsEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:t_emit_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8t_eq_symK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes03c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file4Fevws_call_chunks_splitc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file4?payload_of_consC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS4cpsEI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9ct_chunksC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_framesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface:musl_afterC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface7e_closeI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio;stdout_initC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs:CREDIT_DRVI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface7GOT_SSPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs<GOT_LLVMINITC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7S_SHORTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs6S_OVERC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8e_fwriteC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file3;s_short_lenC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file3:s_over_lenC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z7inj_minC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6e_freeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs4TP_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Layout<g_read_stageC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8SEGTOP_AC56Stdlib6ZArith6BinInt1Z;le_preorderI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface9SSP_GUARDC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface;STDERR_FILEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file37s_shortC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file3;s_short_msgC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file36s_overC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_file3:s_over_msgI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C46Stdlib9micromega8ZifyInst7Inj_Z_ZI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Lemma evws_one_ : forall fd bs, evws [(fd, bs)] = evw fd bs.
Proof. reflexivity. Qed.

Lemma ft_short : forall (data : list byte), Z.of_nat (length data) < 6 -> file_trace (map bv_unsigned data) = mkCT 2 msg_short_hdr 2.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h04__x1h17__arithh24__ffh38__varmaph45__with51bh64cstrh71Hh84datah91np;1p;2p;3p;4p;6p;7p;8p10000p4p70R0p1000`p4p710R1p8P0g001<R0p4p710R2p8p1001Zp4p710R3P1p8p10027p4p70R4p1002ep4p710p8P4P3p8P4P2p8P4p1003Dp4p710p8P4p1003ap4p710p8p10049p4p7210R4P1p8P4P2p8p1004ep4p7210P2p8g005Dj10Tg005ij1QTg006Gj1GTg006jj1DTg007Jj24Tg007jj16Tg008Jj1PTg008oj17Tg009Mj21Tg009ij29Tg00:Fj3;Tg00;dj25Tg00<Aj1^Tg00<kj4?Tg00=Gj1YTg00>hj2WTg00?Ej1VTg00@ij1UTg00BNj1TTg00D1j2RTg00EVj2OTg00G8j32Tg00GRj2=Tg00Glj2LTg00HLj1KTg00I1j2HTg00IMj1ITg00Imj2JTg00JKj1FTg00Jij1MTg00KTj2NTg00L7j2<Tg00LZj4BTg00MEj1ETg00Mgj2STg00NIj2aTg00O5j3`Tg00OTj4_Tg00PFj4ATP0j6:Tg00Paj2]Tg00QAj4ZTg00Q`j1[Tg00SDj7\Tg00Shj8XTf0R0#0#0p=C%00#0#0#0p=3g00TLR2g00TlR4720p=8f1R1g00ULR3g00UkR5P5g00VKR6P0g00VkF\p=@f3R7P3P5P5P6f2R3P1P0GXp=>g00WKR8#0R9#CR:#QR;#GR<#D14<0#6%P8#0#7R='1g00X0R>14<1R?g00XOR@P2P@%0:#C#3#3#3#3#3#7R:%60RA'9%79R9g00Z1;;9RBP2P@15A=g00[V=;99RCP2P@P<g00]=RD%^;R;P3C?RE#Y,W=RF,5Ag00][=;99R9%VE#U%TE'Rg00_DRE'ORAn0100000020000n0100000020000n0100000020000;2CX9>P2g00_bR>P2P@P0PBP2P@14<3#6RB/5=RGPCP2P@15BFP9PAn0100000020000RAn0100000020000n0100000020000=2@CX52P2P4P2P@P0PCPAn0100000020000=2@CX521=@C%6?RA/5=R9%8911B=[11A=%8G[1LA=%K?R?1HEARGg00`BR9#IRF%D9R91JD1RH%FDRI%MDRJPD1ND8R8g00`nRK1<D=CB,@JRL%E5R5PLC>1SJ6R6P0P31=241a03#8dA`DE1C_REb2b3b4X0D110=R4111=[^0DP014<7#6P3O2R3b1b6CAE:19:AR7A227>11B:[11A:19:B=22>[1]:AP?PGPFP9PHPIPJPLP5PDP8PK1<D:CB,@JC>P6PEb2b3b4X0D111:\4^0DP3b1b6CAE:P<PDP;P1C?R3,4DP<PDP;P1CZE:%[3=2@CeW7W8o"). Qed.

Definition cfgL (d0 d1 : byte) : Z := Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767.

Lemma cfg_len_cons : forall (d0 d1 : byte) (rest : list byte), cfg_len (map bv_unsigned (d0 :: d1 :: rest)) = cfgL d0 d1.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h02d0h12d1h24restp;1p;2g005Dj10Tg005ij15Tg006Gj12Tg006jj11Tg00aUj24Tg00GRj23Tg00WK#0#0#0#5#2R0%10g00]=f2f1'4'3W2X10W0o"). Qed.

Lemma ft_over : forall (d0 d1 : byte) (rest : list byte), 6 <= Z.of_nat (length (d0 :: d1 :: rest)) < 67108864 ->
  Z.of_nat (length (d0 :: d1 :: rest)) < 6 + cfgL d0 d1 ->
  file_trace (map bv_unsigned (d0 :: d1 :: rest)) = mkCT 2 msg_cfg_overrun 2.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h04__x1h14__p1h27__arithh34__ffh48__varmaph55__with61bh74cstrh84__x2h92H1h:2H2h;2d0h<2d1h=1nh>4resth?1zp;1p;3p;2p;4p;6p;7p;8g005Dj12Tg005ij1]Tg006Gj1VTg006jj1OTg008Jj1dTg008oj1?Tg00c2j31Tg007Jj26Tg007jj18Tg00I1j24Tg009Mj20Tg00cRj2FTg00aUj2;Tg00>hj25Tg009ij2DTg00:Fj3BTg00;dj23Tg00<Aj1`Tg00<kj4MTg00=Gj1JTg00?Ej1\Tg00@ij1[Tg00BNj1ZTg00D1j2YTg00EVj2XTg00GRj2ITg00Glj2WTg00HLj1UTg00IMj1TTg00Imj2LTg00cmj1STg00dKj4RTg00JKj1QTg00Jij1PTg00KTj2GTg00L7j2HTg00dij3nTg00LZj4=Tg00MEj1mTg00Mgj2lTg00NIj2kTg00O5j3jTg00OTj4hTg00PFj4@Tg001<j6:Tg00eLj2cTg00elj6bTg00Paj2aTg00fPj3eTg00QAj4fTg00Q`j1_Tg00G8j3ATg00SDj7gTg00Shj8^Tg00h5j7iTf0R0#2#2p=N%20#2#2#2p=9g00XOR1f1R2;A0p=7g00TLR3g00TlR47A0p=CP2g00ULR5g00UkR6P6g00VKR7P0g00VkFgp=>f3R8P5P6P6P7f2R9P2P0G^p=Eg00_bR:9A30p=<P9P5P6P6P7P2P0Fip=Kg00WKR;#2R<#NR=#]R>#VR?%O?%d;#2#?R@A1?2091?9,6?#8RA'4%2=#N#9#9#9#9#9#?R=,0A'FA1?9291?8,6?#81;89,5@'0g00X0RAf4RBA1?8951?RC,6?RDP3P1%80RE,D=%?<RFg00Z1;BFRGP3P113E@g00[V=BFFRHP3P1P?g00]=RI%`>R>f5RJA1?B851?RKCMRL#J,5@,3Eg00][=BFFRF%\L#[%ZL'Yg00_DRL'XREn0100000020000n0100000020000n0100000020000/7FX=API1;B8RAP3P116?K#8RK,D=RMPGP3P113K@RNPHP3P115@0,3KPFPEn0100000020000n0100000020000n0100000020000/7FX?IP3P:P3P1P0PGP3P1PNPHP3P11;JB,5@RG,3KROPFPEn0100000020000RPn0100000020000n0100000020000/7FX63P3P:P3P1P0PHPPn0100000020000/7FX63P3P4P3P1P0PFPEn0100000020000/7FX631I1F%8DR115@ARA'3RE%CE10KG[101A%CO[1W1A%UDRD14L1RAg00`BRO#TRG%OOROPI1LI9P2%SICR%QIRE%PIRPPI1GI;R;g00`nRH1HI@R:1GI<5nIC=,>PR<%m6RQP<CE1lP7R<P0P91I341k09#CdAjIL2ChRLb3b4b5X0IX8I15@2,0015@9,02[^0I^8IP0f6R4/;JA1?JB91?4,6?#8R4P9O3b2b7C@E:131@RJ%<J14@K[14@1%<N[1c1@PDPAp-0RNPGPO1LI2RJPEPPPIP:g00hYP;C=,>PR:PPP5P6P6P7P8EbR75KPPQP:CEP<PLb3b4b5X0IW114@0/F214@2[^0I^1NP0104=P4P8O3b2b7C@E:1D=1R:%<:10K=[101=%<M[1a=1PDPAPGPOPJPEPPPIP;PH1HI=C=,>PRH9KP7PQPHCEP<PLb3b4b5X0IX1N100=,F2102=[^0I^1NP014@4P4P8O3b2b7C@E:P?PIP>PCCMR4#JAeB89E:16I4P?PIP>PCCfE:%_4/7FeW:W9W>X<?W;o"). Qed.

Lemma ft_good : forall (d0 d1 d2 : byte) (rest : list byte), Z.of_nat (length (d0 :: d1 :: d2 :: rest)) < 67108864 ->
  6 + cfgL d0 d1 <= Z.of_nat (length (d0 :: d1 :: d2 :: rest)) ->
  file_trace (map bv_unsigned (d0 :: d1 :: d2 :: rest))
  = mkCTc (call_chunks (harness_msg (payload_of (map bv_unsigned (d0 :: d1 :: d2 :: rest)))) (Z.to_nat (tr_calls (cfgL d0 d1) d2))) 0.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "p'0h04__x1h11bi001bh27__arithh34__ffh44__p1h58__varmaph65__with74__x2h84cstrh91zh:1Eh;1Hh<2H1h=2H2h>2d0h?2d1h@2d2hA1ni011nhB1ri021rhC4resti031ep&0p;1p;2p;3p;4p;6p;7p;8g005Dj17Tg005ij1~Tg006Gj1rTg006jj1nTg007Jj2;Tg007jj1=Tg008oj1>Tg009Mj2:Tg008Jj1MTg00aUj2<Tg00>hj20Tg00I1j25Tg00c2j3?Tg009ij2ZTg00:Fj3YTg00;dj22Tg00<Ak105j2@Tg00<kj4HTg00=Gj1eTg00?Ej1FTg00@ij1GTg00BNj1bTg00i@j2fTg00jaj2QTg00l@j2^Tg00l]j2qTg00m?R0j2pTg00mbj1]Tg00GRj2VTg001<j6ETg00nBk10=Tg00n[j2UTg00o8j2mTg00o]j2ITg010;j2STg010Uj2KTg00Glk20;Tg00HLj1[Tg00IMk10:Tg00Imj2lTg00JKk108Tg00Jik107Tg00L7j2TTg00KTj2kTg00MEk104Tg00LZj4RTg010nk603Tg00Mgk202Tg00NIj2}Tg00O5j3|Tg00OTj4{Tg00PFj4NTg00fPj3zTg00eLj2cTg00cmj1yTg00dKj4xTg00dij3`Tg011Rj1dTg0121j2WTg012Zj3aTg013Cj2wTg00Paj2vTg00QAk400Tg00Q`k101Tg00D1j2_Tg00EVj2jTg00G8j3PTg00SDj7uTg00elj6tTg013ok706Tg014Sj7sTg00Shk809Tf0R1#7#7p=of6R2f5R3f4R4f3R5f2R6f1R7;?13?3?p=8%71#7#7#7p=JA?6719?45p>0<1_71g00_DR8'jp=O%]1,_7/j8p=4g00XOR9?P71p=31I67/01p=9g00]=R:?P18p=L%M1#Mp=A1581p=1g00TLR;g00TlR<7P1p=\P:P7g00hYP1CRp=DP7g00ULR=g00UkR>P>g00VKR?P1g00VkFup=6P7P=P>P>P?P1Etp=iP6P=P>P>P?P7P1K06p=hP6P=P>P>P?P7P1Fsp=gP5P=P>P>P?P6P7P1L09p=Bg00_bR@9P;1p=CP;P@P5P6P7P1EEp=Xg00WKR@#7RA#oRB#~RC#rRD%nDPDP5PDP6PDP7P1F8,;D#=%7B#JRB#o#J#J#J#J#>RE':%M@RF#7#>RG1<45'0PDP4PDP5PDP6P7F8,;D#='5g00X0RHPDP3PDP4A?D56RII0<RJ,;DRKP;P9%=1RL,ZE%>ARMg00Z1;YMRNP;P912LGg00[V=YMMROP;P9PDP:&05CRPPDP2PDP3PDP4P5F8RQCHRR#e,0G,2Lg00][=YMMRL%FR#GRS%bR'ORTn0100000020000n0100000020000n01000000200001<23RU/f4,4SRV'3XAHP:1<34RHP;P91;DQRQ#=RW,ZERXPNP;P912WGRYPOP;P910G1RZ,2WPLPTn0100000020000n0100000020000n0100000020001/3VX9:P;P9P1PNP;P9PYPOP;P910GURN,2WR[PLPTn0100000020000R\n0100000020000n0100000020001/3VX1;P;P9P1POP\n0100000020000/3VX1;P;P9P1PLPTn0100000020000/3VX1;P:PHP;P:1281RV1QRMP8n0100000020000%>FRR%>@RT39,4SP;P:1^U8RUPT1@C4RL?9RTn0100000020000,4S'3X9:1qH8%LH1^H8'pPUP;P0f7R0/<2RU#LPDP:PPPDf9RSPDf8R\PDP0P2F8CHRO#F#GR]P;P:1<S\R^,281QOMP8n0100000020000?9RT'4P;P:P7PT1@C0RO?9RTn0100000020000,4]'3P71<\0#LR_P:P8PDP:PPPDf:R`PDPSPDP\P0F8RaCHRb#F#GRcP;P:PV1QbMP8n0100000020000?9RT'4%]TRb,Oc'3X9:1O]b,V9P^P1EEW:P1O1&0=_1@CSR_1@C\R^%>BRB'U'0Rb%MF#A#A#A#A#A#A#>RF'm1IbF#1%1b%1FRb'S'KP;P<PDP:PPPDf;R]PDP`PDPSP\F8CHRV#F#GRdP;P:P11QVMP8n0100000020000?9RT'4A9_RT,4d'3X1;A9^RT,4c,V91<`SRS,28R9%\91<]`R`,:8[1:8SR9128`#\[20;8S1;DaRa#[%=a#1p-0Rag00`BRS$0:R`%nSRc1l:7RT&08:RR&07:Rd1T:8R_1k:@R@'D,6d1id51T:F,D_,6dRV5hd5gd&04>RMPdPdP=P>P>P?P:P@g0157P_CR,6dJ03PMP:P_g00`nR>P@CR,6dCBCB202d?R?P1P61V;<1}16#\dA|:87C{R<b3b5b6X0:W4%111S7b'K%L7g015^[1:86[[^0:^4aP1f<,@C1@C]/UB'0R]#11I]FP6P5O4b2b8P9eCNEEb;W:P1O1n10210010200021110311101b1bBPDP:PPPJCHR9#eR]Az34IRIEE%F9#GR8%b9'O1fH5,48R8'3e%=KR;10GHRH'2R=%C=15NW[15H;%C[[1c;H%[KRK%1;RHP`PcP:1l:6P7%y:CxR[PRPd1T:GRN=`:@1k:ARA'D,6dR=PMP=CBP?P<b3b5b6X0:X7:15Z710G7/56[^0:^7:P1PDP0PDP2PDP3P4F8,;D#=RZPUP6O3b2b8CNCX12;GRU%CU15GW[15G;RU%CY[1c;G1@C31ULB'0RL/mF1ILF#1%1L/Sb'K%[Q%1Wg016;RQ#dRL#d,W:1W:L1W:Q5a:5a:g016Z'w=?S`PcP[PRPd1D_A,6d1id4=hdV5gdPMPdA`:NA/D@,6dPM1DN@,6dCBCBP?P<b3b5b6X0:X7:X4a%171S6b'K10G6/5715G6[[^0:^7:^4aP11UOB,0^R^#11I^FPDP\PDP0PDP2P3F8,;D#=P6P5O5b2b8b;PUeCNCX1ZE;RU%CU1:WE[1:;E%CX[1vE;PKPHP`PcPTPRPdP:P@P>1T:ECR,6dRdPMPdCBP?P<b3b5b6X0:1:1E1:7E[^0:P1PZP5O2b2b8CNCXP]PIEE1;:9PDP:PPPJH00EE&019/38eW=W<WCX@DX?DW>o"). Qed.

Lemma evws_repeat : forall fd M k, evws (repeat (fd, M) k) = concat (repeat (evw fd M) k).
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h01kh11lh22IHh31Mh42fdp;1p;2p;4p;3p;6g006jj1;Tg017Fj2@Tg017fj46Tg002ej30Tg018Fj15Tg019dj21Tg01;Aj22Tg00G8j33Tg00GRj29Tg01;\j38Tg01<9j37Tg003Dj34Tg001<j6:Tg00c2j3?Tg01<Vj2>Tg011Rj1=Tg01>9j4<Tg00]=R0%;0R1g00X0R2g01>ZR3#;R41@01R5P0P1f3R6f2R7C6f0R830#51167=048,2333R9X02f1R:,17g016;504,23,94P4P0P1f4R;P6C6R<9801A701<'1A05<:R=#5R>543f5R?/1;R@A04@7,23543R@9348X14P411;6R6=04:,23R7P0P1P?P;C6R;9801A701;'1=438=34@X14A4367,94P>P8E:A?5<=#51><=E:%=:R:905<#5A046:,23534eX29X02P8C<W0W3W4o"). Qed.

Lemma evws_call_chunks_split : forall M k, (0 < k)%nat ->
  evws (call_chunks M k) = (evw 2 M ++ evw 1 [48; 10] ++ concat (repeat (evw 2 M) (k - 1))) ++ evw 1 (zeros_out (k - 1)).
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "p'0h01lh12H0h24__p1h31Hh47__arithh54__ffh68__varmaph75__with84__x1h94__x2h:1ni001nh;1xh<1Mh=4cstrh>1kh?2k0h@1mhA1yhB2z0p&0p;1p;2p;3p;4p;<p;7p;6p;8p;Bg006jj1VTg01?PR0j2NTg00D1j2GTg018Fj12Tg005Dj1;Tg008oj1LTg019dj23Tg008Jj1[Tg00IMj1TTg00c2j34Tg011RR1j18Tg01?hj2DTg002ej37Tg01;Aj2?Tg01@?j1ATg00G8j30j1WTg009MR2j2FTg00GRj2@Tg01Abj4\Tg00cmj1nTg00JKj1mTg00Jij1lTg00L7j2aTg00LZj4MTg00MEj1gTg00Mgj2fTg00NIj2eTg00O5j3dTg00OTj4cTg007jR3j19Tg00>hj2BTg01BIj2<Tg01Bfj2CTg01CCk205Tg01Cfk304Tg01DCl<UTg00HLj1{Tg00I1j2ITg01Dhj2zTg00cRj2JTg010;j2`Tg0121j2KTg01EJj1yTg01Ehj2xTg01FIj3wTg012Zj3ETg013Cj2RTg00Imj2vTg00dKj4uTg00KTj2^Tg00dij3tTg01G2j3rTg013oj7qTg01GUj4pTg017Fj2oTg017fj4>Tg003Dj36Tg01;\j3YTg01<9j3ZTg01H@j4STg000`j6HTg01H^j2_Tg001<j6=Tg01J@j3kTg01Kdj2bTg01<Vj2jTg00SDj7iTg00elj6|Tg00Shj8}Tg01MFl<hTg01MklB~Tg00h5k700Tg01>ZR4f1R5f0R636p=1f2R7=645=646p=5g00X0R8g00]=R9P0P3P2g01NQR:g016;R;g00_DR<P5P;P<P6M<Up=sP5g00ULR=g00UkR>P>g00VKR?P6g00VkFip=:P5P=P>P>P?P6E|p=Xf3R@P=P>P>P?P7P5P6G}p=OP8P8P9P9P1P3P3P@g01O3P7P5P6M<hp>03P8P8P8P9P9P9g01OWP3P3P3f6R1g01P7f5RAf4RBP@P7P5P6MB~p>02P8P9P0P3P2P:P;P<P@P7P5P6M<Up>01P9P5g0157P6CMp=PP7P=P>P>P?P5P6K00p=]A64569647p=Q%V9R:P81N;6%V4R21G@5#2g00WKR0#;RC#LRD/3@RE%L0RF%[0#;#;#;#;#L%[C#;#L%T9549549RG'3RH%8;RI,D5RJ972E,?4'1%AJ,3F3530[P61N;;RJPJ1F<<RJ1@9<RE/sEP6C\PJp-0RKg00`BRL#TRM%VLRN%n9RO%m9RP%l9RQP91a9<RRg00`nPRCM,:Q%g>RS1XQ7CO1fQ?RTP6P7g00TLRUg00TlRV'@1e67=0UVdAd9<5CcRVb5b6b7W2P5\J^2KP61GB;#213DBRJ1D;IRU972J,?4,1H%AU,3F35502P5O2b4b1W3%86,N;%85RU/DIRJ9085RW%95RX1BXFRY/<F,C<RZ509P8P9%W8P3%W9%96909XA085620556404XA8X;8P5PX1@9XR3PJPZ1<56,C<X@9X:9PUPY1B6FRZX;9RJP5PXP3H03R3PIPF1@9FK02M<U1N;U1F<YRYPEPUPJPXO1P3H01P6C\PY%{7%97,I<%9@/BF/<FRY,z<1F<Y1C<YR3=09Y'J1IY<A093<'J'`%9B/BF/<F,C<P9%8IR3#8,K9%y0,x91K93R35w91K9;R;5E9RY5E9g016ZRX'R1K9I=E9;9E93/RX1RYX=4LM54L54LPNP91v97P5POCuPPPQPQP=P>P>P?1XQB1^9CRC1^90R01a9FRB5t9=r9BRB'P,:Q5]QP9PBg00hYRBPRCM,:Q1PCR,:Q5]QFqPSPQP9PRPBP0CM,:QPS1P0C,:QCOCOPTPVb5b6b7X89X99X2K1<ZFRZ9095,J71IZ<A095<'J'`1I<5A097@[[^89^99^2KP6%91RK/BF/<F,F<P5PKP7P@O5b4bBb1b=b1CpPWP8P7%8@,G1#213D1RWA72W6,?4,1H%A6,3F35502X:8P21o9:RKP9P:PDPAC>R5P9P:PFPGC>%TKR<54KRZ34RV#2RTA7K57RQP9P:PF%A7R0C>=4K<RC56KRS#2RB'1A72W@,?4RR,1H%A@R?,3FR>55WR=9026X02RPP2AY9:5AZ9:5'3RO%2ZRN'1P9P:PDP1C>R1=7K@P9P:PFP?C>=4K<R<56K#2R?,16=02=X02P2PHAY9:1AZ9:1'3R1?56?=02=X02P2%2QR?%2CR:'1111HR1/16=02=X02P213DAR9=727,?4R@%2<9Q16=02=X02P213F0R<AQ1R6=02=X02P211@<R=,1HR1,19RLPPP211H@RP/1<RM,1911R>9QWHR>=026X02P2P111W6902>X021@2LPMP4PHP@P<CSEHA59P<R@P4P9PPP<CSEHA59H=P4P9PHP=CSEHA5OH==02@eP:1_F0E=P?AkDA7E=PB1bQCE=PN1_FGE=PT1j5ZE=A6KVS#21bVSE=%87R7,GA#2=02@e1D7IP6EHb1W3X>8P6O1n0110000020011100X?8W<o"). Qed.

Lemma payload_of_cons : forall (d0 d1 : byte) (rest : list byte),
  payload_of (map bv_unsigned (d0 :: d1 :: rest)) = map bv_unsigned (skipn (Z.to_nat (6 + cfgL d0 d1)) (d0 :: d1 :: rest)).
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h02d0h12d1h21lh34resth41zp;1p;2p;3p;4p;5p;6g005Dj11Tg005ij1CTg006Gj1;Tg006jj17Tg00aUj29Tg008Jj1=Tg008oj1<Tg00>hj25Tg00mbj14Tg00<Aj1:Tg00c2j30Tg00<kj42Tg01P^j33Tg00G8j36Tg00GRj2BTg01Q<j5ATg001<j68Tg00=Gj1>Tg00fPj3?Tg00?Ej1@Tg00WKR0#1#1#1#CR1#;R2%72g00]=R3f2R4f1R5'9R6%73R7%=0#1#<R0f0R8'5#4P2P3%:1R1f3R9A0245502R:C2533P2P3P11994,50#4=32:C2R:36X43P7P2P3P11506#4R0A02589024R6532C2R9A678:X271B79P2P3P1P6C2R:9330P2P3P1P0P6DAE8%>:A?458E8%@:=679eW3X12W0o"). Qed.

Lemma fd_remove_FD : forall argvb n, fd_remove (FD argvb n) (Z_to_bv 64 3) = fds0.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "h05argvbh11np;1p;2g005Dj10Tg005ij13Tg006Gj12Tg006jj11Tg017Fj25Tg00GRj24Tg00WK#0#0#0R0#3#2#1#1g00]=%00#0#0#3#2g01QZ'5#1g01RR'4W1W0o"). Qed.

Lemma list3' : forall (l : list byte), (3 <= length l)%nat -> exists d0 d1 d2 r, l = d0 :: d1 :: d2 :: r.
Proof.
ltac2:(KReplay.run1 (kr_t_D_file4 ()) [] "p'0h01rh12d2h22d1h31Hh42d0h54__p1h62H0h77__arithh84__ffh98__varmaph:5__with;1li001li011bp;1p;2p;3p;4p;6p;<p;7p;8g005Dj1@Tg005ij1TTg006Gj1MTg006jR0j1DTg011Rj1>Tg007Jj25Tg01SnR1j23Tg00c2j31Tg00G8j32Tg01THj20Tg00IMj1ATg008Jj1FTg008oj19Tg00I1R2j2?Tg00GRj26Tg01Abj4=Tg00cmj1RTg00JKj1QTg00Jij1NTg00L7j28Tg00MEj1LTg00elj6KTg00Mgj2ITg00NIj2HTg00O5j3GTg00OTj4JTg01Tbj47Tg01DCl<CTg00LZj4ETg00SDj7OTg00Shj8PTg00X0R3g00]=R4P1g007jR5P2g01U<R6f3R7f2R8f1R9g016;R:g00_DR;f0R<M<Cp=SP4P9g00hYP<CEp=<P9g00ULR=g00UkR>P>g00VKR?P<g00VkFOp=;P7P=P>P>P?P8P9P<GPp=:P3P4P1P5P2P6f5R6f4R2P7P8P9P<M<Cp=BA189<9127p=4g00WKR5#@R1#@#@#T#MR3#DR@%>:RA#>RB#>RC153<'3RDP0P3A139<RE9138RF9137RG92@6X0@,0@X13,03X23,03X43,03^3DP9%A3RD,53,3C13C:%F5#9R:/?;RHPCP:164:RI164;CSP<C=PHp-0RJg00`BRK#ARL%DKRK%R4RM%Q4RN%N4RO184:RP184;'<,;O%L>RQPOP=P>P>P?P8EKR>C:1IO?R?P<P8g00TLR=g00TlRR'61H<8=2=RdAG4;9CJR;b8b9b:W5P9\H^5JP<A2@DGX0@,0@X13,03X23,03X43,03P9O2b7b6W3P0P3A138<RH,53,3Cf7RR=136R==2@GX0@,0@X13,03X23,03X43,03]3P<A139DRS,53,3C13CA%95R5,?:RTPCP:PIPAP51645EBP<C=PTPLPKPMPNPO1845,<P,;OPQP>C:P?P;b8b9b:X5JP9\T^5JP<f8RT=13DRD=2@GX0@,0@X13,03X23,03X43,03P9O2b7b6W3P0P3f6R0=13H,53,3Cf;RH=13==2@GX0@,0@X13,03X23,03X43,03]3P<A136S,53,3C13CB%91R1,?:RSPCP:PIPBP11641EBP<C=PSPLPKPMPNPO1841,<P,;OPQP>C:P?P;b8b9b:X5JP9\S^5JP<f<RJ=13D=2@GX0@,0@X13,03X23,03X43,03P9O2b7b6W3P3f9RDP3P6PED4,53,3CP3P3f>P3f:RCA1306D4=2@GX0@,0@X13,03X23,03X43PCP3P3f=RGP3PDA1362D4A13GF52@X0@,0@X13,03X23P0P3P3PJP3PTA1327D4P3PJP3PTPED452@X0@,0@X13P8P@P3PHP3PRA1378D4P3PHP3PRA137<D452@X0@P9P3PCP3P0A1389D4,6@C7C7C7C7W3X0@X13P9P<O2n10110000020121101100X;@X23P9P<O2n10110000020121101100X;@X43P9P<O2n10110000020121101100P<O1W3W;o"). Qed.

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
  cpsE asegs (RDONE RT OUT_rep ERR_rep XENV LIB argvb fs data)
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
    assert (HBUF1 : bytes_at asegs m1 buf data).
    { apply (bytes_at_agree asegs m m1 _ _ HBUF). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [ul| exact I]. }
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
      lazymatch type of W1 with evt asegs _ ?X =>
        assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
      clear W1.
      rewrite <- s_short_msg.
      apply (cps_realizes asegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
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
        lazymatch type of W1 with evt asegs _ ?X =>
          assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
        clear W1.
        rewrite <- s_over_msg.
        apply (cps_realizes asegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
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
        lazymatch type of W1 with evt asegs _ ?X =>
          assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
        clear W1.
        apply (cps_realizes asegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
        intros cf2 Hc2.
        destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (b0 & ->) & Hc2').
        fold L in Hc2'.

        set (payload := skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in *.
        assert (LPL : Z.of_nat (length payload) = n - 6 - L) by (unfold payload; rewrite length_skipn; lia).
        assert (BPL : bytes_at asegs m1 (buf + 6 + L) payload).
        { pose proof HBUF1 as X. rewrite <- (firstn_skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in X.
          apply bytes_at_app in X. destruct X as [_ X]. rewrite length_firstn in X.
          replace (buf + Z.of_nat (Nat.min (Z.to_nat (6 + L)) (length (d0 :: d1 :: d2 :: rest)))) with (buf + 6 + L) in X by lia. exact X. }
        assert (BC : bytes_at asegs m1 (buf + 2) [d2]).
        { pose proof (bytes_at_nth1 asegs m1 buf (d0 :: d1 :: d2 :: rest) 2 d2 HBUF1 eq_refl) as X. exact X. }
        assert (HPRE : TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap (buf + 2) L (buf + 6 + L) (n - 6 - L) d2 payload c0 c1 c2 c3 c4 c5 c6 c7 m1).
        { split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|]. split; [exact FR1|]. split; [exact ST1|].
          split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [exact LV|].
          split; [exact FRS|]. split; [exact CR|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [intros _; exact BC|].
          split; [exact LR|]. split; [lia|]. split; [lia|]. split; [exact BPL|]. split; [lia|]. split; [lia| exact UTOP]. }

        rewrite (evws_call_chunks_split _ (Z.to_nat calls) ltac:(lia)).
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
           lazymatch type of W3 with evt asegs _ ?X =>
             assert (W3' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W3) end.
           clear W3.
           apply (cps_realizes asegs _ _ _ _ (asta_evt RT AF Σ3 fds0 fs _ _ W3') Hc3).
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
           lazymatch type of W3 with evt asegs _ ?X =>
             assert (W3' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W3) end.
           clear W3.
           apply (cps_realizes asegs _ _ _ _ (asta_evt RT AF Σ3 fds0 fs _ _ W3') Hc3).
           intros cf4 Hc4.
           destruct (ASTA_unpack RT Σ3 _ _ cf4 Hc4) as (ms4 & <- & Hc4').
           exact (ret_tail_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV FRE EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                    Σ3 (so_lines (Z.to_nat calls - 1)) 0 usp buf cap gp3 u0 u1 u2 (Z_to_bv 64 251) w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 e0 e1 e2 e3 e4 e5 e6 e7
                    F3 fc3 m3 FC3 ltac:(lia) ltac:(right; eexists; split; [| reflexivity]; lia)
                    T cf4 Hc4' Hk).
Qed.

End File4.
