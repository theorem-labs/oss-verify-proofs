(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the channel-reader premise; a system call's reads over the larger read-only backing). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/Lib/RzCPS.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 249 of its 538 lines of code are new or changed and 232 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import CatSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RzCPS () := "C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init5Logic6eq_symC46Stdlib5Lists4List8nil_consC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6CatSimBis_prefix_app_monoC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcctEsame_but_materializedc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:mat_stableI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01I47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct:eager_usedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcctKsame_but_materialized_frameC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fdC4ELinuxProcessSemantics?LinuxProcessSem5State4m_ioC4ELinuxProcessSemantics?LinuxProcessSem5State6m_fsysC4ELinuxProcessSemantics?LinuxProcessSem5State6m_procC4ELinuxProcessSemantics?LinuxProcessSem5State5m_limC4ELinuxProcessSemantics?LinuxProcessSem5State6m_timeC4ELinuxProcessSemantics?LinuxProcessSem5State7m_pipesC4ELinuxProcessSemantics?LinuxProcessSem5State7m_stdinI47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedC4ELinuxProcessSemantics?LinuxProcessSem5State5m_tidC4ELinuxProcessSemantics?LinuxProcessSem5State=m_rlimit_coreC4ELinuxProcessSemantics?LinuxProcessSem5State7m_clockI47Corelib4Init5Logic2eq00I4ELinuxProcessSemantics?LinuxProcessSem5State7IoState00I4ELinuxProcessSemantics?LinuxProcessSem5State7FsState00I47Corelib7Numbers7BinNums1Z00I4ELinuxProcessSemantics?LinuxProcessSem5State;InputStream00I4ELinuxProcessSemantics?LinuxProcessSem5State9TimeState00I4ELinuxProcessSemantics?LinuxProcessSem5State9ProcState00I4ELinuxProcessSemantics?LinuxProcessSem5State8LimState00K47Corelib7Numbers7BinNums8positive03I4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00I4ELinuxProcessSemantics?LinuxProcessSem5State7FdState00C4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg?is_prefix_app_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlgCis_prefix_app_splitI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8realizes00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS3cpsI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetI47Corelib4Init5Logic2or00I47Corelib4Init5Logic5False00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS4cpsEI4ELinuxProcessSemantics?LinuxProcessSem5State5event00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg6t_emitK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or02C46Stdlib5Lists4List9app_assocC47Corelib4Init5Logic3iffC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4t_eqC4ELinuxProcessSemantics?LinuxProcessSem3Run9is_prefixc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:t_emit_appC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8t_eq_symK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8realizes03K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlgArealizes_nonemptyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg=t_emit_nil_eqc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS4cps2c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS3ASTC4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS5macctc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS3HIDC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct8restrictc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS2HZI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:AST_conseqc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:cps_conseqc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS7AST_exIC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct7A_bytesC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr04K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes8list_indK46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct4A_wfI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List:Forall_appC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6moduloI46Stdlib5Lists4List6Exists00C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct=page_allowedbC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3lebC47Corelib4Init9Datatypes4andbC46Stdlib5Lists4List7existsbC47Corelib4Init9Datatypes3orbC46Stdlib4Bool4Bool:orb_true_rC46Stdlib5Lists4List;existsb_appC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct3mkHC4ELinuxProcessSemantics?LinuxProcessSem5State9page_baseC4ELinuxProcessSemantics?LinuxProcessSem5State>page_in_rangesC47Corelib4Init9Datatypes4negbC47Corelib4Init9Datatypes9andb_propC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4bool02C46Stdlib4Bool4Bool<orb_true_iffK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS8mkH_monoC46Stdlib4Bool4Bool=orb_false_iffC46Stdlib4Bool4Bool;orb_false_rI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct4MInv00K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct=ranges_from_bC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct>H_off_segmentsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct9mkH_aboveC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcctDH_off_segments_aboveK46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C46Stdlib5Lists4List9incl_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct>lazy_cover_mkHC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct:lazy_coverI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec6msteps00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6CatSim6msteps00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6CatSim6msteps01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec5mstepC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6CatSim6msteps02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec:msteps_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS7HID_offc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS9HID_coverc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS=msteps_CatSimC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct6hcleanC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct:unrestrictc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:macct_sameC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct;munrestrictC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes6option01c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:HID_of_mkHC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct>unrestrict_memC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcctIrestrict_unrestrict_cleanc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS8HID_sameC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanAcctShapeFrz_msteps_restricted_TC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedI46Stdlib5Lists4List5NoDup00C46Stdlib5Lists4List2InK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct4MInv01c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS8revealedc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS7set_memc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS8HID_monoC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct9mrestrictc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:mkH_of_HIDc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS8A_wf_appc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPSCpage_allowedb_app_lc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS;A_bytes_appc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS9ast_widenK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct<ranges_avoidC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct<range_avoidsI47Corelib4Init9Datatypes3nat00C46Stdlib5Lists4List9in_or_appC4ELinuxProcessSemantics?LinuxProcessSem5State>write_accessesC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_writesC47Corelib4Init9Datatypes6lengthc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPSEranges_avoid_cons_invC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcctEwrite_to_mem_restrictC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcctCwrite_to_mem_hiddenC4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPSDranges_avoid_app_invC47Corelib4Init5Logic7and_indI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS6io_effc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS5nretAK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesI4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPSCranges_avoid_writesK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state01K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7set_regC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_regsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8ms_fregsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics9ms_pc_valC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_resvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_fcsrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPSEapply_writes_restrictC4ELinuxProcessSemantics?LinuxProcessSem5State7eff_retC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_unmapsC4ELinuxProcessSemantics?LinuxProcessSem3Run;apply_zerosC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_copiesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5ms_pcc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS7vm_sameC4ELinuxProcessSemantics?LinuxProcessSem5State>vm_backed_mapsC4ELinuxProcessSemantics?LinuxProcessSem5StateAmaps_subtract_allC4ELinuxProcessSemantics?LinuxProcessSem5State:live_bytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct;minv_budgetc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPSBeager_used_vm_sameC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct>MInv_transportC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct7node_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcctGnode_syscall_restrictedC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specI4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS=macct_vm_sameC47Corelib4Init5Logic5proj2C47Corelib4Init5Logic5proj1c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPSCapply_writes_hiddenc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS<nretA_mem_ioc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPSArestrict_nretA_ioC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcctAmaterialized_succC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_effectC4ELinuxProcessSemantics?LinuxProcessSem3Run@advance_past_svc".
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore FOStep.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Definition HID (A : list (Z * Z)) (mo : Model) : word -> bool :=
  fun a => mkH (m_vm_lazy mo) A a || (2^47 <=? bv_unsigned a)%Z.

Definition macct (segtop : Z) (A : list (Z * Z)) (mo : Model) : Prop :=
  A_wf A /\ MInv A mo /\ m_halted mo = None /\ ranges_from_b (m_vm_lazy mo) segtop = true /\ (segtop <= 2^47)%Z
  /\ m_channel_reader mo = true.

Definition HZ (A : list (Z * Z)) (c : config) : Prop :=
  forall a, mkH (m_vm_lazy (cfg_model c)) A a = true ->
    page_in_ranges (page_base a) (vm_noaccess (m_vmmaps (cfg_model c))) = false ->
    ms_mem (cfg_ms c) a = Some (Z_to_bv 8 0).

Definition AST (segtop : Z) (A : list (Z * Z)) (Pm : machine_state -> Prop) (PM : Model -> Prop) (c : config) : Prop :=
  macct segtop A (cfg_model c) /\ Pm (restrict (HID A (cfg_model c)) (cfg_ms c)) /\ PM (cfg_model c) /\ HZ A c.

Definition mat_stable (PM : Model -> Prop) : Prop :=
  forall mo mo', same_but_materialized mo mo' -> PM mo -> PM mo'.

Lemma mat_stable_true : mat_stable (fun _ => True).
Proof.
ltac2:(KReplay.run1 (kr_t_RzCPS ()) [] "h02_Hh13_H0h22moh33mo'p;2p;1p10000p4p70p1000`p4p710R0p8p1001>p4p70R1p1001lp4p710p8P1p1002Hp4p710p8P1P0p8P1p1002ep4p710p8P1p1003Bp4p710p8p1004ep4p7210R1p1005Qp4p7210p8P1P0p8g005nj21Tg007Vj10Tg0091R0f1f0'1g009gR1g00:CW1W0X30W2P1V0#0eo"). Qed.

Lemma mat_stable_and : forall P Q, mat_stable P -> mat_stable Q -> mat_stable (fun mo => P mo /\ Q mo).
Proof. intros P Q HP HQ mo mo' Hs [H1 H2]. split; [eapply HP| eapply HQ]; eassumption. Qed.

Lemma mat_stable_ex : forall {X} (P : X -> Model -> Prop), (forall x, mat_stable (P x)) -> mat_stable (fun mo => exists x, P x mo).
Proof.
ltac2:(KReplay.run1 (kr_t_RzCPS ()) [] "p'0h01xi001xh12moh21Hh32HPh42Hsh52Hxh61Ph71Xh83mo'p;1p;2p;4g007Vj11Tg005nj23Tg00;UR0j20Tg00;oj42Tp200f0R1g0091R2p-0[[f1R3P3P1O1#1]01331f5R4P4P1f3R5O2X04'0P0f6R0P0P1f4R6O2X00f7R7P7P1P6O2X07'0P1f8R6P6P1P0O2f:R8P8P1P7O2X08P3P6P3P7P0P4P1O5C2W5W0P3P1O2n2001000000120100000W2W4X82X12P5P1P3O2X05,05X12#1eW3W6W7o"). Qed.

Lemma mat_stable_pure : forall (phi : Prop), mat_stable (fun _ => phi).
Proof. intros phi mo mo' _ H. exact H. Qed.

Lemma mat_stable_obs : forall (F : list (word * FdEntry) -> Fs.Fs -> VmMaps -> list (word * word) -> Z -> Prop),
  mat_stable (fun mo => F (m_fds mo) (m_fs mo) (m_vmmaps mo) (m_vm_lazy mo) (eager_used mo)).
Proof.
  intros F mo mo' Hs H. pose proof (same_but_materialized_frame mo mo' Hs) as Fr.
  destruct Fr as (_ & Hvm & Hlz & _ & _ & _ & _ & _ & Hfd & _ & _ & Hfs & _ & _ & _ & _ & Heu).
  rewrite Hfd, Hfs, Hvm, Hlz, Heu. exact H.
Qed.

Ltac mat_stable_tac :=
  let mo := fresh "mo" in let mo' := fresh "mo'" in let Hs := fresh "Hs" in let Hp := fresh "Hp" in
  intros mo mo' Hs Hp;
  let Fr := fresh "Fr" in pose proof (same_but_materialized_frame mo mo' Hs) as Fr;
  let Hvm := fresh in let Hlz := fresh in let Hfd := fresh in let Hfs := fresh in
  let Hh := fresh in let Htid := fresh in let Heu := fresh in
  destruct Fr as (_ & Hvm & Hlz & _ & _ & _ & _ & _ & Hfd & _ & _ & Hfs & Hh & Htid & _ & _ & Heu);
  rewrite ?Hvm, ?Hlz, ?Hfd, ?Hfs, ?Hh, ?Htid, ?Heu; exact Hp.

(* the run reads the image's list followed by a tail (the vDSO pair,
   Run.run_segments), and its configurations carry that list's ROM. The body's predicates describe the configuration
   over the image's own list and ROM; `cps` / `cpsE` / `cps2` below speak of what the RUN does from it: for every tail
   that is not executable and not writable, `realizes` over segs ++ tail of the configuration with its ROM field set
   to the run's ROM. *)

(* A machine state with its ROM field replaced. A COPY of TopLevel.set_rom: TopLevel.v
   stands above Lib (it loads the memory images) and cannot be loaded here. *)
Definition set_rom (r : word -> option byte) (ms : machine_state) : machine_state :=
  {| ms_regs := ms_regs ms; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms;
     ms_svc_pending := ms_svc_pending ms; ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms;
     ms_mem := ms_mem ms; ms_rom := r |}.

(* No machine step reads the ROM field. THE THREE LEMMAS OF THIS MODULE ARE COPIES, statement and proof, of the
   ported TopLevel.v's: dec_set_rom l.272-286, fetch_failure_not_ok l.205-209,
   step_set_rom l.288-298. They are restated because TopLevel.v stands above Lib; the decoder's names are imported
   inside this module only. One home for them below Lib is a later cleanup. *)
Module CopiedFromTopLevel.
  Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
         LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.

  Lemma dec_set_rom : forall sg r st w st',
    drop_access_report (decode_exec_accesses sg st w) = MachineOk st' ->
    drop_access_report (decode_exec_accesses sg (set_rom r st) w) = MachineOk (set_rom r st').
  Proof.
    intros sg r st w st'. unfold decode_exec_accesses.
    cbn [set_rom ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_mem ms_rom ms_svc_pending].
    destruct (is_ecall w).
    - cbn [drop_access_report access_value]. intro H. injection H as <-. reflexivity.
    - destruct (decode_any w) as [[i isz]|]; [|destruct (is_defined_illegal w); cbn [drop_access_report]; intro H; discriminate H].
      lazymatch goal with |- context [interp_eff_accesses sg ?t0 ?m0] =>
        destruct (interp_eff_accesses sg t0 m0) as [rep| |] end;
        [| cbn [drop_access_report]; intro H; discriminate H | cbn [drop_access_report]; intro H; discriminate H].
      destruct (access_value _ rep) as [c m']. cbn [drop_access_report access_value].
      intro H. injection H as <-. reflexivity.
  Qed.

  Lemma fetch_failure_not_ok : forall segs m a st, fetch_failure segs m a <> MachineOk st.
  Proof.
    intros segs m a st. unfold fetch_failure. cbv zeta.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
  Qed.

  Lemma step_set_rom : forall sg r st st',
    RiscvSemantics.step sg st = MachineOk st' -> RiscvSemantics.step sg (set_rom r st) = MachineOk (set_rom r st').
  Proof.
    intros sg r st st'. unfold RiscvSemantics.step, step_accesses.
    change (ms_pc (set_rom r st)) with (ms_pc st). change (ms_mem (set_rom r st)) with (ms_mem st).
    destruct (fetch_word sg (ms_pc st)) as [w|]; [apply dec_set_rom|].
    destruct (fetch_word_ov sg (ms_mem st) (ms_pc st)) as [w|]; [apply dec_set_rom|].
    destruct (fetch_tail_any sg (ms_mem st) (ms_pc st)) as [w|]; [apply dec_set_rom|].
    destruct (fetch_failure sg (ms_mem st) (ms_pc st)) eqn:FF; cbn [drop_access_report]; intro H; try discriminate H.
    exfalso. exact (fetch_failure_not_ok _ _ _ _ FF).
  Qed.
End CopiedFromTopLevel.

Lemma msteps_set_rom : forall segs r ms ms',
  CatSim.msteps segs ms ms' -> CatSim.msteps segs (set_rom r ms) (set_rom r ms').
Proof.
  intros segs r ms ms' H. induction H as [ms|ms ms1 ms2 Hsvc Hst _ IH]; [apply mst_refl|].
  eapply mst_step; [exact Hsvc| apply CopiedFromTopLevel.step_set_rom; exact Hst| exact IH].
Qed.

(* The tails the run may append: no executable and no writable segment (the vDSO pair: two `r--` segments). *)
Definition tail_ok (tail : list Segment) : Prop :=
  Forall (fun s => seg_executable s = false) tail /\ Forall (fun s => seg_writable s = false) tail.

Lemma tail_ok_nil : tail_ok [].
Proof. split; constructor. Qed.

(* lps's vDSO pair
   (LinuxProcessSem/Run.v, vdso_segments: two segments, both with seg_perms "r--") has no executable and no
   writable segment. Proved from lps's own definition by unfolding; the meeting points discharge the tail's premise
   of `rz` with it. *)
(* vdso_segments is Global Opaque in the model (for speed): it is opened for this one lemma and closed again, in
   this file only (as TopLevel.v does for vdso_nonexec). *)
Local Transparent vdso_segments.
Lemma tail_ok_vdso : forall kb (sp mbase : word), tail_ok (vdso_segments kb sp mbase).
Proof.
  intros kb sp mbase. unfold tail_ok, vdso_segments. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; split; repeat constructor.
Qed.
Local Opaque vdso_segments.

(* a machine predicate, read at a state whose ROM field has been replaced *)
Definition at_rom (r : word -> option byte) (P : machine_state -> Prop) : machine_state -> Prop :=
  fun ms' => exists ms0, P ms0 /\ ms' = set_rom r ms0.

Lemma set_rom_id : forall ms, set_rom (ms_rom ms) ms = ms.
Proof. intros ms. destruct ms; reflexivity. Qed.

(* FIRST MATCH: what a list's own segments answer, the list with a tail appended answers the same. THE SIX LEMMAS ARE
   COPIES of TopLevel.v's (fs_app_some, mr_app,
   wview_app, mrd_app, bytes_at_app_tail, wr_at_app_tail; in mrd_app's proof
   seg_rom is written qualified), restated here for the rule texts of Lib. They are POSITIVE facts
   (a byte the image's list reads or lets write, the longer list reads or lets write): none needs a premise on the
   tail. *)
Lemma fs_app_some : forall segs tail a n s,
  find_segment segs a n = Some s -> find_segment (segs ++ tail) a n = Some s.
Proof.
  induction segs as [|s0 r IH]; intros tail a n s; [intro H; discriminate H|].
  cbn [find_segment app].
  match goal with |- context [if ?c then _ else _] => destruct c end; [auto| apply IH].
Qed.

Lemma mr_app : forall segs tail a n x,
  memory_read segs a n = Some x -> memory_read (segs ++ tail) a n = Some x.
Proof.
  intros segs tail a n x. unfold memory_read.
  destruct (find_segment segs (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E; [|intro H; discriminate H].
  rewrite (fs_app_some segs tail _ _ _ E). auto.
Qed.

Lemma mrd_app : forall segs tail m a b, Mem.mrd segs m a = Some b -> Mem.mrd (segs ++ tail) m a = Some b.
Proof.
  intros segs tail m a b. unfold Mem.mrd, Common.PropExec.seg_rom. destruct (m a); [auto|].
  destruct (memory_read segs a 1) as [[|b0 l]|] eqn:E; [intro H; discriminate H| |intro H; discriminate H].
  rewrite (mr_app segs tail _ _ _ E). auto.
Qed.

Lemma bytes_at_app_tail : forall segs tail m a bs, Mem.bytes_at segs m a bs -> Mem.bytes_at (segs ++ tail) m a bs.
Proof.
  intros segs tail m a bs (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
  intros i Hi. specialize (H3 i Hi). destruct (nth_error bs i) as [b|] eqn:E.
  - apply mrd_app. exact H3.
  - apply nth_error_None in E. lia.
Qed.

Lemma wview_app : forall segs tail m a b,
  wview segs m a = Some b -> wview (segs ++ tail) m a = Some b.
Proof.
  intros segs tail m a b. unfold wview. destruct (m a); [auto|].
  destruct (find_segment segs (bv_unsigned a) 1) as [s|] eqn:E; [|intro H; discriminate H].
  rewrite (fs_app_some segs tail _ _ _ E). auto.
Qed.

Lemma wr_at_app_tail : forall segs tail m a n, Mem.wr_at segs m a n -> Mem.wr_at (segs ++ tail) m a n.
Proof.
  intros segs tail m a n (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
  intros i Hi Hw. apply (H3 i Hi).
  destruct (wview segs m (Mem.wa (a + i))) as [b|] eqn:E; [|reflexivity].
  rewrite (wview_app segs tail _ _ _ E) in Hw. discriminate Hw.
Qed.

Section RzCPS.
Variable segs : list Segment.
Variable segtop : Z.

(* the configuration as the run carries it over segs ++ tail: its ROM field is that list's ROM *)
Definition run_cfg (tail : list Segment) (c : config) : config :=
  mkCfg (set_rom (Common.PropExec.seg_rom (segs ++ tail)) (cfg_ms c)) (cfg_model c).

(* `realizes` for the run, from a configuration over the image's own list and ROM *)
Definition rz (c : config) (T : TSet) : Prop :=
  forall tail, tail_ok tail -> realizes (segs ++ tail) (run_cfg tail c) T.

Lemma rz_conseq' : forall c T T', rz c T -> t_eq T T' -> rz c T'.
Proof. intros c T T' H Heq tail Ht. exact (rz_conseq (segs ++ tail) _ T T' (H tail Ht) Heq). Qed.

Lemma rz_nonempty : forall c T, rz c T -> T [].
Proof. intros c T H. exact (realizes_nonempty (segs ++ []) _ T (H [] tail_ok_nil)). Qed.

(* The run's fact gives the bare one back for a configuration that carries the image's own ROM (the empty tail).
   The converse does not hold: a fact over the image's list alone says nothing of a run with a tail. *)
Lemma rz_bare : forall c T, rz c T -> ms_rom (cfg_ms c) = Common.PropExec.seg_rom segs -> realizes segs c T.
Proof.
  intros [ms mo] T H Hrom. pose proof (H [] tail_ok_nil) as R. unfold run_cfg in R. cbn [cfg_ms cfg_model] in *.
  rewrite app_nil_r in R. rewrite <- Hrom in R. rewrite set_rom_id in R. exact R.
Qed.

Definition cps (P Q : config -> Prop) : Prop :=
  forall T c, P c -> (forall c', Q c' -> rz c' T) -> rz c T.

Definition cpsE (P : config -> Prop) (evs : list event) (Q : config -> Prop) : Prop :=
  forall T c, P c -> (forall c', Q c' -> rz c' T) -> rz c (t_emit evs T).

Definition cps2 (P Q1 Q2 : config -> Prop) : Prop :=
  forall T1 T2 c, P c -> (forall c', Q1 c' -> rz c' T1) -> (forall c', Q2 c' -> rz c' T2) ->
    rz c (t_alt2 T1 T2).

Lemma cps_refl : forall P, cps P P.
Proof. intros P T c HP Hk. exact (Hk c HP). Qed.

Lemma cps_seq : forall P Q R, cps P Q -> cps Q R -> cps P R.
Proof. intros P Q R H1 H2 T c HP Hk. apply (H1 T c HP). intros c' HQ. exact (H2 T c' HQ Hk). Qed.

Lemma cps_conseq : forall P P' Q Q', cps P Q -> (forall c, P' c -> P c) -> (forall c, Q c -> Q' c) -> cps P' Q'.
Proof. intros P P' Q Q' H HP HQ T c HP' Hk. apply (H T c (HP c HP')). intros c' Hq. exact (Hk c' (HQ c' Hq)). Qed.

Lemma cps_or : forall P1 P2 Q, cps P1 Q -> cps P2 Q -> cps (fun c => P1 c \/ P2 c) Q.
Proof.
  (* written in place of the replay (way D: `cps` speaks of the run's list, and the stored term spells
     `realizes segs`). Written here from this text's own definitions (the step of cps_ex below, for a
     disjunction). *)
  intros P1 P2 Q H1 H2 T c HP Hk. destruct HP as [HP|HP]; [apply (H1 T c HP)| apply (H2 T c HP)]; exact Hk.
Qed.

Lemma cps_ex : forall {X} (P : X -> config -> Prop) Q, (forall x, cps (P x) Q) -> cps (fun c => exists x, P x c) Q.
Proof. intros X P Q H T c [x HP] Hk. exact (H x T c HP Hk). Qed.

Lemma cps_pure : forall P (phi : Prop) Q, (phi -> cps P Q) -> cps (fun c => P c /\ phi) Q.
Proof.
  (* written in place of the replay (way D). Written here from this text's own definitions (the step of cps_ex
     above, for a conjunction with a pure fact). *)
  intros P phi Q H T c HP Hk. destruct HP as [HP Hphi]. apply (H Hphi T c HP). exact Hk.
Qed.

Lemma cps_false : forall Q, cps (fun _ => False) Q.
Proof.
  (* written in place of the replay (way D). Written here from the definition (the premise is False). *)
  intros Q T c HF Hk. destruct HF.
Qed.

Lemma cpsE_conseq : forall P P' evs Q Q', cpsE P evs Q -> (forall c, P' c -> P c) -> (forall c, Q c -> Q' c) -> cpsE P' evs Q'.
Proof.
  (* written in place of the replay (way D). The script of this text's own cps_conseq above (cpsE unfolds to the
     same shape, with `t_emit evs T` in the conclusion). *)
  intros P P' evs Q Q' H HP HQ T c HP' Hk. apply (H T c (HP c HP')). intros c' Hq. exact (Hk c' (HQ c' Hq)).
Qed.

Lemma cps_cpsE : forall P Q R evs, cps P Q -> cpsE Q evs R -> cpsE P evs R.
Proof. intros P Q R evs H1 H2 T c HP Hk. apply (H1 (t_emit evs T) c HP). intros c' HQ. exact (H2 T c' HQ Hk). Qed.

Lemma t_emit_app : forall e1 e2 T, t_eq (t_emit (e1 ++ e2) T) (t_emit e1 (t_emit e2 T)).
Proof.
  intros e1 e2 T tr. unfold t_emit. split.
  - intros [Hp|(tr' & -> & HT)].
    + apply is_prefix_app_split in Hp as [Hp|(b' & -> & Hp)]; [left; exact Hp|].
      right. exists b'. split; [reflexivity| left; exact Hp].
    + right. exists (e2 ++ tr'). split; [symmetry; apply app_assoc|]. right. exists tr'. auto.
  - intros [Hp|(tr' & -> & [Hp|(tr'' & -> & HT)])].
    + left. apply is_prefix_app_r. exact Hp.
    + left. apply is_prefix_app_mono. exact Hp.
    + right. exists tr''. split; [apply app_assoc| exact HT].
Qed.

Lemma cpsE_seq : forall P Q R e1 e2, cpsE P e1 Q -> cpsE Q e2 R -> cpsE P (e1 ++ e2) R.
Proof.
  intros P Q R e1 e2 H1 H2 T c HP Hk. eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
  apply (H1 (t_emit e2 T) c HP). intros c' HQ. exact (H2 T c' HQ Hk).
Qed.

Lemma cpsE_nil : forall P Q, cps P Q -> cpsE P [] Q.
Proof.
  intros P Q H T c HP Hk. pose proof (H T c HP Hk) as R.
  eapply rz_conseq'; [exact R|]. apply t_eq_sym. apply t_emit_nil_eq. eapply rz_nonempty. exact R.
Qed.

Lemma cpsE_cps : forall P Q R evs, cpsE P evs Q -> cps Q R -> cpsE P evs R.
Proof.
  (* written in place of the replay (way D). The script of this text's own cps_seq above (cpsE unfolds to the same
     shape). *)
  intros P Q R evs H1 H2 T c HP Hk. apply (H1 T c HP). intros c' HQ. exact (H2 T c' HQ Hk).
Qed.

Lemma cps2_cps : forall P Q1 Q2 R1 R2, cps2 P Q1 Q2 -> cps Q1 R1 -> cps Q2 R2 -> cps2 P R1 R2.
Proof.
  (* written in place of the replay (way D). Written here from this text's own definitions (the step of cps_seq
     above, once per continuation). *)
  intros P Q1 Q2 R1 R2 H H1 H2 T1 T2 c HP Hk1 Hk2.
  apply (H T1 T2 c HP); intros c' HQ; [exact (H1 T1 c' HQ Hk1)| exact (H2 T2 c' HQ Hk2)].
Qed.

Lemma cps_realizes : forall P Q T c, cps P Q -> P c -> (forall c', Q c' -> rz c' T) -> rz c T.
Proof. intros P Q T c H HP Hk. exact (H T c HP Hk). Qed.

Lemma AST_conseq : forall A Pm Pm' PM PM' c,
  AST segtop A Pm PM c -> (forall ms, Pm ms -> Pm' ms) -> (forall mo, PM mo -> PM' mo) -> AST segtop A Pm' PM' c.
Proof. intros A Pm Pm' PM PM' c (H1 & H2 & H3 & H4) HP HQ. split; [exact H1|]. split; [auto|]. split; [auto| exact H4]. Qed.

Lemma cps_AST_conseq : forall A Pm PM Pm' PM' Q,
  cps (AST segtop A Pm PM) Q -> (forall ms, Pm' ms -> Pm ms) -> (forall mo, PM' mo -> PM mo) -> cps (AST segtop A Pm' PM') Q.
Proof.
ltac2:(KReplay.run1 (kr_t_RzCPS ()) ["RzCPS"] "h01ch11xh21Ah31Hh42H0h52HPh62HQh72Hch82PMh93PM'h:2Pmh;3Pm'h<1Qh=2moh>2msp;2p;1p;4p;5p;9p;7g00=oj26Tg00>Oj15Tg014Ej40j54Tg00^lj21Tg01=al92Tg01?<j73Tg00R>R0/60#5g01<ZR0p-0R1[g0091R2P1[P1^10P1^12g00`@R3P1[p,6segtopR1f5R4f4R5f3R6C0f0R7'1P5P7O1R8f7R9f1R:O1[R;^>0P;^=2P1f8R2P9f6R;C0P1P2P4P5C0P6P6f2R5P1f9R1P;P4P7D4f:P9P1P;P2P:P7P6P5M92W7X03P7X48X03F3W6W5W3W<W9W;W8W:W2o"). Qed.

Lemma AST_exI : forall {X} A (Pm : X -> machine_state -> Prop) PM c,
  AST segtop A (fun ms => exists x, Pm x ms) PM c -> exists x, AST segtop A (Pm x) PM c.
Proof. intros X A Pm PM c (H1 & [x H2] & H3 & H4). exists x. split; [exact H1|]. auto. Qed.

Lemma cps_AST_ex : forall {X} A (Pm : X -> machine_state -> Prop) PM Q,
  (forall x, cps (AST segtop A (Pm x) PM) Q) -> cps (AST segtop A (fun ms => exists x, Pm x ms) PM) Q.
Proof.
  (* written in place of the replay (way D). Written here from this text's own lemmas: cps_ex over the family,
     then cps_conseq with AST_exI on the premise side. *)
  intros X A Pm PM Q H.
  refine (cps_conseq (fun c => exists x, AST segtop A (Pm x) PM c) _ Q Q (cps_ex (fun x => AST segtop A (Pm x) PM) Q H) _ _).
  - intros c Hc. exact (AST_exI A Pm PM c Hc).
  - intros c Hq. exact Hq.
Qed.

Lemma cps_AST_pure : forall A Pm PM (phi : Prop) Q,
  (phi -> cps (AST segtop A Pm PM) Q) -> cps (AST segtop A (fun ms => Pm ms /\ phi) PM) Q.
Proof.
  (* written in place of the replay (way D). Written here from this text's own lemmas: cps_pure, then cps_conseq
     with the pure fact taken out of the AST's machine predicate. *)
  intros A Pm PM phi Q H.
  refine (cps_conseq (fun c => AST segtop A Pm PM c /\ phi) _ Q Q (cps_pure (AST segtop A Pm PM) phi Q H) _ _).
  - intros c (H1 & [H2 Hphi] & H3 & H4). split; [|exact Hphi]. split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact H4].
  - intros c Hq. exact Hq.
Qed.

End RzCPS.

Definition set_mem (ms : machine_state) (m : word -> option byte) : machine_state :=
  {| ms_regs := ms_regs ms; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms;
     ms_svc_pending := ms_svc_pending ms; ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms;
     ms_mem := m; ms_rom := ms_rom ms |}.

Definition revealed (A A' : list (Z * Z)) (mo : Model) (ms0 ms : machine_state) : Prop :=
  ms = set_mem ms0 (ms_mem ms) /\
  (forall a, HID A mo a = false -> ms_mem ms a = ms_mem ms0 a) /\
  (forall a, HID A mo a = true -> HID A' mo a = false ->
     page_in_ranges (page_base a) (vm_noaccess (m_vmmaps mo)) = false -> ms_mem ms a = Some (Z_to_bv 8 0)).

Lemma A_bytes_app : forall X A, A_bytes (X ++ A) = (A_bytes X + A_bytes A)%Z.
Proof. induction X as [|iv X IH]; intros A; cbn [app A_bytes]; [lia|]. rewrite IH. lia. Qed.

Lemma A_wf_app : forall X A, A_wf X -> A_wf A -> A_wf (X ++ A).
Proof. intros X A HX HA. unfold A_wf in *. apply Forall_app. auto. Qed.

Lemma page_allowedb_app_l : forall X A p, page_allowedb A p = true -> page_allowedb (X ++ A) p = true.
Proof. intros X A p H. unfold page_allowedb in *. rewrite existsb_app, H. apply orb_true_r. Qed.

Lemma page_allowedb_app_r : forall X A p, page_allowedb X p = true -> page_allowedb (X ++ A) p = true.
Proof. intros X A p H. unfold page_allowedb in *. rewrite existsb_app, H. reflexivity. Qed.

Lemma mkH_mono : forall L A A' a, (forall p, page_allowedb A p = true -> page_allowedb A' p = true) ->
  mkH L A' a = true -> mkH L A a = true.
Proof.
  intros L A A' a HAA' H. unfold mkH in *. apply andb_prop in H as [H1 H2]. rewrite H1. cbn.
  destruct (page_allowedb A (page_base a)) eqn:E; [|reflexivity]. rewrite (HAA' _ E) in H2. discriminate.
Qed.

Lemma HID_mono : forall A A' mo a, (forall p, page_allowedb A p = true -> page_allowedb A' p = true) ->
  HID A' mo a = true -> HID A mo a = true.
Proof.
  intros A A' mo a HAA' H. unfold HID in *. apply orb_true_iff in H as [H|H]; apply orb_true_iff; [left| right; exact H].
  exact (mkH_mono _ A A' a HAA' H).
Qed.

Lemma HID_of_mkH : forall A mo a, mkH (m_vm_lazy mo) A a = true -> HID A mo a = true.
Proof. intros A mo a H. unfold HID. rewrite H. reflexivity. Qed.

Lemma mkH_of_HID : forall A A' mo a, HID A mo a = true -> HID A' mo a = false -> mkH (m_vm_lazy mo) A a = true.
Proof.
  intros A A' mo a H H'. unfold HID in *. apply orb_false_iff in H' as [_ H2]. rewrite H2, orb_false_r in H. exact H.
Qed.

Lemma HID_same : forall A mo mo', same_but_materialized mo mo' -> HID A mo' = HID A mo.
Proof.
  intros A mo mo' Hs. unfold HID. pose proof (same_but_materialized_frame mo mo' Hs) as Fr.
  destruct Fr as (_ & _ & Hlz & _). rewrite Hlz. reflexivity.
Qed.

Lemma macct_same : forall segtop A mo mo', same_but_materialized mo mo' -> MInv A mo' -> macct segtop A mo -> macct segtop A mo'.
Proof.
  intros segtop A mo mo' Hs Hinv (H1 & _ & H3 & H4 & H5 & H6). pose proof (same_but_materialized_frame mo mo' Hs) as Fr.
  destruct Fr as (_ & _ & Hlz & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hh & _). split; [exact H1|]. split; [exact Hinv|].
  rewrite Hlz, Hh. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
  unfold same_but_materialized in Hs. rewrite Hs. exact H6.
Qed.

Section Bridges.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Lemma HID_off : forall A mo, macct segtop A mo -> H_off_segments segs (HID A mo).
Proof.
  intros A mo (_ & _ & _ & Hr & Ht & _). apply (H_off_segments_above segs (HID A mo) segtop Hsegs).
  intros a Ha. unfold HID in Ha. apply orb_true_iff in Ha as [Ha|Ha].
  - exact (mkH_above (m_vm_lazy mo) A segtop a Hr Ha).
  - apply Z.leb_le in Ha. lia.
Qed.

Lemma HID_cover : forall A mo, lazy_cover (HID A mo) (m_vm_lazy mo) A.
Proof.
  intros A mo w Hl Hw. unfold HID in Hw. apply orb_false_iff in Hw as [Hw _].
  exact (lazy_cover_mkH (m_vm_lazy mo) A (m_vm_lazy mo) (incl_refl _) w Hl Hw).
Qed.

Lemma msteps_CatSim : forall ms ms', Exec.msteps segs ms ms' -> CatSim.msteps segs ms ms'.
Proof.
  induction 1 as [ms|ms ms1 ms2 [Hsvc Hst] _ IH]; [apply mst_refl|]. eapply mst_step; [exact Hsvc| exact Hst| exact IH].
Qed.

Lemma ast_evt : forall A Pm PM Q, mat_stable PM ->
  (forall ms, Pm ms -> evt segs Q ms) -> cps segs (AST segtop A Pm PM) (AST segtop A Q PM).
Proof.
  (* WAY D: the body's facts are over the image's list and ROM (`evt segs Q ms`); the run steps the same state at
     the run's ROM (no machine step reads the ROM field: msteps_set_rom) over segs ++ tail (the A1 pair's
     rz_msteps_restricted_T at this tail: it is not executable). *)
  intros A Pm PM Q HPM HQ T [ms mo] (Hmc & HPm & HPMmo & HZ0) Hk tail Htail. cbn [cfg_ms cfg_model] in *.
  destruct (HQ _ HPm) as (msr' & Hms & HQ').
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  set (r := Common.PropExec.seg_rom (segs ++ tail)).
  unfold run_cfg. cbn [cfg_ms cfg_model]. fold r.
  apply (rz_msteps_restricted_T segs (HID A mo) (HID_off A mo Hmc) Hwx tail (proj1 Htail) A
           (set_rom r ms) (set_rom r msr') mo T (HID_cover A mo) HAwf HMInv Hh).
  { change (restrict (HID A mo) (set_rom r ms)) with (set_rom r (restrict (HID A mo) ms)).
    apply msteps_set_rom. exact (msteps_CatSim _ _ Hms). }
  intros mo' HMInv' Hsame Hcl0.
  assert (Hcl : hclean (HID A mo) msr') by exact Hcl0.
  change (mkCfg (unrestrict (HID A mo) (ms_mem (set_rom r ms)) (set_rom r msr')) mo')
    with (run_cfg segs tail (mkCfg (unrestrict (HID A mo) (ms_mem ms) msr') mo')).
  refine (Hk (mkCfg (unrestrict (HID A mo) (ms_mem ms) msr') mo') _ tail Htail).
  pose proof (same_but_materialized_frame mo mo' Hsame) as Fr.
  destruct Fr as (_ & Hvm & Hlz & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  split; [exact (macct_same segtop A mo mo' Hsame HMInv' Hmc)|]. cbn [cfg_ms cfg_model].
  rewrite (HID_same A mo mo' Hsame), (restrict_unrestrict_clean _ _ _ Hcl).
  split; [exact HQ'|]. split; [exact (HPM _ _ Hsame HPMmo)|].
  intros a Ha Hna. cbn [cfg_ms cfg_model] in *. rewrite Hlz in Ha. rewrite Hvm in Hna.
  rewrite unrestrict_mem. unfold munrestrict. rewrite (HID_of_mkH A mo a Ha). exact (HZ0 a Ha Hna).
Qed.

Lemma ast_widen : forall A A' Pm PM,
  (A_wf A -> A_wf A') -> (forall p, page_allowedb A p = true -> page_allowedb A' p = true) ->
  (forall mo, PM mo -> (eager_used mo + A_bytes A' <= vm_limit (m_vmmaps mo))%Z) ->
  cps segs (AST segtop A Pm PM) (AST segtop A' (fun ms => exists ms0 mo, PM mo /\ Pm ms0 /\ revealed A A' mo ms0 ms) PM).
Proof.
  intros A A' Pm PM HA' Hsub Hbud T [ms mo] (Hmc & HPm & HPMmo & HZ0) Hk. cbn [cfg_ms cfg_model] in *. apply Hk.
  pose proof Hmc as (HAwf & [M1 M2 M3 M4 M5] & Hh & Hr & Ht & Hrd).
  split.
  { split; [exact (HA' HAwf)|]. split; [|split; [assumption| split; [assumption| split; assumption]]].
    constructor; [exact M1| exact M2| intros p Hp; apply Hsub; exact (M3 p Hp)| exact M4| exact (Hbud mo HPMmo)]. }
  cbn [cfg_ms cfg_model]. split; [|split; [exact HPMmo|]].
  - exists (restrict (HID A mo) ms), mo. split; [exact HPMmo|]. split; [exact HPm|]. split; [reflexivity|]. split.
    + intros a Ha. cbn. unfold mrestrict. rewrite Ha.
      destruct (HID A' mo a) eqn:E; [|reflexivity]. rewrite (HID_mono A A' mo a Hsub E) in Ha. discriminate.
    + intros a Ha Ha' Hna. cbn. unfold mrestrict. rewrite Ha'. exact (HZ0 a (mkH_of_HID A A' mo a Ha Ha') Hna).
  - intros a Ha Hna. exact (HZ0 a (mkH_mono _ A A' a Hsub Ha) Hna).
Qed.

Lemma ast_allow : forall A X Pm PM,
  A_wf X ->
  (forall mo, PM mo -> (eager_used mo + A_bytes X + A_bytes A <= vm_limit (m_vmmaps mo))%Z) ->
  cps segs (AST segtop A Pm PM) (AST segtop (X ++ A) (fun ms => exists ms0 mo, PM mo /\ Pm ms0 /\ revealed A (X ++ A) mo ms0 ms) PM).
Proof.
ltac2:(KReplay.run1 (kr_t_RzCPS ()) ["Bridges"] "h02Hbh14__x1h24__x2h34__x3h44__x4h52moh61Ah71Hh82HAh92HXh:2PMh;2Pmh<1Xh=7__arithh>4__ffh?8__varmaph@5__withA1xhB1zp;2p;1p;3p;4p;8p;6p;7g00=oj2STg00>Oj1?Tg01T1j1:Tg00BEj15Tg01Aoj11Tg01CIj20Tg00@Vj16Tg02^Jj17Tg01VHj22Tg002ej3<Tg02iNj4CTg02jgj2ATg00oLj1@Tg01Cfj2>Tg01KWj1RTg01L5j4=Tg01DDj1QTg01Dbj1PTg01EMj24Tg00<Ij1;Tg01FSj33Tg01M6j1ITg01G6j48Tg01hIj1FTg024Xj8ETg01Gaj2GTg00gAj2HTg01HCj2DTg00P4j3JTg01Hoj3KTg01INj4BTg02lKj2LTg000`j6MTg02mgj7NTg01N]j7OTf1R0g01OAR1g01O`R2P2g01P@R3f0R4g01P`FOp=9g00R>R5/S5R6#?R7g01<Zp-0R8[g0091R9P8]Af2R8#:P8P4O1%50R:f5R;#1'0f6R<#1R='0%60#7R>'2[^59P;f4R?=<6;f3R@P8%:;P;P<P8P4CCW81A?;P@P4O1P5f7R;#1RA,0=%58/04%68#7'2XB5P8P0P4O210:=/0A/2>g01Q@R>#@%?>P5P51>5?P8%R5C=P01>5@C=%Q5%P5R>P1P2P2P3P5g00VER1,45RA%;1R=,45R:535%I1,45R1535g025<RB%;=,45R=C8,9>%F2P5A35:1935APBP=C8,9>GE1G>3P4P8g01S1R>g01SQR3'H1D48=J>3dg01RS=K50CBb>b?b@X15X25X35X451040/08/2@108@,00/2?[^15^25^35^45P4%6@#7f9#1f8#1%5@P0O5b=b0A<6<;#11L<;EMW7X59FNW0W9W:W;X<7W6o"). Qed.

End Bridges.

Definition nretA (ms : machine_state) (eff : SyscallEffect) : machine_state := advance_past_svc (apply_effect ms eff).

Definition io_eff (eff : SyscallEffect) : Prop := eff_zeros eff = [] /\ eff_unmaps eff = [] /\ eff_copies eff = [].

Lemma ranges_avoid_cons_inv : forall H a n l, ranges_avoid H ((a, n) :: l) -> range_avoids H a n /\ ranges_avoid H l.
Proof. intros H a n l Hav. split; [apply Hav; left; reflexivity| intros a' n' Hin; apply Hav; right; exact Hin]. Qed.

Lemma ranges_avoid_app_inv : forall H l1 l2, ranges_avoid H (l1 ++ l2) -> ranges_avoid H l1 /\ ranges_avoid H l2.
Proof. intros H l1 l2 Hav. split; intros a n Hin; apply Hav; apply in_or_app; auto. Qed.

Lemma apply_writes_restrict : forall H ws m,
  ranges_avoid H (write_accesses ws) -> apply_writes (mrestrict H m) ws = mrestrict H (apply_writes m ws).
Proof.
  intros H. induction ws as [|[a bs] ws IH]; intros m Hav; [reflexivity|].
  cbn [apply_writes write_accesses] in *. apply ranges_avoid_cons_inv in Hav as [Ha Hr].
  rewrite (write_to_mem_restrict H bs m a Ha). apply IH. exact Hr.
Qed.

Lemma apply_writes_hidden : forall H ws m x,
  ranges_avoid H (write_accesses ws) -> H x = true -> apply_writes m ws x = m x.
Proof.
  intros H. induction ws as [|[a bs] ws IH]; intros m x Hav Hx; [reflexivity|].
  cbn [apply_writes write_accesses] in *. apply ranges_avoid_cons_inv in Hav as [Ha Hr].
  rewrite (IH _ x Hr Hx). exact (write_to_mem_hidden H bs m a x Ha Hx).
Qed.

Lemma ranges_avoid_writes : forall H eff, ranges_avoid H (syscall_effect_accesses eff) -> ranges_avoid H (write_accesses (eff_writes eff)).
Proof. intros H eff Hav. unfold syscall_effect_accesses in Hav. apply ranges_avoid_app_inv in Hav. tauto. Qed.

Lemma nretA_mem_io : forall ms eff, io_eff eff -> ms_mem (nretA ms eff) = apply_writes (ms_mem ms) (eff_writes eff).
Proof. intros ms [r ws zs us cs ci] (Hz & Hu & Hc). cbn in Hz, Hu, Hc. subst. reflexivity. Qed.

Lemma restrict_nretA_io : forall H ms eff, io_eff eff -> ranges_avoid H (syscall_effect_accesses eff) ->
  restrict H (nretA ms eff) = nretA (restrict H ms) eff.
Proof.
  intros H ms eff Hio Hav. pose proof (ranges_avoid_writes H eff Hav) as Hw.
  destruct ms, eff as [r ws zs us cs ci]. destruct Hio as (Hz & Hu & Hc). cbn in Hz, Hu, Hc. subst.
  unfold restrict, nretA, advance_past_svc, apply_effect. cbn. f_equal.
  symmetry. apply apply_writes_restrict. exact Hw.
Qed.

Definition vm_same (mo mo' : Model) : Prop :=
  m_vmmaps mo' = m_vmmaps mo /\ m_vm_lazy mo' = m_vm_lazy mo /\ m_vm_materialized mo' = m_vm_materialized mo
  /\ m_halted mo' = m_halted mo /\ m_channel_reader mo' = m_channel_reader mo.

Lemma eager_used_vm_same : forall mo mo', vm_same mo mo' -> eager_used mo' = eager_used mo.
Proof. intros mo mo' (H1 & H2 & _). unfold eager_used. rewrite H1, H2. reflexivity. Qed.

Lemma macct_vm_same : forall segtop A mo mo', vm_same mo mo' -> macct segtop A mo -> macct segtop A mo'.
Proof.
  intros segtop A mo mo' Hv (H1 & H2 & H3 & H4 & H5 & H6). pose proof Hv as (Hvm & Hlz & Hmt & Hh & Hrd).
  split; [exact H1|]. split; [|rewrite Hlz, Hh, Hrd; auto].
  apply (MInv_transport A mo mo' H2 Hmt Hlz). rewrite (eager_used_vm_same mo mo' Hv), Hvm. apply H2.
Qed.

(* A syscall with one possible outcome has no spurious refusal: a refusal is spurious only beside an
   answer that is not one. *)
Lemma unique_not_spurious : forall cfg i m eff m0 evs0,
  (forall r, syscall_spec i m r <-> r = Ok eff m0 evs0) ->
  ~ spurious_refusal_cfg cfg i m eff.
Proof.
  intros cfg i m eff m0 evs0 Hchar (_ & Hr & (eff' & m' & evs' & Hs & Hn)).
  apply Hchar in Hs. injection Hs as -> _ _. congruence.
Qed.

Section IONode.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Theorem ast_node_core : forall A Pm PM (I : Type) (evs : I -> list event)
    (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop) ms mo x8
    (eff : I -> SyscallEffect) (mdl : I -> Model),
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall i, syscall_spec (sys_input segs ms x8) mo (Ok (eff i) (mdl i) (evs i))) ->
  (forall r, syscall_spec (sys_input segs ms x8) mo r -> exists i, r = Ok (eff i) (mdl i) (evs i)) ->
  (forall i, vm_same mo (mdl i)) ->
  (forall i, io_eff (eff i)) ->
  (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i))) ->
  (forall i, K i (nretA (restrict (HID A mo) ms) (eff i))) ->
  (forall i, KM i (mdl i)) ->
  (forall i, mat_stable (KM i)) ->
  (forall i, ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo (eff i)) ->
  exists nx : I -> config, node_ok segs (mkCfg ms mo) I evs nx /\ (forall i, AST segtop A (K i) (KM i) (nx i)).
Proof.
  intros A Pm PM I evs K KM ms mo x8 eff mdl Hc Hsvc Hsound Hcompl Hvm Hio Hav HK HKM Hms Hns.
  destruct Hc as (Hmc & HPm & HPMmo & HZ0). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  set (H := HID A mo) in *.
  assert (Hcov : forall i, lazy_cover H (m_vm_lazy (mdl i)) A).
  { intros i. destruct (Hvm i) as (_ & Hlz & _). rewrite Hlz. apply HID_cover. }
  assert (Hinv : forall i, MInv A (mdl i)) by (intros i; exact (proj1 (proj2 (macct_vm_same segtop A mo (mdl i) (Hvm i) Hmc)))).
  assert (Hnh : forall i, m_halted (mdl i) = None) by (intros i; destruct (Hvm i) as (_ & _ & _ & -> & _); exact Hh).
  destruct (node_syscall_restricted segs H A ms mo x8 I eff mdl evs HAwf Hh Hsvc Hsound Hcompl Hnh Hcov Hinv Hav Hns)
    as [Hpost Hnode].
  eexists. split; [exact Hnode|].
  intros i. destruct (Hpost i) as [HMInv' Hsame].
  set (mo' := materialized_succ (mdl i) (syscall_effect_accesses (eff i))) in *.
  assert (Hmc' : macct segtop A mo') by (apply (macct_same segtop A (mdl i) mo' Hsame HMInv'); apply (macct_vm_same segtop A mo); [exact (Hvm i)| exact Hmc]).
  assert (HH' : HID A mo' = H).
  { rewrite (HID_same A (mdl i) mo' Hsame). unfold HID, H. destruct (Hvm i) as (_ & -> & _). reflexivity. }
  split; [exact Hmc'|]. cbn [cfg_ms cfg_model]. rewrite HH'.
  change (advance_past_svc (apply_effect ms (eff i))) with (nretA ms (eff i)).
  rewrite (restrict_nretA_io H ms (eff i) (Hio i) (Hav i)).
  split; [exact (HK i)|]. split; [exact (Hms i _ _ Hsame (HKM i))|].
  intros a Ha Hna. cbn [cfg_ms cfg_model] in *.
  pose proof (same_but_materialized_frame (mdl i) mo' Hsame) as Fr. destruct Fr as (_ & Hvm' & Hlz' & _).
  rewrite Hvm' in Hna. destruct (Hvm i) as (Hvmi & Hlzi & _). rewrite Hvmi in Hna. rewrite Hlz', Hlzi in Ha.
  rewrite nretA_mem_io by exact (Hio i).
  rewrite (apply_writes_hidden H _ _ a (ranges_avoid_writes H _ (Hav i)) (HID_of_mkH A mo a Ha)).
  exact (HZ0 a Ha Hna).
Qed.

End IONode.

Section IONodeRun.
Variable segs : list Segment.
Variable segtop : Z.

(* ---- WAY D: THE NODE RULE AT THE RUN's INPUT ----
   ast_node_core above is generic in the list and in the machine predicates, so it is used at the run's own list
   segs ++ tail and at the state with its ROM field set to that list's ROM (the predicates read through at_rom).
   THE PREMISE ON THE SYSTEM CALL IS AT THE RUN's INPUT: for every admissible tail the caller gives the call's
   outcomes at `sys_input (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) x8` (sound, complete, no spurious
   refusal). That input differs from the bare one only in its read view, only at the tail's readable bytes the
   overlay does not hold; a rule discharges it from positive facts over segs (bytes_at / wr_at), which lift by
   first match (bytes_at_app_tail, wr_at_app_tail above). *)

Lemma nretA_set_rom : forall r ms eff, nretA (set_rom r ms) eff = set_rom r (nretA ms eff).
Proof. intros r ms eff. destruct ms, eff; reflexivity. Qed.

Lemma AST_at_rom : forall A Pm PM r ms mo,
  AST segtop A Pm PM (mkCfg ms mo) -> AST segtop A (at_rom r Pm) PM (mkCfg (set_rom r ms) mo).
Proof.
  intros A Pm PM r ms mo (Hmc & HPm & HPM & HZ0). cbn [cfg_ms cfg_model] in *.
  split; [exact Hmc|]. split; [exists (restrict (HID A mo) ms); split; [exact HPm| reflexivity]|].
  split; [exact HPM| exact HZ0].
Qed.

Lemma AST_of_at_rom : forall A K KM r c,
  AST segtop A (at_rom r K) KM c ->
  exists c', AST segtop A K KM c' /\ c = mkCfg (set_rom r (cfg_ms c')) (cfg_model c').
Proof.
  intros A K KM r [ms mo] (Hmc & (ms0 & HK & Heq) & HKM & HZ0). cbn [cfg_ms cfg_model] in *.
  assert (Hrom : ms_rom ms = r).
  { change (ms_rom ms) with (ms_rom (restrict (HID A mo) ms)). rewrite Heq. reflexivity. }
  exists (mkCfg (set_rom (ms_rom ms0) ms) mo). cbn [cfg_ms cfg_model]. split.
  - split; [exact Hmc|]. cbn [cfg_ms cfg_model]. split; [|split; [exact HKM| exact HZ0]].
    change (restrict (HID A mo) (set_rom (ms_rom ms0) ms)) with (set_rom (ms_rom ms0) (restrict (HID A mo) ms)).
    rewrite Heq. change (set_rom (ms_rom ms0) (set_rom r ms0)) with (set_rom (ms_rom ms0) ms0).
    rewrite set_rom_id. exact HK.
  - change (set_rom r (set_rom (ms_rom ms0) ms)) with (set_rom r ms). rewrite <- Hrom. rewrite set_rom_id. reflexivity.
Qed.

Theorem ast_node_rz : forall A Pm PM (I : Type) (i0 : I) (evs : I -> list event)
    (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop) ms mo x8 (T : I -> TSet),
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall tail, tail_ok tail ->
     exists (eff : I -> SyscallEffect) (mdl : I -> Model),
       (forall j, syscall_spec (sys_input (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) x8) mo
                    (Ok (eff j) (mdl j) (evs j))) /\
       (forall r, syscall_spec (sys_input (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) x8) mo r ->
                  exists j, r = Ok (eff j) (mdl j) (evs j)) /\
       (forall j, ~ spurious_refusal_cfg alloc_forced_cfg
                      (sys_input (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) x8) mo (eff j)) /\
       (forall j, vm_same mo (mdl j)) /\
       (forall j, io_eff (eff j)) /\
       (forall j, ranges_avoid (HID A mo) (syscall_effect_accesses (eff j))) /\
       (forall j, K j (nretA (restrict (HID A mo) ms) (eff j))) /\
       (forall j, KM j (mdl j))) ->
  (forall j, mat_stable (KM j)) ->
  (forall j c', AST segtop A (K j) (KM j) c' -> rz segs c' (T j)) ->
  rz segs (mkCfg ms mo) (t_alt (fun j => t_emit (evs j) (T j))).
Proof.
  intros A Pm PM I i0 evs K KM ms mo x8 T Hc Hsvc Hsys Hms Hk tail Htail.
  destruct (Hsys tail Htail) as (eff & mdl & Hsound & Hcompl & Hns & Hvm & Hio & Hav & HK & HKM).
  set (r := Common.PropExec.seg_rom (segs ++ tail)) in *.
  destruct (ast_node_core (segs ++ tail) segtop A (at_rom r Pm) PM I evs (fun j => at_rom r (K j)) KM (set_rom r ms) mo x8
              eff mdl (AST_at_rom A Pm PM r ms mo Hc) Hsvc Hsound Hcompl Hvm Hio Hav) as (nx & Hnd & Hnx).
  - intros j. exists (nretA (restrict (HID A mo) ms) (eff j)). split; [exact (HK j)|].
    change (restrict (HID A mo) (set_rom r ms)) with (set_rom r (restrict (HID A mo) ms)). apply nretA_set_rom.
  - exact HKM.
  - exact Hms.
  - exact Hns.
  - unfold run_cfg. cbn [cfg_ms cfg_model]. fold r.
    apply (rz_node (segs ++ tail) _ I evs nx T i0 Hnd).
    intros j. destruct (AST_of_at_rom A (K j) (KM j) r (nx j) (Hnx j)) as (c' & Hc' & Heq). rewrite Heq.
    exact (Hk j c' Hc' tail Htail).
Qed.

End IONodeRun.
