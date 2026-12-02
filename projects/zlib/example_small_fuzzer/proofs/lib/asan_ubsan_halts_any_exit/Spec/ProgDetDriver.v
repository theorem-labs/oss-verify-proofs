(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Driver Prog Canon ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ProgDetIface ProgDetLogic ProgDetNodes ProgDetMalloc ProgDetStdio ProgDetTarget.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ProgDetDriver () := "C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_transC35stdpp7tactics<f_equal_helpC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List9app_nil_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufC46Stdlib5Lists4List8map_consC4ELinuxProcessSemantics?LinuxProcessSem5StateAfirstn_min_lengthI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01K46Stdlib7Strings5Ascii5ascii01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Prelim3strK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02K47Corelib4Init9Datatypes4list02K46Stdlib7Strings6String6string02I47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C46Stdlib5Lists4List9app_nil_lC46Stdlib5Lists4List6concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio<pieces_usageC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon9msg_usageI47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4bool01K46Stdlib7Strings6String6string01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5StdioBpieces_cannot_openC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon?msg_cannot_openC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5StdioApieces_read_errorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon>msg_read_errorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic6mspecEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic;mspecE_bindC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4aptrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad1MI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver7IOStyle00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver>read_loop_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad5mbindC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetStdio@stderr_fprintf_EC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetNodes:msysE_nodeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Malloc4optrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver6s_diagI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver9rd_result00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad4mretC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad5mloopC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic:mspecE_retC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic:mspecE_seqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic:mspecE_preC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic;mspecE_pureC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic@mspecE_pointwiseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic;mspecE_loopC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog4bptrc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver:diag_shortK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8diag_msg01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio>stderr_fprintfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Prelim7zlengthC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriverCconcat_pieces_usageK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic;mspecE_postK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8diag_msg02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriverIconcat_pieces_cannot_openK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8diag_msg03c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriverHconcat_pieces_read_errorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetStdio?stderr_fwrite_EC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon3evwI47Corelib4Init5Logic3and00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver:diag_bytesC56Stdlib6ZArith6BinInt1Z2leK46Stdlib9micromega5Tauto8GFormula04I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I47Corelib4Init9Datatypes4unit00K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindK46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8diag_msg00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8diag_msg04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio:pieces_oomK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8diag_msg05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio>pieces_too_bigC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon;msg_too_bigK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8diag_msg06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon=msg_short_hdrK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8diag_msg07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon?msg_cfg_overrunI45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem5State8alloc_fdC45stdpp9bitvector;definitions7Z_to_bvc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver7fds_stdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic9fd_free_bC56Stdlib5Arith8PeanoNat3Nat3lebC4ELinuxProcessSemantics?LinuxProcessSem2Fs9fs_lookupK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon6oclass03I47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01K47Corelib4Init5Logic2or01I47Corelib4Init5Logic2or00K47Corelib4Init5Logic2or02I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic:openable_bC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon:open_classC47Corelib5Lists7ListDef3mapC4ELinuxProcessSemantics?LinuxProcessSem2Fs8path_eqbC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi8dot_pathI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon6oclass00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon6oclass01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon6oclass02C4ELinuxProcessSemantics?LinuxProcessSem5State8path_maxc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver;sel_defaultc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver6compatC47Corelib4Init5Logic9False_indI47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4negbC47Corelib5Lists7ListDef3nthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon4mkCTK47Corelib4Init9Datatypes3nat02C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon:file_tracec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver8ra_traceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon9ctrace_ofI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon6ctrace00K47Corelib4Init9Datatypes3nat01C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib5Lists7ListDef6firstnI47Corelib4Init5Peano2le00C47Corelib5Lists7ListDef5skipnC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3addC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03C46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith4Znat5Nat2Z6inj_leK46Stdlib9micromega=RingMicromega3Op203c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver@firstn_add_skipnC46Stdlib5Lists4List=length_firstnC47Corelib4Init3Nat3minC56Stdlib5Arith8PeanoNat3Nat3minC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith4Znat5Nat2Z2idK46Stdlib9micromega5Tauto8GFormula05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC4ELinuxProcessSemantics?LinuxProcessSem2Fs9file_readC4ELinuxProcessSemantics?LinuxProcessSem2FsCfile_read_unguardedc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver4capkC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=pow_le_mono_rK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib5Arith8PeanoNat3Nat6eq_decI47Corelib4Init6Specif7sumbool00C47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses9not_morphK46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z4succC56Stdlib6ZArith6BinInt1Z:pow_succ_rC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega8ZifyInst7Inj_Z_ZK46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4prod00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver4KobsC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog5ps_soC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetMalloc7fstableI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio9stdout_st00I4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog6PState00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver5rd_st00I47Corelib4Init9Datatypes3sum00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver5IfileC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver7io_diagC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad4mgetK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver9rd_result01K47Corelib4Init9Datatypes3sum02C56Stdlib5Arith8PeanoNat3Nat3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver<u8s_of_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic5assnEc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver5QfileC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver7capk_leC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01C46Stdlib5Lists4List:length_mapC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z6leb_lec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver8s_diag_EC56Stdlib6ZArith6BinInt1Z6leb_gtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog:raw_mallocc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver<Kobs_fstableK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetTarget7size_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetMalloc<raw_malloc_EC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog8raw_freeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetMalloc:raw_free_EC57Corelib7BinNums6IntDef1Z6of_natc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver;capk_doubleC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic:mspecE_getC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega7EnvRing5PExpr04K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode8dec_readK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode8read_ans02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic5nprogC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetNodes:nprog_readC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic5stepRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetNodes?stepR_read_fileC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_insertC4ELinuxProcessSemantics?LinuxProcessSem5State8with_fdsC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState;lit_add_litC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib7RelSpec;bv_eqb_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes@fd_lookup_insertC4ELinuxProcessSemantics?LinuxProcessSem5State>m_fds_with_fdsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver=file_read_litC56Stdlib5Arith8PeanoNat3Nat8eqb_specC46Stdlib5Lists4ListClength_zero_iff_nilC56Stdlib6ZArith6BinInt1Z8max_specC46Stdlib5Lists4List<length_skipnC47Corelib4Init3Nat3subC46Stdlib5Lists4List:firstn_allc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriverAfirstn_prefix_lenC46Stdlib5Lists4List7map_appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver:rd_contentC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver6rd_capK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver5rd_st01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver6rd_bufK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver9rd_result02K47Corelib4Init9Datatypes3sum01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad4msysK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega5Tauto8GFormula06C4ELinuxProcessSemantics?LinuxProcessSem6BvBase8len_wordC56Stdlib6ZArith6BinInt1Z3maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver9MAX_INPUTI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode8read_ans00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio;stdout_initC56Stdlib6ZArith4Znat5Nat2Z7inj_minC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog2ioC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree4respC46Stdlib5Lists4List8nil_consc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver4Idirc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver4QdirK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode8read_ans01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetNodes>stepR_read_dirK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry06K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetNodes:nprog_openC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode8dec_openC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic;open_admitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetNodes:stepR_openK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode4sret01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode4sret02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver9Z_to_bv_3C4ELinuxProcessSemantics?LinuxProcessSem5State=m_fs_with_fdsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver3Qrac99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver>compat_defaultC47Corelib4Init9Datatypes4andbC46Stdlib4Bool4Bool;andb_true_rc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver@open_class_casesC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4prod01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon6ctrace01C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic4twfEc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriverDread_loop_body_dir_Ec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriverEread_loop_body_file_EC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon7cfg_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon:payload_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon;harness_msgC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon9cfg_callsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon;call_chunksC56Stdlib6ZArith6BinInt1Z8leb_specI47Corelib4Init9Datatypes8BoolSpec00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetNodes;nprog_closeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode9dec_closeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetNodes;stepR_closeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver8read_allC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon9ct_chunksC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon4evwsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon7ct_codeI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6Decode4sret00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver9READ_FUELc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver<alloc_fd_stdc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver;fd_free_stdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetTarget5Km_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic=mspecE_conseqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver4le16C56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Prelim4znthC56Stdlib6ZArith6BinInt1Z8ltb_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver7HDR_MINI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4ListAnth_in_or_defaultC46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z7testbitc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver5Qmainc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver:read_all_EC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio6so_bufc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver;ctrace_of_2c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver>zlength_map_bvc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver:err_exit_Ec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver=file_trace_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetTarget9calls_posC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog3runC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetStdio3SoAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetTarget8so_afterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec8ZHarness>harness_stderrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetTarget<target_run_EC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetTarget;SoA_fstableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetTarget8ev_afterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon9zeros_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetTargetAzlength_zeros_outC47Corelib5Lists7ListDef6repeatC46Stdlib5Lists4List9app_assocC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Canon8evws_appc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver?ctrace_of_usageC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver:main_modelC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver4le32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog:alloc_initC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog;alloc_countC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Driver9COUNT_MAXC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5ZInst8the_zapic99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec=ProgDetDriver5Km_fs".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

Definition diag_bytes (d : diag_msg) : list Z :=
  match d with
  | DUsage a => msg_usage a
  | DCannotOpen p => msg_cannot_open p
  | DReadError p => msg_read_error p
  | DOom => concat pieces_oom
  | DTooBig => msg_too_big
  | DShortHdr => msg_short_hdr
  | DCfgOverrun => msg_cfg_overrun
  end.

Definition diag_short (d : diag_msg) : Prop :=
  match d with DUsage a | DCannotOpen a | DReadError a => zlength a < 2^32 | _ => True end.

Lemma concat_pieces_usage : forall a, concat (pieces_usage a) = msg_usage a.
Proof. intros a. unfold pieces_usage, msg_usage. cbn [concat]. rewrite !app_nil_l, app_nil_r. reflexivity. Qed.
Lemma concat_pieces_cannot_open : forall a, concat (pieces_cannot_open a) = msg_cannot_open a.
Proof. intros a. unfold pieces_cannot_open, msg_cannot_open. cbn [concat]. rewrite !app_nil_l. reflexivity. Qed.
Lemma concat_pieces_read_error : forall a, concat (pieces_read_error a) = msg_read_error a.
Proof. intros a. unfold pieces_read_error, msg_read_error. cbn [concat]. rewrite !app_nil_l. reflexivity. Qed.

Section Diag.
Context {St : Type}.
Variable sel : option bool.
Variable X : list event -> Prop.

Lemma s_diag_E : forall d tr0 (Kt : St -> Model -> Prop), diag_short d ->
  mspecE sel X (fun s mo tr => Kt s mo /\ tr = tr0) (@s_diag St d)
               (fun _ s mo tr => Kt s mo /\ tr = tr0 ++ evw 2 (diag_bytes d)).
Proof.
  intros d tr0 Kt Hd. destruct d as [a|a|a| | | |]; cbn [s_diag diag_bytes diag_short] in *.
  - eapply mspecE_post; [apply stderr_fprintf_E; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_usage. reflexivity.
  - eapply mspecE_post; [apply stderr_fprintf_E; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_cannot_open. reflexivity.
  - eapply mspecE_post; [apply stderr_fprintf_E; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_read_error. reflexivity.
  - apply stderr_fwrite_E. vm_compute. reflexivity.
  - eapply mspecE_post; [apply stderr_fprintf_E; repeat constructor; vm_compute; reflexivity|].
    intros _ s mo tr [HK ->]. split; [exact HK|]. reflexivity.
  - apply stderr_fwrite_E. vm_compute. reflexivity.
  - apply stderr_fwrite_E. vm_compute. reflexivity.
Qed.

End Diag.

Definition fds_std : list (word * FdEntry) :=
  [ (Z_to_bv 64 0, FdChannel (Z_to_bv 64 0));
    (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
    (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2)) ].

Lemma alloc_fd_std : alloc_fd fds_std = Z_to_bv 64 3.
Proof. vm_compute. reflexivity. Qed.

Lemma fd_free_std : fd_free_b fds_std = true.
Proof. vm_compute. reflexivity. Qed.

Lemma open_class_cases : forall path fs,
  (openable_b (map (Z_to_bv 8) path) fs = false /\ open_class path fs = OCFail)
  \/ (openable_b (map (Z_to_bv 8) path) fs = true /\ path_eqb (map (Z_to_bv 8) path) dot_path = true /\ open_class path fs = OCDir)
  \/ (openable_b (map (Z_to_bv 8) path) fs = true /\ path_eqb (map (Z_to_bv 8) path) dot_path = false /\
      exists data, fs_lookup fs (map (Z_to_bv 8) path) = Some data /\ open_class path fs = OCFile data).
Proof.
  intros path fs. unfold openable_b, open_class. cbv zeta.
  destruct (path_max <=? length (map (Z_to_bv 8) path))%nat; [left; auto|].
  destruct (map (Z_to_bv 8) path) as [|c p'] eqn:E; [left; auto|].
  destruct (path_eqb (c :: p') dot_path) eqn:Ed; [right; left; auto|].
  destruct (fs_lookup fs (c :: p')) as [data|] eqn:Ef; [right; right; eauto| left; auto].
Qed.

Definition compat (sel : option bool) (b : bool) : Prop := forall b', sel = Some b' -> b = b'.

Definition sel_default (sel : option bool) : bool := match sel with Some b => b | None => false end.

Lemma compat_default : forall sel, compat sel (sel_default sel).
Proof. intros [b|] b' E; [injection E as ->; reflexivity| discriminate]. Qed.

Definition ra_trace (path : list Z) (fs : Fs) (b : bool) : ctrace :=
  match (if b then open_class path fs else OCFail) with
  | OCFail => mkCT 2 (msg_cannot_open path) 2
  | OCDir => mkCT 2 (msg_read_error path) 2
  | OCFile data => file_trace (map bv_unsigned data)
  end.

Lemma ctrace_of_2 : forall argv fs b, Z.of_nat (length argv) = 2 -> ctrace_of argv fs b = ra_trace (nth 1 argv []) fs b.
Proof. intros argv fs b H. unfold ctrace_of. rewrite H. reflexivity. Qed.

Lemma ctrace_of_usage : forall argv fs b, Z.of_nat (length argv) <> 2 ->
  ctrace_of argv fs b = mkCT 2 (msg_usage (nth 0 argv [])) 2.
Proof. intros argv fs b H. unfold ctrace_of. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma firstn_add_skipn : forall {A} n k (l : list A), (n <= length l)%nat ->
  firstn n l ++ firstn k (skipn n l) = firstn (n + k) l.
Proof.
  intros A n. induction n as [|n IH]; intros k l H; [reflexivity|].
  destruct l as [|x l]; cbn in H; [lia|]. cbn [firstn skipn app Nat.add]. f_equal. apply IH. lia.
Qed.

Lemma firstn_prefix_len : forall {A} n c (l : list A), (n <= length l)%nat ->
  firstn n l ++ firstn c (skipn n l) = firstn (n + length (firstn c (skipn n l))) l.
Proof.
  intros A n c l H. rewrite <- firstn_add_skipn by exact H. f_equal.
  rewrite length_firstn. rewrite firstn_min_length. reflexivity.
Qed.

Lemma file_read_lit : forall data n cnt, 0 <= cnt < 2^64 -> Z.of_nat n < 2^64 ->
  file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt) = firstn (Z.to_nat cnt) (skipn n data).
Proof.
  intros data n cnt Hc Hn. rewrite file_read_unguarded. unfold word_to_nat. rewrite !unsigned_lit by lia.
  rewrite Nat2Z.id. reflexivity.
Qed.

Definition capk (c : Z) : Prop := exists k, (k <= 10)%nat /\ c = 65536 * 2 ^ (Z.of_nat k).

Lemma capk_le : forall c, capk c -> 65536 <= c <= 67108864.
Proof.
  intros c (k & Hk & ->). split.
  - pose proof (Z.pow_le_mono_r 2 0 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
  - pose proof (Z.pow_le_mono_r 2 (Z.of_nat k) 10 ltac:(lia) ltac:(lia)). change (2^10) with 1024 in *. lia.
Qed.

Lemma capk_double : forall c, capk c -> c < 67108864 -> capk (c * 2).
Proof.
  intros c (k & Hk & ->) Hlt. exists (S k). split.
  - destruct (Nat.eq_dec k 10) as [->|NE]; [cbn in Hlt; lia| lia].
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Section ReadLoop.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.

Definition Ifile (p : list byte) (data : list byte) (st : @rd_st bptr) : assnE PState :=
  fun s mo tr => exists n, rd_content st = map bv_unsigned (firstn n data) /\ (n <= length data)%nat
    /\ fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some (FdFile p (Z_to_bv 64 (Z.of_nat n)))
    /\ m_fs mo = fs /\ fs_lookup fs p = Some data
    /\ Z.of_nat n <= rd_cap st /\ capk (rd_cap st) /\ ps_so s = stdout_init /\ tr = tr0.

Definition Qfile (data : list byte) (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => m_fs mo = fs /\ ps_so s = stdout_init /\
    match r with
    | RdExit => 67108864 <= zlength data /\ tr = tr0 ++ evw 2 msg_too_big
    | RdDone _ content => content = map bv_unsigned data /\ zlength data < 67108864 /\ tr = tr0
    end.

Definition Kobs (fds : list (word * FdEntry)) (so : stdout_st) (tr1 : list event) : assnE PState :=
  fun s mo tr => m_fds mo = fds /\ m_fs mo = fs /\ ps_so s = so /\ tr = tr1.

Lemma Kobs_fstable : forall fds so tr1, fstable (Kobs fds so tr1).
Proof. intros fds so tr1 s mo tr s' mo' (H1 & H2 & H3 & H4) Hso Hfd Hfs. unfold Kobs. splits; congruence. Qed.

Lemma read_loop_body_file_E : forall p data st,
  mspecE sel X (Ifile p data st) (read_loop_body Prog.io raw_malloc raw_free rstage 3 path st)
    (fun r => match r with inl st' => Ifile p data st' | inr v => Qfile data v end).
Proof.
  intros p data st. unfold read_loop_body.
  apply mspecE_pointwise. intros s0 mo0 tr1 (n & Hc & Hn & Hfd & Hfs & Hdata & Hcap & Hk & Hso & ->).
  pose proof (capk_le _ Hk) as Hkb.
  assert (Hlen : zlength (rd_content st) = Z.of_nat n).
  { rewrite Hc. unfold zlength. rewrite length_map, length_firstn. lia. }
  eapply mspecE_bind with (Q1 := fun g s mo tr => match g with
       | None => Qfile data RdExit s mo tr
       | Some st1 => Ifile p data st1 s mo tr /\ rd_content st1 = rd_content st /\ Z.of_nat n < rd_cap st1 end).
  - destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Eq|NE].
    + destruct (MAX_INPUT <=? rd_cap st) eqn:Emax.
      * apply Z.leb_le in Emax. unfold MAX_INPUT in Emax.
        eapply mspecE_seq.
        { eapply mspecE_pre; [apply (s_diag_E sel X DTooBig tr0 (fun s mo => s = s0 /\ mo = mo0)); exact I|].
          intros s mo tr (-> & -> & ->). auto. }
        intros _. apply mspecE_ret. intros s mo tr ((-> & ->) & ->). unfold Qfile. splits; [exact Hfs| exact Hso| |reflexivity].
        assert (Z.of_nat n = 67108864) by lia. unfold zlength. lia.
      * apply Z.leb_gt in Emax. unfold MAX_INPUT in Emax.
        eapply mspecE_bind.
        { eapply mspecE_pre; [apply (raw_malloc_E sel X (rd_cap st * 2) (Kobs (m_fds mo0) stdout_init tr0)); [apply Kobs_fstable| apply size_ok; lia]|].
          intros s mo tr (-> & -> & ->). unfold Kobs. auto. }
        intros [nb|]; [|apply mspecE_pure; intros []; reflexivity].
        apply mspecE_pure. intros _.
        eapply mspecE_seq; [apply raw_free_E; apply Kobs_fstable|]. intros _.
        apply mspecE_ret. intros s mo tr (Hfd' & Hfs' & Hso' & ->). unfold Ifile. cbn [rd_content rd_cap].
        split; [|split; [reflexivity| lia]].
        exists n. splits; auto; try congruence; try lia. apply capk_double; [exact Hk| lia].
    + apply mspecE_ret. intros s mo tr (-> & -> & ->). split; [|split; [reflexivity| lia]].
      exists n. splits; auto.
  - intros [st1|]; [|apply mspecE_ret; intros s mo tr H; exact H].
    apply mspecE_pointwise. intros s1 mo1 tr1' ((n' & Hc1 & Hn1 & Hfd1 & Hfs1 & _ & Hcap1 & Hk1 & Hso1 & ->) & Hc' & Hlt).
    assert (En : n' = n).
    { rewrite Hc in Hc'. rewrite Hc1 in Hc'. apply (f_equal (@length Z)) in Hc'. rewrite !length_map, !length_firstn in Hc'. lia. }
    subst n'.
    pose proof (capk_le _ Hk1) as Hkb1.
    eapply mspecE_bind with (Q1 := fun s' s mo tr => s = s1 /\ mo = mo1 /\ tr = tr0); [apply mspecE_get; auto|]. intros _.
    cbv zeta. rewrite Hlen.
    set (cnt := Z.min (rd_cap st1 - Z.of_nat n) 65536).
    assert (Hcnt : 0 < cnt <= rd_cap st1 - Z.of_nat n) by (unfold cnt; lia).
    eapply mspecE_bind with (Q1 := fun a s mo tr => s = s1 /\ tr = tr0 /\ m_fs mo = fs /\
        a = RdData (file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt)) /\
        fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some (FdFile p (Z_to_bv 64 (Z.of_nat n + Z.of_nat (length (file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt))))))).
    { apply msysE_node; [exact I| |].
      - intros s mo tr (-> & -> & ->). apply nprog_read. rewrite Hfd1, Hfs1. rewrite Hdata. discriminate.
      - intros s mo tr rsp mo' evs a (-> & -> & ->) Hst Hd.
        rewrite <- Hfs1 in Hdata.
        destruct (stepR_read_file sel 3 rstage cnt mo1 rsp mo' evs a p (Z_to_bv 64 (Z.of_nat n)) data ltac:(lia) Hfd1 Hdata Hst Hd)
          as (-> & -> & ->).
        rewrite app_nil_r. splits; auto.
        rewrite m_fds_with_fds, fd_lookup_insert, bv_eqb_refl. unfold len_word. rewrite lit_add_lit. reflexivity. }
    intros a. apply mspecE_pointwise. intros s2 mo2 tr2 (-> & -> & Hfs2 & -> & Hfd2).
    rewrite (file_read_lit data n cnt) in Hfd2 |- * by lia.
    set (bs := firstn (Z.to_nat cnt) (skipn n data)) in *.
    destruct (Nat.eqb_spec (length bs) 0) as [E0|NE0].
    + apply mspecE_ret. intros s mo tr (-> & -> & ->). unfold Qfile. splits; [exact Hfs2| exact Hso1| | |reflexivity].
      * rewrite Hc1. f_equal. apply length_zero_iff_nil in E0. unfold bs in E0.
        assert (Hsk : skipn n data = []).
        { destruct (skipn n data) as [|x l] eqn:Esk; [reflexivity|]. exfalso.
          destruct (Z.to_nat cnt) eqn:Ec; [lia|]. cbn in E0. discriminate. }
        assert (Hnd : n = length data).
        { pose proof (length_skipn n data) as L. rewrite Hsk in L. cbn in L. lia. }
        subst n. apply firstn_all.
      * assert (Hsk : skipn n data = []).
        { apply length_zero_iff_nil in E0. unfold bs in E0.
          destruct (skipn n data) as [|x l] eqn:Esk; [reflexivity|]. exfalso.
          destruct (Z.to_nat cnt) eqn:Ec; [lia|]. cbn in E0. discriminate. }
        pose proof (length_skipn n data) as L. rewrite Hsk in L. cbn in L. unfold zlength. lia.
    + apply mspecE_ret. intros s mo tr (-> & -> & ->). unfold Ifile. cbn [rd_content rd_cap].
      exists (n + length bs)%nat. splits; auto.
      * rewrite Hc1. unfold u8s_of_bytes. rewrite <- map_app. f_equal. apply firstn_prefix_len. exact Hn1.
      * unfold bs. rewrite length_firstn, length_skipn. lia.
      * rewrite Hfd2. f_equal. f_equal. f_equal. lia.
      * unfold bs. rewrite length_firstn. lia.
Qed.

Definition Idir (st : @rd_st bptr) : assnE PState :=
  fun s mo tr => fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some FdDir /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0
                 /\ rd_content st = [] /\ rd_cap st = 65536.

Definition Qdir (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => r = RdExit /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0 ++ evw 2 (msg_read_error path).

Lemma read_loop_body_dir_E : forall st, zlength path < 2^32 ->
  mspecE sel X (Idir st) (read_loop_body Prog.io raw_malloc raw_free rstage 3 path st)
    (fun r => match r with inl st' => Idir st' | inr v => Qdir v end).
Proof.
  intros st Hpath. unfold read_loop_body.
  apply mspecE_pointwise. intros s0 mo0 tr1 (Hfd & Hfs & Hso & -> & Hc & Hcap).
  rewrite Hc, Hcap. cbn [zlength length Z.of_nat]. change (0 =? 65536) with false. cbv iota.
  eapply mspecE_bind with (Q1 := fun g s mo tr => g = Some st /\ s = s0 /\ mo = mo0 /\ tr = tr0); [apply mspecE_ret; auto|].
  intros g. apply mspecE_pointwise. intros s1 mo1 tr2 (-> & -> & -> & ->).
  eapply mspecE_bind with (Q1 := fun s' s mo tr => s = s0 /\ mo = mo0 /\ tr = tr0); [apply mspecE_get; auto|]. intros _.
  cbv zeta. rewrite Hcap, Hc. change (Z.min (65536 - zlength (@nil Z)) 65536) with 65536.
  eapply mspecE_bind with (Q1 := fun a s mo tr => s = s0 /\ mo = mo0 /\ tr = tr0 /\ exists e, a = RdErr e).
  { apply msysE_node; [exact I| |].
    - intros s mo tr (-> & -> & ->). apply nprog_read. rewrite Hfd. exact I.
    - intros s mo tr rsp mo' evs a (-> & -> & ->) Hst Hd.
      destruct (stepR_read_dir sel 3 rstage 65536 mo0 rsp mo' evs a ltac:(lia) Hfd Hst Hd) as (-> & -> & He).
      rewrite app_nil_r. auto. }
  intros a. apply mspecE_pointwise. intros s2 mo2 tr3 (-> & -> & -> & e & ->).
  eapply mspecE_seq.
  { eapply mspecE_pre; [apply (s_diag_E sel X (DReadError path) tr0 (fun s mo => s = s0 /\ mo = mo0)); exact Hpath|].
    intros s mo tr (-> & -> & ->). auto. }
  intros _. apply mspecE_ret. intros s mo tr ((-> & ->) & ->). unfold Qdir. auto.
Qed.

End ReadLoop.

Section ReadAll.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.
Hypothesis Hpath : zlength path < 2^32.

Definition Qra (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => m_fs mo = fs /\ ps_so s = stdout_init /\
    match r with
    | RdExit => exists b, compat sel b /\ tr = tr0 ++ evws (ct_chunks (ra_trace path fs b))
                          /\ ct_code (ra_trace path fs b) = 2
    | RdDone _ content => exists data, open_class path fs = OCFile data /\ content = map bv_unsigned data
                          /\ zlength data < 67108864 /\ compat sel true /\ tr = tr0
    end.

Lemma Z_to_bv_3 : forall v, 3 <= v <= 4096 -> Z_to_bv 64 v = Z_to_bv 64 3 -> v = 3.
Proof.
  intros v Hv E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. exact E.
Qed.

Lemma read_all_E :
  mspecE sel X (fun s mo tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0)
    (read_all Prog.io raw_malloc raw_free rstage path) Qra.
Proof.
  unfold read_all. apply mspecE_pointwise. intros s0 mo0 tr1 (Hfd0 & Hfs0 & Hso0 & ->).
  set (p := map (Z_to_bv 8) path).
  eapply mspecE_bind with (Q1 := fun a s mo tr => s = s0 /\ tr = tr0 /\ m_fs mo = fs /\
      match a with
      | SErr _ => (forall b, sel = Some b -> b && open_admits p mo0 = false)
      | SVal v => v = 3 /\ openable_b p fs = true /\ compat sel true
                  /\ m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (if path_eqb p dot_path then FdDir else FdFile p (Z_to_bv 64 0))
      end).
  { apply msysE_node; [exact I| intros; apply nprog_open|].
    intros s mo tr rsp mo' evs a (-> & -> & ->) Hst Hd.
    destruct (stepR_open sel p mo0 rsp mo' evs a Hst Hd) as (-> & Ha). rewrite app_nil_r.
    destruct a as [e|v].
    - destruct Ha as (-> & Hb). auto.
    - destruct Ha as (Hv & Hr & Hop & Hb & ->). rewrite Hfd0, alloc_fd_std in Hv. apply Z_to_bv_3 in Hv; [|exact Hr]. subst v.
      rewrite m_fs_with_fds, m_fds_with_fds. rewrite Hfs0 in Hop. rewrite Hfd0. splits; auto.
      intros b' E. destruct (Hb b' E) as [-> _]. reflexivity. }
  intros a. apply mspecE_pointwise. intros s1 mo1 tr2 (-> & -> & Hfs1 & Ha).
  destruct a as [e|v].
  - (* [comment removed for export] *)
    eapply mspecE_seq.
    { eapply mspecE_pre; [apply (s_diag_E sel X (DCannotOpen path) tr0 (fun s mo => s = s0 /\ mo = mo1)); exact Hpath|].
      intros s mo tr (-> & -> & ->). auto. }
    intros _. apply mspecE_ret. intros s mo tr ((-> & ->) & ->). unfold Qra. splits; auto.
    exists (sel_default sel). split; [apply compat_default|].
    assert (Hc : ra_trace path fs (sel_default sel) = mkCT 2 (msg_cannot_open path) 2).
    { unfold ra_trace. destruct (sel_default sel) eqn:Ed; [|reflexivity].
      destruct sel as [b|]; [|discriminate]. cbn in Ed. subst b. specialize (Ha true eq_refl).
      cbn [andb] in Ha. unfold open_admits in Ha. rewrite Hfd0, fd_free_std, Hfs0, andb_true_r in Ha.
      destruct (open_class_cases path fs) as [(_ & ->)|[(Hop & _)|(Hop & _)]]; [reflexivity| fold p in Hop; congruence| fold p in Hop; congruence]. }
    rewrite Hc. unfold mkCT. cbn [ct_chunks ct_code evws fst snd]. auto.
  - destruct Ha as (-> & Hop & Hcomp & Hfd1).
    eapply mspecE_bind.
    { eapply mspecE_pre; [apply (raw_malloc_E sel X 65536 (Kobs fs (m_fds mo1) stdout_init tr0)); [apply Kobs_fstable| apply size_ok; lia]|].
      intros s mo tr (-> & -> & ->). unfold Kobs. auto. }
    intros [buf|]; [|apply mspecE_pure; intros []; reflexivity]. apply mspecE_pure. intros _.
    destruct (open_class_cases path fs) as [(Hop' & _)|[(_ & Hdot & Hcl)|(_ & Hndot & data & Hdata & Hcl)]];
      [fold p in Hop'; congruence| |].
    + (* [comment removed for export] *)
      fold p in Hdot. rewrite Hdot in Hfd1.
      eapply mspecE_bind.
      { eapply mspecE_pre.
        - apply (mspecE_loop sel X (read_loop_body Prog.io raw_malloc raw_free rstage 3 path)
                  (Idir fs tr0) (Qdir fs path tr0)).
          intros st. apply read_loop_body_dir_E. exact Hpath.
        - intros s mo tr (Hfd & Hfs & Hso & ->). unfold Idir. cbn [rd_content rd_cap]. splits; auto.
          rewrite Hfd, Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity. }
      intros r. apply mspecE_pointwise. intros s2 mo2 tr3 (-> & Hfs2 & Hso2 & ->).
      apply mspecE_ret. intros s mo tr (-> & -> & ->). unfold Qra. splits; auto.
      exists true. split; [exact Hcomp|]. unfold ra_trace. rewrite Hcl. unfold mkCT. cbn [ct_chunks ct_code evws fst snd]. auto.
    + (* [comment removed for export] *)
      fold p in Hndot, Hdata. rewrite Hndot in Hfd1.
      eapply mspecE_bind.
      { eapply mspecE_pre.
        - apply (mspecE_loop sel X (read_loop_body Prog.io raw_malloc raw_free rstage 3 path)
                  (Ifile fs tr0 p data) (Qfile fs tr0 data)).
          intros st. apply read_loop_body_file_E.
        - intros s mo tr (Hfd & Hfs & Hso & ->). unfold Ifile. exists 0%nat. cbn [rd_content rd_cap firstn map].
          splits; auto; try lia.
          + rewrite Hfd, Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity.
          + exists 0%nat. split; [lia| reflexivity]. }
      intros r. destruct r as [|buf' content].
      * apply mspecE_ret. intros s mo tr (Hfs2 & Hso2 & Hbig & ->). unfold Qra. splits; auto.
        exists true. split; [exact Hcomp|]. unfold ra_trace. rewrite Hcl.
        assert (Ht : file_trace (map bv_unsigned data) = mkCT 2 msg_too_big 2).
        { unfold file_trace. replace (zlength (map bv_unsigned data)) with (zlength data) by (unfold zlength; rewrite length_map; reflexivity).
          destruct (Z.leb_spec 67108864 (zlength data)); [reflexivity| lia]. }
        rewrite Ht. unfold mkCT. cbn [ct_chunks ct_code evws fst snd]. auto.
      * apply mspecE_pointwise. intros s2 mo2 tr3 (Hfs2 & Hso2 & -> & Hsmall & ->).
        eapply mspecE_bind with (Q1 := fun _ s mo tr => s = s2 /\ m_fs mo = fs /\ tr = tr0).
        { apply msysE_node; [exact I| intros; apply nprog_close; lia|].
          intros s mo tr rsp mo' evs a (-> & -> & ->) Hst Hd. destruct (stepR_close sel 3 mo2 rsp mo' evs Hst) as (-> & Hfs').
          rewrite app_nil_r. splits; congruence. }
        intros _. apply mspecE_ret. intros s mo tr (-> & Hfs3 & ->). unfold Qra. splits; auto.
        exists data. auto.
Qed.

End ReadAll.

Section Main.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable tr0 : list event.

Definition Qmain (argv : list (list Z)) (code : Z) : assnE PState :=
  fun s mo tr => exists b, compat sel b /\ code = ct_code (ctrace_of argv fs b) /\ m_fs mo = fs
     /\ zlength (so_buf (ps_so s)) < 2^62
     /\ tr ++ evw 1 (so_buf (ps_so s)) = tr0 ++ evws (ct_chunks (ctrace_of argv fs b)).

Lemma Km_fs : Km_ok (fun mo => m_fs mo = fs).
Proof. intros mo mo' H _ E. congruence. Qed.

Lemma zlength_map_bv : forall (data : list byte), zlength (map bv_unsigned data) = zlength data.
Proof. intros. unfold zlength. rewrite length_map. reflexivity. Qed.

Lemma err_exit_E : forall d buf fds tr1, diag_short d ->
  mspecE sel X (Kobs fs fds stdout_init tr1)
    (mbind (io_diag Prog.io d) (fun _ => mbind (raw_free buf) (fun _ => mret 2)))
    (fun c s mo tr => c = 2 /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr1 ++ evw 2 (diag_bytes d)).
Proof.
  intros d buf fds tr1 Hd.
  eapply mspecE_seq with (R := Kobs fs fds stdout_init (tr1 ++ evw 2 (diag_bytes d))).
  { eapply mspecE_conseq; [apply (s_diag_E sel X d tr1 (fun s mo => m_fds mo = fds /\ m_fs mo = fs /\ ps_so s = stdout_init)); exact Hd| |].
    - intros s mo tr (H1 & H2 & H3 & H4). auto.
    - intros _ s mo tr ((H1 & H2 & H3) & H4). unfold Kobs. auto. }
  intros _. eapply mspecE_seq; [apply raw_free_E; apply Kobs_fstable|]. intros _.
  apply mspecE_ret. intros s mo tr (H1 & H2 & H3 & H4). auto.
Qed.

Lemma file_trace_ok : forall content, zlength content < 67108864 ->
  ~ zlength content < HDR_MIN -> ~ zlength content < HDR_MIN + Z.land (le16 content) 0x7fff ->
  file_trace content = mkCTc (call_chunks (harness_msg (skipn (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content))
                                          (Z.to_nat (Z.land (if 0 <? Z.land (le16 content) 0x7fff then znth content 2 else 0) 3 + 1))) 0.
Proof.
ltac2:(KReplay.run1 (kr_t_ProgDetDriver ()) ["Main"] "p'0h04__p1h14__x1h27__arithh34__ffh48__varmaph55__with61bi001bh72b0h81Hh92H0h:2H3h;4__x2h<2H1h=2H2h>2Hbh?7contentp;1p;2p;3p;4p;7p;6p;8g006nj1QTg009hj17Tg00;2j1>Tg011Mj20Tg02L;j1RTg05Qij1OTg00:Mj1BTg05SEj24Tg02Ncj23Tg05<Vj2oTg01Moj26Tg03L0j2UTg05=8R0j3ITg02C1j3GTg054Vj2<Tg0553j1WTg056Qj1DTg059Tj1ETg05Scj28Tg007Nj1\Tg015;j2NTg015Yj1[Tg0167j1ZTg017Ej2LTg016bj2KTg018ij4PTg019Tj1YTg01:Zj2nTg00<kj2XTg01;<j2mTg00<Qj3VTg01;hj3lTg01<Gj4iTg05U?j2STg02ZOj1FTg02Pnj1gTg02QLj4fTg02Ogj3cTg02EUj1bTg00oQj2aTg0582j1`Tg05;4j2dTg04m4j2eTg02`kj2_Tg02Mnj3^Tg01NKj7hTg02PJj6]Tg01:6j8jTg02i2j6kTg00AAR1f0R2'ap=1%72#7p=M%72#7#7#7p=A%B2#Bp=?f1R3#`/d2g01PER4'ep=5f4R5/84f3R6f2R7'8/_3'3/42p=:1332#Fp=2A^132p=;1<42p==g02J=R8?V32p=9P3g01PcR9g01OeR:P:g01QBR;P2g01QbFhp=CP1P3g01VnP2CPp=HP3P9P:P:P;P2E]p=JP6P9P:P:P;P7P3P2Gjp=@P3P9P:P:P;P2Ekp=T%Q1%12g00C@R9#7R<#7#M#AR=#M#A#A#A#A#>R>'0%13g05UaR?'0#R%17%O7%B9R@#B#?#?#?#?#?#?#>RA'4,3?'0#R%16R?,o>16>?10?>1U>?3I%15,U>g01WUR?P0f5#1RB,6>10B>P?P8P3%><RBg01^?;GBRCP?P8f7RD#1RE%7@#>RF'<RGg01aC=GBBRHP?P8%WD,3F,<Eg01dI=GBBRI%DD%ED'5n0100000020000n0100000020000n0100000020000PDPD%>9RJ%>=R=PAD:RK,2F/;DP?P1%=K18DBP4n0100000020000%>@R@'4/2J'5'9P3f6#1RK,6>p-0RLg01VBRM#\RN%QMRM1N13RO%[1RP%Z1RQP11L1>RRg02Ue1K19R9CP,CQ%Y:R:PQ1H9R,CQP:1JQ6RRC@C@1nQ;R;P2P7g00B?RS,X?1m27=V?SdAl143CiRSb3b4b5X11W016>2103>P6[[^11^0LP2f8RTPTPJP=PAD:RU,2F/;TP?P1%=U18TBP4n0100000020000/4@/2J'5,9C%1TRTP3PDO4b2W8P2O110K>1SEF10EF16FE;IG1<TFP?P0f9#1RT/0F16FTP?P8P3PHP?P8f;RT#1RG%WT,3F'<PI%DT%ET'5n0100000020000REn0100000020000PTPTPJP=PAD:RK,3FR>#F/;TP?P1%=K18TBP4n0100000020000/4@/2J'5RT'9P3f:RK#1RD/0FPNPMPOPPPQ1L1FRO,H9,CQRCP:PQ1TQCP:PRC@C@P;PSb3b4b5X11X0L102F103Fg02@aRR[P6[[^11^0LP2f<RCPCPJP=PAD:RU,3FRV#F/;CP?P1%=U18CBP4n0100000020000/4@/2J'5,9H%1CRCP3PKO4b2W9P2O116FD1SG>10G>16>G1<G>3I1<CVP?P0f=R0#1RCP0P0PJP=PAD:,3FRV'016VCP?P8P3PIf?RV#D%EV'5n0100000020000PVPVPJP=PAD:RC,2F/;VP?P1%=C18VBP4n0100000020000/4@/2J'5RV'9P3f>RC#1R>PCPCPJP=PAD:,3FRC'0PNPMP11N17P3%g1CfPPPQ1K1<9c1O,H9,CQR9P:PQ1TQ9P:1JQ5C@C@P;PSb3b4b5X11X;1X0L13F3,0213F7,03PR[P5[[^11^;1^0LP2f@RLPLPJP=PAD:R=,2F/;LP?P1%==18LBP4n0100000020000/4@/2J'5,9IP=%1LP3P0O5b2W:P2O116C>1X8VW:P2O1n200210000000021100010000b7b619ETeW9P2O1n200210000000021100011000b7b6W8P2O1n200210000000021100011000b7b6%b6%O6/4ARA,2F/;6P?P1%=A186BP4n0100000020000/4@/2J'5'9eW=W<W>W?o"). Qed.

Lemma main_model_E : forall argv, Forall (fun a => zlength a < 2^32) argv ->
  mspecE sel X (fun s mo tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0)
    (main_model Prog.io raw_malloc raw_free rstage alloc_init Prog.run alloc_count argv) (Qmain argv).
Proof.
ltac2:(KReplay.run1 (kr_t_ProgDetDriver ()) ["Main"] "p'0h01Hh11si001sh22trh32moh43Hcth54__x1h61bi011bh76statush87status'h91dh:3mo'h;2s'h<3tr'h=4Herrh>4__p1h?4__x2h@7__arithhA4__ffhB8__varmaphC5__withD4cstrhE1chF1lhG1ni021nhH1xi031xhI2b0hJ2HahK3Hc0hL4datai044datahM3st'hN2EjhO2H0hP3Hc1hQ3Hc2hR6__sat2hS4__x3hT3Ej0hU2H3hV3HfshW3HsohX2_HhY6__sat4hZ1ah[7contenti057contenth\7heq_cfgh]2z3h^2H1h_4__p2h`4__p3ha6__sat1hb6__sat5hc6__sat7hd4__x4he4__x5hf5cstr0hg1ii061ihh3tr1hi3tr2hj1yhk2E2hl2H4hm2H5hn5Hargvho2Hbhp3Hclhq5Hcodehr5Hcomphs2Hdht4Hfd0hu4Hfs0hv4Hfs1hw3Hfthx3Hinhy5Hlonghz4Hnthh{3Hokh|3Hovh}6Hshorth~6Hsmalli074Hso0i084Hso1i093Hzli0:1Mi0;3NE2i0<6__sat3i0=6__sat6i0>4argvi0?3bufi0@3cfgi0A5cstr1i0B5cstr2i0C1ei0D1ji0E1mi0F3mo0i0G3mo1i0H1oi0I1ri0J2rai0K2rci0L2s0i0M2s1i0N1zi0O2z4i0P2z5i0Q<count_allocsp%0p%1p%2p&0p&1p&2p;1p;2p;3p;4p;6p;5p;8p;:p;<p;7p;9p;Bg006nk10nTg009hj1QTg00;2j1UTg0110k21ZTg011MS00j22Tg05W@k31RTg007Nk10~Tg05Wak42QTg02BUj47Tg05XGk30{Tg00<Qj31k11oTg02fKR0k22~Tg05X^k32|Tg05Y@k62yTg012nS01j1CTg02fkk12iTg00<kj2\Tg013Nk21OTg0146k31LTg014Zk22UTg02Pnk12PTg015Yk12ITg0167k12ETg017Ek20fTg017hk10wTg018Fk31WTg01:Zk223Tg01;<k222Tg01;hk321Tg01<Gk41_Tg02Qjk40rTg002Tj66Tg01eok11~Tg02llk21|Tg02noj1hTg01KkR1j20Tg00Njk22vTg02AZk20kTg02B7k10?Tg00[5R2k12hTg03O4k12gTg03Vbk12fk21?Tg02DLR3j1<Tg03;1k31VTg00:Mk109Tg05Scj2NTg02Ncj28Tg05Qij1ATg05Y[j2WTg054Vj2ZTg00SIk503Tg05Z<j1Fj5HTg030VS02j1_Tg03Jkk22FTg03KMR4k22DTg04f=k42Bk51Xk81xTg05[`k82@Tg01?mk40:Tg00b_m:1uTg03=kk128Tg02>]k20OTg02G6j3XTg021XS03k207Tg05Cnj1|Tg05Fij1gTg02H]k30GTg05]Ij1iTg01JQj2YTg04l8k420Tg011ij2[Tg012Ij1TTg0032k21^Tg05^fk41}Tg0222k41CTg04?8k31{Tg01mgk11BTg02Dkk12}Tg00oQj2dTg05SEj2jTg02EUk10PTg00ENk12xTg02C1j3yTg00H\k12wTg0244k21yTg05`Pk12uTg00jak12tTg01LFk10lTg02mLk42qk72jTg05b=k52pTg00;Pj3aTg04m4k20zTg05P>m<2lTg05U?k20yTg01MoR5j25Tg05=8S04k30KTg05<Vk21vTg03L0k21=Tg0553k10MTg015;k20xTg019Tk12eTg02aok20aTg02cAk21;Tg02Ogk318Tg0582k10pTg016bk21rTg05cfk42cTg000`k60uTg05eRk12bTg02MTR6j2LTg02O@j4~Tg02ZOR7j1mTg02gIk22_Tg02glk32\Tg02S[m<0UTg0456k20sTg020dk20TTg05g:k31:k12^Tg05hSk51mk81`Tg00_Ok81MTg00JAk714Tg05j4j1ITg05k[k20|Tg0469k21lTg03]]k20\Tg03IMk12YTg03Ikk22XTg04BUk32WTg03^:k32TTg045Xk32STg05mCm92RTg00\Xk31fTg05nnk42OTg03X@k62NTg060Xk213Tg062?k11dTg02`kk21GTg03R?k22HTg03Rhk32GTg02dYk32JTg063_k12KTg05ENj1rTg065Ok31ITg004>j3VTg065nk412Tg066Lk21cTg00f0k81gTg00Kem<1jTg02L;k12VTg03Lmk72CTg00lJk11QTg02=3k12ATg00?ak11bTg04g_k12?Tg067kk42]Tg069Ym:2>Tg02S6m<16Tg018ik40}Tg01NKk71<Tg02ock12=Tg05BNk72<Tg02Mnk30ITg06;;k11aTg06<WS05k11wTg025Uk42;Tg04lTk42kTg056Qk12:Tg059Tk129Tg05;4k21YTg02QLk42nTg02PJk62oTg01:6k81@Tg02bXk327Tg02i2k62rTg04DZk22sTg02k;mB26Tg02[Mk725Tg04C>k724Tg00dGm92zTg00a7m<2{Tg00AAR8f0R9'dp=;%Q9#Qp>1Df1R:,d8/29p=Rg01PER;/29p=q1\89p=@g02T@R<P8P8P8Q01Q01f3R=f2R>P:g02K\R?P;P9N<16p>2dP8P8Q00f6R@Q00f5RAf4RBP;P=P>P:P9N<0Up>1p15;9p>0AP>g01PcRCg01OeRDPDg01QBREP8P:g01VnRFP9H0}g01QbS06K1<p=z1[89p>05g01iE91:9p>0Sg003P&2=:;19p=Dg033WRG%_9g04H9S0731p>0410:9,0>p=E1[:9#Cp>02P>P?P:P9C7$1Qp=ng0361RHg04M5S08<1V9p>0LB1fH89p>1>PHPDP8P:P9I03p=4PHg00iGS09Q08P=P>P:P9K2<p>0gg05UaRI,Z9p=oPHPDP821?>:P9I03p=9&099$09p>0m%A:/j9p=?18I9,Z:p={18:9#mp=sB0I8:9$1ap>0d1Z;9p=`PHP8P8P:P9I03p=>PHP8P8%m>>0I8::1:B=P9I03p>0CPHPDP8&1w:P9I03p>0ZPHP>P8P:P9I03p>0[Q0791G9p>0^A1HB=g01SdRJ?1>:/09'0p=GPBP=PHP8P>P:%F9K14p=JA1H:9p=^A1J:9p=BA18:9p==PBP=PHP8P>P:P9K14p=kA1J>:/09p>0eP@PAPBP=P>P:P9H0:H0:p=pg01NoRK%|9#r7V:91=>p>08%g:=189p=u%r99VK:p=wA1=>:/09p>0W1Y:99VK>p>06f7RL%|9#r9VK:91=>,0B,0A,0@'0p>0D10:9,0>,0=,0Bp=cAVK>:=1=9p=]%C9,5;p=OPGQ07P=P>P:P9E6p>0qAVK:9p=:g02J=RMPBP=P>P:P9E6p>0oPAPBPHP8P=P>P:P9L1Mp>1]g027_S0:21y>:;19p>0FP>P8P:P9H2;p=K%Q9#Q#Q#Qp>1A18I9p>1\18>:#m>0I89p>0E&1a9$1wp>0RB0I8:9:1:=>p>1[PHP8P8B1:=>:P9I03p>1zA1>:9,0=,0Bp>0QA1>:9,0=p>0BA1M:9p=3g00B?S0;:0G:9p=x&0l9,Y:9VK>p>01PAPBQ07P=P>P:P9K2jp>0j&0l9,Y:p>0]AVK:991=>,0B,0Ap>2mAVK:991=>p=lP8P>P:P9H2kp>0N18:9,Z>p=e&2::$0p&299+1Y00z;p=PPAPBPHP8P=PHPDP8P>P:I03P9K14p>00P8P>P:P9H2np=b21r89p>0hP8P:g02UeP9H0}p>0HP:PCPDPDPEP9Q06K1<p>1tP:PCPDPDPEP9J2op>0_P=PCPDPDPEP>P:P9L1@p>0v1N9;p>0`1N>:01G9p=}18>:/j9p>0cB278:9p>0bP>PCPDPDPEP8P:g02lERNP9H0}Q06K1<p>0tP8P:PFP9H0}p>1sPBPCPDPDPEP=PCPDPDPEP>Q06K1<P:P9L1@p=vP@PCPDPDPEPAPBP=PCPDPDPEP>P:P9L1@L1@p>1U1N:;/89p>1T1j:9,8>p>191j>:/89#mp=f21Y:900z;p>17P8P:PNP9H0}p>1SP:PCPDPDPEP9J2rp>1qA1<:9p>0V1j>:,8=#m>0I89p>0<P<P8P6Q01P5g02UCRNP?P;P=P>P:P9N<0Up>2a159;p>0@P<P8P6Q01P5PNP=P>P:P?P;P9N<0Up>2`1j>:/89p>0>22s;9p=MA189;p=tP8P<P8P8P7PBQ01P=g04J>P>P:P9N<16p>15A18:9,0>p>0J%A:/j9,8>p>1NB0I8:9p>1nPHQ02PBQ07P=P>P:P9L1`p>0i213:99VK>p=SPHQ02PAPBP=P>P:P9L1`p>0=P<P<P<P8P8P8g04JkQ01Q01Q01P@g04KKPAPBP=P>P:P9NB26p>2[P<P8P8P8Q01Q01PAPBP=P>P:P9N<16p>2ZP<P<P8P8P3Q01Q01P=g02T_P>P:P9N<16p>0YP<P8P6Q01P5PNPAPBP=P>P:P9N<0Up>10P<P8P9Q01P:P>P=PBPAP@PLf8RNN<0Up>1kP>PCPDPDPEP:P9K25p>11P>PCPDPDPEP:P9K24p>1hPHQ02P>P:P9I1mp>0;PBP=PHP8P;P>P:P9L1Mp>1FP8P;P=P>P:P9E6p>1EP@PAPHP8PBP=P>P:P9N92zp>1JP9P:PHP8P8P>P=PBPAP@PLPNN<1jp>1PA18;9p>1H%m:>0I89p>2M&0p:01Y9p>1e20z9;p>2LP9P:PHPDP8P>P=PBPAP@PLPNN<2{p>1KA1H>:/09p>0XP>P?P:P9C7p>1i&0n8RC$0n%;9R5g00C@S0<#QS0=#UR6Q0=#QS0>#QS0?$1DR3#UR7+1ZRF'2ROXZCRP>1RC9PCP9P>&0~8RQH2QPCP9P>PQC7RR>0{C>A1CRQ+2~P0PCP:P=PQC7R0>0{C=A1C0QPCP>PBPQC7R0/RFP9B0{C0BB1RCPAB0{C9LPPP:O1RS[^HC[B0{C9@PS[^HCB1RCP@[B2|CPAPBPCP=PAPQC7RPP9J2yWxP9O1A1C0QPCPQPOXFC%C?RO/2F%qFR0P9XH8S0@12:9$2iXj8XH8S0APOQ0@Q0@%C9S0B#@XH<S0C1\8;S0DH2dS0EPFPF%@FK1p21O67%q6S0F&0A7P0[RS[&0A6S0Gg01UfS0HB1L67:UWJQ0GQ0H&0AF[]JP:g01TZ22U;6'\Q0FeO1S0IPSg01VBS0J$0~S0KQ0J$0nS0L&2P8S0M&2I8S0N&2E8RS20f8;S0O20f86S0P&0w361W83z223SES0QP9P>g01WUREQ0;'\S0R2229>Q0;51EdB218;:S0SH1_S0TbAbBbCP0P9b@bRbabRH0r&05Q#C/2Fe1RQFePPP9E6Y0CP9O1n20011000002101061110Cb1Xg<1RRF^g<p,3selRRp,1XRFPHP8&0nKRP%Q3S0U$0w$1~g0359+1|$0nR3%h:+0SR0p,2fsR7,D:RT&04>S0Vp,3tr0RU91P9RV'03ES0WW2X3JX1HS0XPE22vH8RW202C>00k6$0?AnC>Q$0L&1>6RXVDRY'4Q09$2hS0Yp,4CE__RZ$2gS0Z&2fZS0[p,6rstageS0\PC%<?R[P>PQC7H0gQ0YP2Q09PWP9PXPEPW%o5Q08g01_aS0]61VHRXA9Z>YVDR\'4PEPWQ0<$09S0^$0mS0_$09R]$0m$0m$0m$0m$0m#UR^,?9R_,{5Q08g01bgS0`61VHR5/4\1s6_00d9PZPEP81?:^R_#`1N:6P;n0100000020000Q0^#QS0a#UR\/8_P:PEPW%A>S0bQ0_#UR`'WPHP8P8g06>7S0cPEP8g06?XS0d,Z9P9Q0dn0100000020000$1>S0eXG8S0fI03S0g&1>9S0hn0110Q00020000&1>:VDRa99ZBX88'>X78I0CVD+0Zn0100000020000n0100000020001S0in10110J0002002110?105RbY0JRc40[n0100000020001%F>Q0WP1%h>-0S31D>7S0j%_=S0k$0^S0lA1P:US0m3EPRPFP>PLP:P@A1P9ADGX<PX:JX;HS0nPEPW202CL00k6$0?AnCLQ$0L/4YQ0YQ0ZQ0[Q0\PCP[PLPQC7H0g<0[cn0100000020001PLDJP9%hB-0S31DA7S0o%_@S0p$0^S0qA1PBUS0r3EP11D@7S0s%_LS0t$0^S0uA1PAUS0v'0PRPFP>f;RdP:f:Ref9Rf91P9DGX<PX:JX;HS0wPEPW202Cd00k6$0?AnCdQ$0L/4YQ0YQ0ZQ0[Q0\PCP[PdPQC7H0g<0[cn0100000020001PdDJP91DN7S0x&04eS0yA1PNUS0z'0P1%_dS0{$0^S0|A1PfUS0}PRPFP>f?RgP:f>Rhf=Ri91P9DGX<PX:JX;HS0~PEPW202Cg00k6$0?AnCgQ$0L/4YQ0YQ0ZQ0[Q0\PCP[PgPQC7H0g<0[cn0100000020001PgDJP9&04iS10f<Rj=1PUS11PPPUPRPFfCRk,^>S12fBRl,B:S13A1P9=S143EX<PX:JX;HPEPW202Ck00k6Rm$0?AnCkQ$0L/4YQ0YQ0ZQ0[Q0\PCP[PkPQC7H0g<0[cn0100000020001PkDJXhP202ClRn02F61=n620kn6+2DPmPEP4fDR4-02C/=6PRPFfFRm,^>S15fERn,B:S16;EVS17X<PX:JX;HS18PEPW&0?:AnCmQS19$0LS1:/4YS1;Q0YQ0ZQ0[Q0\PCP[PmPQC7RoH0gRp<0[cS1<n0100000020001%FmS1=DkP:202Cn/=6S1>PRPFPHQ0YP8PpPcQ18PRP7PoPUH2BRcQ1=PRPFPHQ0YPpQ0XQ18PcPZPRPFQ0\P7PoPUP4P[O1L2@Q17P1fGRo,^=S1?Q0m:0e>mS1@%h=-0S31D=7&04BA1P>US1A'03EP9fIRc,^AS1BPHfJRp1B@pS1CQ0v'0S1D%hL-0S3Rq1DL7Rr&04:A1P@US1E'03E[X1HQ0r:0eAcS1FP1Q1CQ0vfLRs$04Q1E'09EqrP91BNsS1GPJfMRrQ0}fPS1H#_S1I$0^RqA1PeUS1J'09E0T[X3JQ0zPPPUfOR0#h-0S31D07S1K10qV3EX2PfNRq#h-0S31Dq7Rt&040RuA1PUUS1L'0Rv'0PcPtPvPnPuQ1LfARu1\PUS1MH0:FpPfP9E6W0PfP9E6W0P:P9O2n2001000000120000000W0P@P9E6W0P:P9O2n2001000000121000000W0X2PX3JX1HN:1uQ0YP2Q09PRPFPRP7PCP[fHR2PQC7PUP9I1XPbP2DJP9PRPFP6PRP7PCP[PoPQC7PUQ09$28RbI1X%FoS1NPRP7PCP[PpPQC7PUPbP>P:P9L1xP1Q0jQ0l20OR9S1OPPP>PUPCP[PsPQC7?X79RbH081ub63EX6E-07E'0PsP6PBP=P>DHS1PP91DB7S1QQ0qQ1OPPPAPUPCP[P0PQC7?X79RbH081ub63EX6E-07E'0P1Q0uQ1OPPP@PUPCP[Q1HPQC7Rb?X79RvH081uv63EX6E-07EQ1HP6PNPLP@DHS1RP9%_fS1S$0^S1TQ1OPPPfPUPCP[fSS1UPQC7S1V?X79RvH081uv63EX6E-07EQ03PEQ1OPPPePUPCP[fTS1WPQC7S1X?X79RvH081uv63EX6EQ1WP6PjPdPeDHP9Q1OPPPjPUPCP[fVS1YPQC7?X79RvH081uv63EP120OR:PPPiPCP[fWS1ZPQC7S1[?X7:Rv#|,wU1uv6H0WfXRvP6f@RtPgPhDHP920OR=PPPtPCP[fZS1\PQC7S1]?X7BRw#|,wU1uw6H0WP1PPPuPUPCP[f[S1^PQC7S1_?X7ARwH081uw6f\S1`P6P4PkPlDHP9PPPkPUPCP[f]S1aPQC7S1b?X7LH08PPPCP[f^S1cPQC7?X7NRw#|,wUPCP[f_S1dPQC7?X7fRx#gRy/=6f`S1eP6P2PoP:DH[X2P1uw6PEQ1OQ1e@0G79S1f#g,=61Do7S1g%_2#iRw%Q]R]#URz-1Z6R{'RR|PPPCP[Q1ePQC7?X7e#|,wUR}Q0<#UR~<06wRwPUQ1fL0DX6EPfPx20ORe%g9S1f,=6S1hQ1gP|%|9,wUS1g91PwDcXEM20ORf1=6yS1i1Dm7S1j%_oRw#iR|/R{S1kPP%|x,wURx1Y~|PxC]S1l'0S1m'0R|'0PAQ1iP|P8PyP6P9H20Q1jQ1mPuQ1kQ1l%i9Ry/R{S1lX1GS1k12O{S1m%q{S1jQ0@Q0APOQ0EP{P{%@{K1pS0EQ1d,[CRO#T%OO21O6zS1iQ0F&0AzQ1j[S1n[S1oQ0GQ0HB1L6z:UWJS1pQ0GQ0H&0A{[]JS1qQ0IQ1nQ0KQ0LQ0MQ0NQ0OQ0P&0w]61W8S1r5zSQ0QQ0TbAbBbCQ1jP9b@S1sbYc0<bYS1tbDH0rQ07#iR]$05#C/2{S1ue1R]{S1vePwPiH0qPPP}1Y~yS1wP}C]X1GPPPxA1P9}XFP1\Px&0~K,:x21^KxE6PPPx1Y~]S1xPxC]ePwPiH0qFpFpQ1d@0G7fQ1dP7PfPcH1}I0oH1CWqP4P9E6W0P:P9O2n2001000000121000000W0WoP:P9O2n2001000000121000000W0X6EP:P9O2n2001000000121103000W0WWP:P9O2n2001000000121000000W0WVP:P9O2n2001000000121000000W0X2PX3JX1HJ1]Q09PRPFPHP8PRP7PCP[fKRwPQC7PUQ09@1{:9I1XQ0i%FwPRP7PCP[PqPQC7PUQ09@1{B=P>P:P9L1xP1Q0jQ0lQ0?$0wRx$1~R]$0nR}&1B9Ry:0Fb7&2}xRx=K]9Rb91CA1d]9Q0U$1DS0U$1D$1A$1A$1A$1A#URz'2ROQ0;-0ORR|Q1ADcXL}+07'0PRPFQ0nPEPW%;AS0n#oA9ZLYVDS0?,4XPEPWQ0n1?A^S0i$1\S1y'ZS1zQ0?,45Q0i>0E6A$0RS0iPZPEP81?@^S0?#`1N@6P;n0100000020000Q0?,s\P@H1[S1{PEPW%ALS1|/W`Q0gQ0hn0110Q00020000S1}A9ZfaX88'>X78'>VD'4n0100000020000n0100000020001Q1HDJP9Q1QQ0qQ1V@0F7yA1CNbPOP|Q0vDcXL}-07}'0P1Q0uQ1X@0F7yA1CfbPOP|Q1EDcXL}-07}PRPFQ0wPEPW%;fS0w#oA9ZdYVDS1X,4XPEPWQ0w1?f^S1V'{Q1X,45Q1V>0E6f$0RS1XPZPEP81?e^S1~#`1Ne6P;n0100000020000S20Q1~,s\PeH1[S1~PEPW%AdS21/W`Q0gQ0hn0110Q00020000S22A9ZiaX88'>X78'>VD'4n0100000020000n0100000020001Q1WDJP9Q1TQ1[@0F7yA1CjbPOP|Q0}DcXL}-07}Q03P}PCP[PvPQC7@0F7yA1CibPOP|Q1JDcXL}PRPFQ0~PEPW%;iS0~#oA9ZgYVDS03,4XPEPWQ0~1?i^S1['{Q03,45Q1[>0E6i$0RS1[PZPEP81?h^S03#`1Nh6P;n0100000020000Q03>0E\hS03PEPW%Ag/W`Q0gQ0hn0110Q00020000S23A9ZuaX88'>X78H1zVD'4n0100000020000n0100000020001PvDJP9Q1]@0F7yA1CgbPOP|Q11DcP1Q1_&1B:80F7PCPtAK]x:1d]:/2zP|PPPiPUI0QH0WPRPFQ12Q13PPP9PuI0QX<PX:JX;HPEPW%;uS13#oA9ZkYVDRO,4XPEPWQ131?u^Ry'{145O1s6y00duPZPEP81?l^Ry#`1Nl6P;n010000002000018\yPlPEPW%AkS12/W`Q0gQ0hn0110Q00020000A9ZnaX88'>X78I0CVD+0Zn0100000020000n0100000020001Q1`DJP9Q1b&1B=80F7PCPkAK]xB1d]B/2zP|PPPtPUI0QH0WP1AK]xA91C41d]A/2zP|PPPuPUI0QPRPF1^>oS1b1B:mS1_PPP9PnI0QX<PX:JX;HPEPW%;nS11#oA9ZoYVDRy,4XPEPWQ111?n^S1]'{145yQ1],s600dnPZPEP81?m^Ry#`1Nm6P;n0100000020000S2418\yPmPEPW%AoS25/W`Q0gQ0hn0110Q00020000A9ZcaX88'>X78I0CVD+0Zn0100000020000n0100000020001Q1eDJP9AK]xL91CmPCAK]xN1d]f/2zS26P|PPPnPUH0BS27'0PRPFP>PwP:PpA1P9cDGX<PX:JX;HS28PEPW%;:Ry#oS29A9ZwYVDRO,4XS2:PEPW1{y_S2;145OS2<B0E6_:$0RS2=PZPEP8Q0b/j^R_#`1N>6P;n01000000200001s\_P>H1[S0bPEPW%A=/W`Q0gQ0hn0110Q00020000S2>A9ZraX88S2?'>X78'>VD'4n0100000020000n0100000020001fdS2@#FS2ADk[X[C1d]N/2zP|PPP4PUI0QP1Q26Q27PRPFQ28PEPWAK]xeR_#;S28#oQ2:PEPWQ281?_^RO'{Q2<1s6O00d_PZPEP8AK]xdR_/?^RO#`1N_6P;n010000002000018\OP_PEPWAK]xj#A/W`Q0gQ0hn0110Q00020000Q2?'>X78I0CVD+0Zn0100000020001n0100000020001Q2ADkP91d]d/2zP|PPP2PUH0BP1P|A1PcUPRPFP>P0P:PqA1P9rDGX<PX:JX;HPEPWAK]xhR_#;S2A#oA9Z0YVDS2?,4XPEPWQ2A1?_^RO'{Q2?,451s6O00d_PZPEP8AK]xgR_/?^RO#`1N_6P;n010000002000018\OP_PEPWAK]xt#A/W`Q0gQ0hn0110Q00020000fQS2?=9ZaX88'>X78I0CVD+0Zn0100000020001n0100000020001fhS2ADJP9A1PsUPPPUPRPFP>Q1UP:fRS2<Q14DGX<PX:JX;HPEPWAK]xlR_#;S14#oQ1U=9ZYVDS28,4XPEPWQ141?_^RO'{Q28,451s6O00d_PZPEP8AK]xkRO/?^S28#`1NO6P;n0100000020000Q28,8\POPEPWAK]x4#A/W`Q0gQ0hn0110Q00020000fUS28=9ZaX88'>X78I0CVD+0Zn0100000020001n0100000020001flS2:DJXiPPCP[fkS27PQC7S26Q0;7X7S2B&0P_S2C,39XEMQ0:&1BuQ0:Q0:PMP9PCP[Q2:PQC7R_$2x=y66&2w_=y66&0Pbn011030003000010104Q2C'3Y0HAK]xu$0PRx,\MQ2601y7PiE6Q2B/3xeQ27/x7RbQ27P7Q0;Q28H1}I0o13bx&2ulQ141d]l'=POPCg01RBRO&2t9Rb&0P>&0l:=y66Rx'3S14PRPFPHP8&0L>S2B21?ZvS26/4YVD'4S0:P7Q1W#hR_Q07PUH2qP>PvP:Q1ZPVDGS2CX2PX3JX1HS2D1==6S2EQ0VPPP9B01U6@H0B7ETX2PX3JX1HXE8fqS2F#FS2GP>Q1ZP_PUP:I2pQ2CP1fYS2H,^=Q0m:0e>vP7Q2H#hPUPBP=P>J0jP9Q1^,^APHQ1`Q1`,B@RvQ0v'0P7Q1a#hR_PUP:PLP@J0j[X1HQ1^Q0r60eAP1PvQ0vP7P_PUQ1cPLP@J0jP9Q1c,BNPJQ1dQ0}P7faR_#hRvPUfbS2IP:PeJ0j[X3JQ0zPPPUP7PvPUQ2IP_P9J0jX2PQ1e#hRv=13vQ1e/D7S2J&04_S2KQ1L'0S2L'01\3vQ2JQ2LQ1^Q2KQ1LQ1ZQ1MH0:FpP7PvPUP_Q1ePUJ0jePfP9E6W0PfP9E6W0P:P9O2n2001000000120000000W0P@P9E6W0P:P9O2n2001000000120000000W0X2PX3JX1HQ2EQ0VPPP9B01U6eRvH0B7ETX2PX3JX1HXE8P=P>P:P9O4P11=B6Q0jQ0lPPP:PU20]6LJ2mfwS0lPAPBP=P>DHP91=@6P8P6Q0sQ0uPPPAB01U6dH0BRT'0f{S0uP:PNPLP@DH[XE8Q0oQ0qPPPBPvI0QP1Q0sPTQ0uP6PNPLP@DHP9Q0xQ0yPPPNB01U6hH0BP1Q0|PPPfPU20]6gClp+01@S0|P6PjPdPeDHP9Q10PPPjPU20]6lClPP&0lkRT:06U6Rvp+01DS0yP6PtPgP9DHX2PPEQ1OQ0y@0G79S0s#g,=61Dg7S0q%_t#iR3/R{S0oPPB01U64S2E@06~3R3PUQ0sL0DX6EQ0;&0P4S0sP|Q1hQ0qQ0oQ1g91P3DcXEMR3Ay6T6S0oP3P|1=66S0q1Dh7S0V%_gS2C#iS2K/R{R3Q2K:06v~S2K=1PvS2L'0S2J'0S2M'0P2Q0qQ2M%@6S2MQ0VQ2JPAP3Q2LQ1kQ1mQ1jQ0Ep+01CS2L,[CS2J#TQ2J#OQ1tbDH0rQ1ueQ1veQ2CP:H0qPPQ2EQ1wQ2EC]X1G21^KvPPPvQ1xPvC]eQ2CP:H0qFpFpP|21|8CRvB0NC6T&0~vS2C3a00z6RT#g,=6Q0VP3PPQ2KPUPTL0DeP|Q0o#g,=6Q0VP3PPQ2KPUQ0oL0DeQ0sPuI0oQ2L/x7S2LPmI0oH1CPiP9E6W0WWP:P9O2n2001000000121000000W0WVP:P9O2n2001000000121000000W0PLP9E6W0P:P9O2n2001000000121000000W0X2PX3JX1HXE8N<2lWwWsW9Q14PRPFQ2DQ0:Q2GDk[\b^9O20yyI12yI15IyQ2940K%;>#oPEQ04%;=Ry/2I15IyPRPFP>Q1\P:Q2HPVDGX<PX:JX;HPEPWP:Q1\=9ZYVDRy,4XPEPWQ1z145yQ0iQ1{Q1}Q1`=9ZaX88'>X78'>VD'4n0100000020000n0100000020001fsS0iDJP:%;BS1{/2IPBQ0]g02A>S1}Q0n-1vzQ0n,5zQ0n/2zQ0n-1=z40K%;@S1\-1=zPEQ04%;LS2H,5zQ2H/2zQ0l/x7S14PEPMP:g01^?=y66S2GPEPMQ0w/Z\g01aC=y66RyPEPMQ0w&0Mf7e\g01dI=y66R31Pffn0100000020000n0100000020000S0:n0100000020000'3PEPMPBQ2GPEPM%;jS2D/Z\S0xPyPEPMQ2D&0Mj7e\P31Pjjn0100000020000n0100000020000S10n0100000020000/3xPRPFP>Q2IP:P_PVDGS0sX2PX3JX1HQ2BQ2I=9ZYVDQ0u#FS2IJ00S0o[\b^9OPEPMP=Q2GPEPM%;dS2K/Z\S0VPyPEPMQ2K&0Md7e\P31Pddn0100000020000n0100000020000n0100000020000Q0]$0l=y66S0]'3]=]4P:%;NS2E,5zQ14Q2G'3Q2G/3xS1tQ0o[\b^9Ofy,[CR_#T%O_p-0R_Q0KQ0LQ0M20x8:S2J7b:S2NQ0NPS20f8zS2OQ0^$0hS2P+0H-1tSS2Q&2eDRTPSQ2P20f8\S2R5zSS2SPT20_S=S2TH0vS2UH0vQ0QQ0TbAbBbCX58W>15z912:\P=[S2V[^58^>_P9Q2GQ0]'3Q0~PBPNO4b@bDW=W4W0P9O1Q2E/2zQ14Q0:'3Q10/3xQ0o[\b^9OQ2K00y\Q2K/2\Q2K,5\Q0V40KQ0xPEQ04Q0~/2\Q0~,5\f}S0x/x7S0VPEPMP:PyPEPM%;gS0o&0Mg7e\P31PggS10n0100000020000S0:n0100000020000'3PEPMPBPyPEPM%;lS2W&0Ml7e\P31Plln0100000020000S2Xn0100000020000/3xPRPFP>Q2AP:fgPVDGX2PX3JX1HQ2BQ2A=9ZYVDp+01BS2A#FJ00S2Y[\b^9OPEPMP=PyPEPMQ13&0Mu7e\P31Puun0100000020000n0100000020000Q0]'3]=]4P:%;hS2Z/2\Q0V/3y13yxS2[Q2Y[\b^9OQ0],\MW=W4WOP9O1Q2Z,5\Q0VQ0:'3Q2X/3xQ2Y[\b^9OQ0|,[CS2Y#TQ2Y#OQ0KQ0LQ2NQ0NPSQ2RQ2P+0H-1tSS2YPTQ2UH0vQ0QQ0TbAbBbCX58X>_15\9Q2V[^58^>_P9PEPM%;kS2V&0Mk7e\P31PkkS2Un0100000020000Q0]'3Q2VPBPhO4b@bDW=W4WOP9O1n200210100001021000011000P=P>O2bIb6W=W4W0P9O1n200210100001021100011000PfP@O2bIb6&0PAQ0]'3eO3W}P9O1Q1{,5IQ0nQ1y+0yQ0nQ1y'2Q1yQ0n'5Q1z40KQ1\Q0?'{PEQ04Q2HQ1|/j^$1\S1|'2Q1|Q2H'5PRPFP>Q1cP:Q1aPVDGX<PX:JX;HPEPWP:Q1c=9ZYVD,45Q1XQ1~Q22Q1e=9ZaX88'>X78'>VD'4n0100000020000Q0lDJP:Q2E1?N^$1\S1X'2PNQ0`Q1}Q0w-1vzQ0w,5zQ0w/2zQ0w-1=z40K%;e-1=zPEQ04Q2K,5zQ2K/2zQ0u/x7S0uPEPMP:Q2GPEPMQ0~/Z\PyPEPMQ0~&0`iQ0U#US0U9}i~<0c^7e\P31Piin0100000020000n0100000020000S0~n0100000020000'3PEPMPBQ2GPEPM%;tS0w/Z\S1}PyPEPMQ0w&0`tQ0U9}t~<0c^7e\P31Pttn0100000020000n0100000020000S0wn0100000020000/3xPRPFP>ffS1~P:fePVDGX2PX3JX1HQ2BQ1~=9ZYVDQ0|#FJ00S0|[\b^9OPEPMP=Q2GPEPMQ0o/Z\S1~PyPEPMQ0o&0`gQ0U9}g~<0c^7e\P3Q10n0100000020000n0100000020000n0100000020000Q0`$0l=y66S0`'3]=]4P:Q2D,5zQ0uQ2G'3Q1tQ0|[\b^9OQ0x,[CS0x#TQ0x#OQ0J%<[S0x-0a820a8[S1t20a8?S10+0b+0bS22g02e<S1e+1;Q0K3aS1cQ0LQ2J20x8>S1a7b>Q0NPSQ2QPTPSQ2PQ0=$0hS2Q60tSPTPSPSQ2QQ2O+1sPT20_SBS1|DvK1UQ0QQ0TbAbBbCX58X?8X>_15z:1=>:12>zS2HPA[[[^58^?8^>_P9Q2GQ0`'3Q13Q28,d]PBPlPcO6b@bDW=W4W0P9O1Q2D/2zQ0uQ0~'3Q0w/3xQ0|[\b^9OQ0o00y\Q0o/2\Q0o,5\Q1~40KQ1}PEQ04Q13/2\Q13,5\Q2A/x7S2APEPMP:PyPEPMQ2V&0`kQ0U9}k~<0c^7e\P3Q2Un0100000020000S2Un0100000020000'3PEPMPBPyPEPM%;m&0`mQ0U9}m~<0c^7e\S2VP31Pmmn0100000020000S13n0100000020000/3xPRPFP>Q2:P:Q27PVDGS27X2PX3JX1HQ2BQ2:=9ZYVDp+01F#FS1}J00S1~[\b^9OPEPMP=PyPEPMQ11Q0U9}n~-1Tn>19\^S0o'ZS0|P31Pnnn0100000020000n0100000020000Q0`'3]=]4P:Q2W/2\Q2A/3yQ2[Q1~[\b^9OQ0y,[CS2[#TQ2[#OQ0KQ0LQ2NQ0NPSQ2SPTPSQ2YPTQ2TK1UQ0QQ0TbAbBbCX58X>_129\15\:P=[[^58^>_P9Q0`,3y%;oRyPBPlO4b@bDW=W4WOP9O1Q2W,5\Q2AQ2U'3Q13/3xQ1~[\b^9OQ11Q0o+0yQ11Q0o'2Q0oQ11'5Q0|40KQ2VPEQ04Q0U9}o~-1To>19\^S04,2yQ04/5yp+01HS04/x7RyPEPMP:P31PccS2Vn0100000020000'3PEPMPBP31PssS0|n0100000020000/3xPRPFP>frS0oP:Q2FPVDGX2PX3JX1HQ2BQ0o-1?ZS2B/4YVDp+01L#FS11J00S1~[\b^9OPEPMP=P31Pwwn0100000020000Q0`'3]=]4P:%;2S13Q0U9}2~-1T2>19\^S2U'213y3133xQ1~[\b^9OQ0`,\MW=W4W^P9O1Q2UQ13'5Q2V,3yQ0|/3xQ1~[\b^9Op+01J,[CRO#T%OOQ0KQ0LQ1aQ0M7b>S1~Q2J7b>Q0NPSPSQ2RQ0>$0hS2J6188ROQ2P+0HPTPSPSQ2P01sOPTQ1|DvDvQ0QQ0TbAbBbCX58X?8X>_18\:/5918\>,2:PB[[^58^?8^>_P91PrrQ0`'3&0`rQ0U9}r~<0c^%;rPBP4O5b@bDW=W4W^P9O1n200210100000021000011000P=P>O2bIb6W=W4WOP9O1n200210100001021100011000P=P>O2bIb6W=W4W0P9O1n200210100001021100011000PiPeO2bIb6&0PfROQ0`'3eO3W|P9O1Q1XQ2E'5PMPOfx/x7/39XEMPdQ1V>0E\f$0pPEP8Q1V#`1Nf6P;n0100000020000Q0^#URO;f~+17S0^PfQ0l,[CRb#TRx%ObRbQ1cQ0LQ0MQ1a7b:Q0NPSPSQ0<-1r8RyQ2P+1SPTPSQ2PQ2O5zSS1cPTQ2O9zSyH0vDvQ0QP9P>Q0RQ0SH1_R3bAbBbCX58X?81=9:Q2HQ2H[[^58^?8P91d]0Q2KPjPkO4b@bDPxPbQ0KQ0LQ1aQ0M7b:Q0NPSPSQ2Q00HyPTQ2Q9zSy-1qSDvQ0QP3bAbBbCX58X?815:912:>g02@aS2H[[^58^?8P9PIQ2KP@O3b@bDPxPbQ0KQ0LQ1a20x8=S0S7b:Q0NPSPSQ2QQ2P6188Rb00HyPTAzSyb-1qSDvQ0QP3bAbBbCX58X?8XS818:>/5918>=,2:Q2H[[^58^?8^S8P9Q21/j^PIQ2KP>O4b@bDH2cJ0uQ14Q0^'3Q20P8&2b9Af9O~RI,L[Q0x#<S0x#<R3,LI'0P1Af:O~RI,L[1LI3PRPFQ0sX<PX:JX;HQ1[PZP=Q03Q23Q2@=9ZaX88'>X78H1zVDQ2IJ00P9Af=O~,L[AfBO~/L3AfAO~P<1\<9Af@O~00V9P<AfNO~00V9Q2LP\%A4P^P4H0<$0p017:'31L[>1L=3PRPFQ27X<PX:JX;HP6Q25P^PoH0<$0RPZPi1?2^S25,8\P2PEPW%AcS27/W`Q0gQ0hn0110Q00020000fnS2L=9ZaX88'>X78I0CVDQ1}J00]Q]P]4]NP:AfLO~=1<?Q2AP\Q12P^PkH0<$0p017?'31L[?RI1L?3RbQ24#@Q24,=dRxePxPbQ0>#URb$0ARxQ0DP3Pb%@bS24H2aP:C~PxPI&0@~RIP[P~%@~S2AQ0DH2`P=C~PIB0>hO~Rx#mS12=1<?%Mx#tS1}P<P8&1o<S2IQ01&1o8S01%C:Q0B'=20V:922_:942\Xj<XH<S23Q12%M9XH8S12PxO1Q0@Q12PxPx%@xI15P?P;Q0DN<0UP@C~Q1}p+01IS1},[CRx#T%OxB0>tO~S2@-0s;Q2@#qQ2@#MRxQ2@40JQ2@$0@%tx'0+0TB0>uO~S03#MS1[P8Q0KQ0LQ0MQ0NPSPS20f8~S0sQ0O+0HPT20_S>DvQ0QQ0TbAbBbCX>_P:\I^>_P9PRPFP>Q0iP:Q0oPVDGX<PX:JX;HP6%AqP^PqH0<$0RPZP4B1N\0^P0PEPWQ1H#A/W`Q0gQ0hn0110Q00020000fuS20=9ZaX88'>X78I0CVDp+01M#FS0^J00PAO2b@b]bUbDbTbKbKb\WQWPW4WNAffO~%<9+0VQ0y/x7Q1]>0E\n$0p%<:+17'3%<>,L[%<=/L3PRPFQ25>0E62$0RS25Q27/j^S27,s\S1]01ncS0y:1:ZhS14PEPW%ApS2K/W`Q0gQ0hn0110Q00020000foS21=9ZaX88'>S2HX78S2Q'>VDP>fmRIP:Q2:PVDGS1aX<PX:JX;HS0RPHQ021D97X3JRuQ07PUI1mS07p+01G#FPRPFPHPDQ06Q0RQ07VDS06Q1aP1Q2L,^=Q0m:0e>IPuPUPBP=P>I0iP9fpRI,^APHQ2FQ2F,B@RxQ0v'0PuPUP:PLP@I0i[X1HQ0r:0eAIP1PxQ0vPuPUQ0iPLP@I0iP9Q0i,BNPJftQ0}PuPUQ0lP:PeI0i[X3JQ0zPPPUPuPUQ0lfvRxP9I0iX2PQ20/D7&04xS0lQ1L'0PIQ0lQ1LQ2:Q1MFpPuPUPxQ20PUI0iePfP9E6W0PfP9E6W0P:P9O2n2001000000120000000W0P@P9E6W0P:P9O2n2001000000120000000W0X2PX3JX1HL1MPRPFPHPDQ0RQ25Q06K14ePRPFQ14Q2QQ07PuAflO~Rx#Ig06A9S07P\%ArP^PrH0<+0|=SUxP>P:P9J0=%t=S2Q'0X2PX3JX1HZ0K8Q04#FPZPRPFPuPhQ0yPUg06BXS04P<&05cQ1]+1lQ0BQ0_#Q$09S0_#US14-1Z6Rx'2XG<PEP8Q27#`1Nc6P;n0100000020000RI#@1=hIRIePI&05pS27Q2K>19\^RI#mS2K+1lS0B#CS06/2xQ27#CS25%MIS0R+0\#MS1a/2xP8P8Q00Q0@Q00Q0AQ06Q1aQ0@Q0@Q0CQ0BQ1a20\:9#MZ0E8XG8Q27Q25Q25#@Q2KQ0RQ0@Q12PIPI%@II15K2[J2ZPxPx%@xN<0U%<@RI/L3%C@S0R/8~/5bS25PI189~S27XH8RIQ0RO1PIP@Q0RQ0R#@H0YP3PbQ24J10P>C~Q25%<LS25,L[%CLS0R/8~,5~S1aP[P~Q2AQ25PIQ0RO1PIPLQ0RQ0R#@H0YJ10PBC~Q1aQ03#mS1a%<NS0R+0VQ1[%CNS0B/8~'=S1[Q2IQ01Q23Q1aQ12Q03O1Q0@Q12Q03Q03Q03#@I15Q0RPIQ0BO1PIPNQ0BQ0B#@H0YN91kPLC~Q1[%Tf%Of&05qS1[#TQ1[#OfcS1[,[]S0B#TQ0B#Op+01O,[CS0B#TQ0B#OQ2?>1N\^S0B-0s;Q0B#qQ0B#MS03Q0B40JQ0B$0@Q03#t'0+0TQ2<>1N\^#MP8Q1U$05#C00\9S03-0s;Q03#qQ03#MS0BQ0340JQ03$0@Q0B#t'0+0TQ1W$05#C00\:#MP8B0>pO~S0B-0s;Q0B#qQ0B#MS03Q0B40JQ0B$0@Q03#t'0+0TB0>wO~#MP8Q14-1O6Q0FQ14$0A%qx[S03[Q0GQ0HQ14>1L6:UWJQ0GQ0H&0Ax[]JQ0IQ03Q0J%<3-0a820a83Q0<$2Y-2X8Q0x-0a862W8Q22+0b+0bS22+0bQ1e+1;Q0JQ22Q1e+1;Q0K3a3aQ0LQ0S20x8B7bAQ0M20x8AQ0M7bA7b>7b:Q0NPS20_SLQ2JQ0=$09S0=$09$0hS0S62T8:0tSy611S20_SNQ0O:0tSy611S61hSPTPSQ0OQ2RQ0a$0h6188S2R5zSQ0SQ2R60tS611S20_SfQ0SQ0O60tS611S61hSPTPSPSQ2JQ2P+1SPTPSQ1cPTQ0PQ0_$0w61W89zSyH0vDvK1UQ0QQ0TbAbBbCX58X?8XS8Xd8Xe8X>_X__X`_20\>B:0JA9%t9S0_,0@+0T18\BS1c#qQ1c80JA%tA,0N+0T1=B=12Bz12Bx[[[[^58^?8^S8^d8^e8^>_^__^`_P9Q1^/?^S1c,8\S2J$0@Q1^$05#CR_00\NRz$0@%qzPNQ1cP_Q21-02]P@PLPfQ1`Q1[O<b@bcc0=bcc0Pbmc0Oblb]bUc0Bc0AbfbDbTbKbKH0rb\Q0y$05Q1]>2S8cE6Q0y/RxeN92RPRPFAfgO~Rx#IQ07Q2K01np+0|=SUx60;uQ0_Q2HQ1}#FQ0_PRPFQ1a#IQ07P\%AsRxP^PsH0<+0|R]Q1a5SU60;uPEPW1Wx`RxQ0gQ0hn0110Q00020000Q2F=9ZaS2FX88R`'>p+01K#FR_DkX78P<Q25PRPF%I9ASU]960;uPEPWPxQ0gB1fH8;S25n0110Q00020000R]/>`P_DkXG<Q07P\%AwP^PwH0<+0|PCPRPFP]P`Q0R#IQ0R9SU960;uPu%<jR`#IS0RASUB`S0hP>P:P9J0=R`Q2Q'0X2PX3JX1HXM8P_PxPEPEPRPF%<eRx#IS1aASU>xS1}60;uRxPEPWP9Q0gQ25n0110Q00020000Pu%<hR_#IASU@_P>P:P9J0=R_Q2Q'0X2PX3JX1HXM8S2HDkP9PRPFQ25Q0f%<fR]#IASU:]60;uR]Pu%<iRz#IS0fASUAzS2KP>P:P9J0=Q2Q'0X2PX3JX1HRzXG8S0yPzXM8S1]PRPFP]Q0yPuQ0fQ2KP=P>P:J0=A18;;RzP9Q0DH0:X0`X2PX3JX1HS2KI1FPRPFPxQ0_Q0eQ2HQ0_PRPFQ0RQ0h60;uQ0ePu%<tR`#IASUN`P>P:P9J0=Q2Q'0X2PX3JX1HXM8DkXG8PRPFPEP8Q0d,Z;P;Q0dn0100000020000S0d%<dR`#IASU=`60;uS0ePu%<gR`#IS0hASUL`R`P>P:P9J0=Q2Q'0X2PX3JX1HXM8PuQ0hP`P=P>P:J0=Q0d#tP9Q0DH0:X0_X2PX3JX1HJ1]P:P9H1EW0K1JXG8N91PPRPFP]Q0gQ1]DkePRPFP]Q1]Q2KI1Fn0110100020100b6PRPFP]Q0_Q2FQ11Q0_PRPFQ0eQ0i-1?ZPap+01N#FR]J00X88PRPFQ2BQ25VDPxPxQ0^PZPRPFQ0oPxPuQ1aQ1}Q04H2OJ2NPRPFQ0eP]P1Q0jPGQ0kQ0hA1P:`H0Wp+01SP;PBP=P>DHP9Q1QPGQ0p%<lR`#IPPPBPU213e`ClH0WP1Q0t%<kRk#I51GPPPAPU213dkClp+01WP;PNPLP@DHP9Q1S%<n#I51GPPPNPU%<m-13hClPP%<oRh9SUgRkp+01[R`P;PjPdP9DHX2PPEQ1OB0G`79R`#g$1H1Dd7R]%_j#iRj/R{S1SPP%<2Ru9SUtRx@06~jRjPUP`L0DX6EQ0;Q2JQ1^+2MS2J01ehS0t$2LR`P|Q1f$1HP]Q1SQ1g91PjDcXEMPG%IhS1SP|PzP]Q1lPPPxQ1wP\Q1`#AP^Q1`H0<01eu,wUC]DcX1GP|1De7R^&1doR\#;S1`/2{S1l1Y~\R],:kS1fQ0t,wUS0t51PS0p'0Rh'0Rj,0zQ1dPzPjQ0DP^PhPAQ1lQ0pP8%Co-1G6129{Z0N8PEP8Q1c#`Q1^/N6P;n0100000020000Rh#@Q1H/=hRhePh1Lu3%C2Rh/8~/5bRjPuPIPhO1PIP2Ph%@hH0YP3PbQ24J10P4C~Pj%<cRj,L[%CcR3/8~,5~RhP[P~Q2APjPIP3O1PIPcP3%@3H0YJ10PmC~PhQ1U@0>O~Rh#mR3%<pRj+0V%Mh%CpR[/8~'=RuQ2IQ01Q23P3Q12PhO1Q0@Q12PhPh%@hI15PjPIP[O1PIPpP[%@[H0YN91kPcC~Pu%Tw%Owp+01_,[CRu#T%OuQ1Y@0>O~Ru-0s;%qu%MuR;<0Ju&0@u%t;'0+0TQ1Z@0>O~#MP8Q1iQ1oQ1pQ1qQ0IQ1nQ0J22H86Q1t62G8Q10+0bQ1e+1;Q0K3aQ0LQ0MQ1~Q0M7b>7b:Q0NPSPSQ0>$09$0hQ0s:188yRO+1SPTPSPS20f8b-0HOPTQ0P>2J8yQ1r5zSDvDvQ0QQ0TbAbBbCX58X?8Q27,=:18:~/5b21G6>/2{[[^58^?8P9PBQ1U#CPNPeO4b@bbbYbbb]bUbfbDbTbKbKb\Q1`&2KoE6PPB0NC6gRbQ0a#Q$1D#UQ0=#Q#U=a8Q5a8RS:0NC~Q2C5avRy5avRT#rS0=B1IvboRbB0NC~\Q2C5avR\5VvRO#rS0a':&1d2,Y~R;,:xRx1:U9Ru51PXFPPP%rbR[/w\S1`PPPxPUB0NC6tRx=avy#r/:9ClXFPPP1Y6gRg1Y~SRS/:[RI':Rj/:]S27,:U1Y6tRt/:SB1Ivx2#r/:;R;':,:URx91P9XFPPP1:I]S0T,:gA1PuxXFPPP1:[]Rh,:SR3PPPU1:t9PxC]XFPPP1:g3R3PPPU1:S;,:tPuC]XFP1:U3,\P1:gS/:hPKPgPSPhH12J0uQ0TPKPSP[P]H12J0uQ27PKPgPIP]H12J0u1:Uj/:]PKPUPjP]H12J0uPPQ1fPUQ0=Q1`':CleQ0a21cb\E6AVvTO#r21cTOE6PPQ1fPUQ07Q2J+0|:0NC6RO=avyB1IvOo=Vv\5Vv#rCleQ0peFpFpP|PzP^Q1S#iRz/R{PPPk1Y~zQ0tC]DceQ0{P:E6P|%g`$1HP^Q0{#iR^/R{PPPk1Y~^%|`,wUC]Dcep+01Z/x7PnI0oH1CPfP9E6W0WWP:P9O2n2001000000121000000W0WVP:P9O2n2001000000121000000X0_X2PX3JX1HI1FXXDN91KP:P9H1EW0K1JX88N91Pc0:Q2@#mP@E6P:P9H1EW0K1JX78N91PXXDN91KWQWPW4WNZ0D<P9O1n0110201020111102P9PNP=P>O4bNbGWQWPP:P9O2n2001000000121000000bZc0@b4W{P9O1n200210100001021100011000bIb6WyP9O1n200210100001021100011000bIb6PRPFP>Q1YP:Q28PVDGX<PX:JX;HPEPWQ29Q1Y=9ZYVDR<,4XPEPWQ2;145<Q2=Q0bQ2>Q26/4aX88'>X78'>VD'4n0100000020000n0100000020001Q21DJeb=b[c09b4PrP9E6W0Xr|P:P9O2n2001000010121000000W0W~P:P9O2n2001000010121000000W0PoP9E6W0P:P9O2n2001000010121000000W0WpP:P9O2n2001000010121000000W0XL}P:P9O2n2001000010121103000W0Y08P:P9O2n2001000010121000000W0WvP:P9O2n2001000010121000000W0XiPZ0GJZ0MHL1gX[CY0?P:P9O2n10110I0102012110?105WZN<1jPRPFQ18PEPWQ0;$0?Q1;Q1<n0100000020001Q1=DkeWkP9O1Q1>$2VPRPFQ1:PYQ18Q15Q16'0RYPPP9AnCcQ:01U6H0BX2PX3JX1HQ1=PRPFPHPDQ1:10YVX2PX3JX1HQ18Q1bQ1_'0PPP9AnCpQ:01U6H0BRYX2PX3JX1HR}VDPHPRPFQ19PU1B94:0X:nX3JX1HP4P?O1K2CQ17P1Q1?Q1@1B=o:0XB2Q1A'0P9Q1BPHPpQ1D1BLwRL:0X:sQ1E'0[X1HQ1FP1Q1CQ0vB0XssLQ1E'0P9Q1GPJPrQ0}Q1HQ1H'^RL1B:0'0Q1J'0[X3JQ0zPPPU1B00,0L/0VX2P1^00RV1BqqRL'0Q1LPVPL1\H01\JqH0:Q1MH0:PfP9E6W0PfP9E6W0P:P9O2n2001000000120000000W0P@P9E6W0P:P9O2n2001000000120000000W0X2PX3JX1HN:1uPRPFP6P}Q1NP11B>o:0X=2PPP:PUAnCwQ-0]6ClQ1PP91BBc:0XApP11^@w1BApPPPAPUAnC0Q-0]6ClQ1R[P91^NrPHPq1BfqQ1U>1iCQR0$1Q:01U6RA91PfRpQ1WP6P>PdPeDH[[X1H1BNrPJPqQ1WP6Q2?P:PeDH\pX3JPPPNPUQ2<=nCQ-0]6ClPPPAQ1WP6Q2?Q1HP9DHX2PPEQ1OQ1W@0G79RN#g,=6Q1H/D7RpQ2?#_#iRe/R{RqPPQ1W>1iCQRQ$1Q:01U6@06~eRePUPNL0DX6E&2ARRN&1b0R0=y66Rr20ORNRdQ1hPpPqQ1g91PeDcXEMPdQ0qQ1KQ1I#iRM/R{R{PPB06U60Re1Y~MRMPeC]R~'0Rq'0Rp'0&2?RQ0qPpQ2MQ1KPqPmP{P~Q1kQ1mQ1jQ0EQ1iQ1oQ1pQ1qQ0IQ1nQ1sbRbabRH0rQ1ueQ1veQ1IPlH0qPP&1bQ:06U6RQQ1wPQC]X1G21^KePPPeQ1xPeC]eQ1IPlH0qFpFpPdB0NC60Q2C5av00z6Rv#g,=6Q1KP{PP1:AMRMPUPvL0DePd%gr,=6Q1KP{PPPMPUPrL0DeQ1U@0G7NQ1UP7PNPiH2]I0oH1CPfP9E6W0PfP9E6W0PfP9E6W0P:P9O2n2001000000121000000W0P:P9O2n2001000000121000000X0YX2PX3JX1HJ1]XXDN91KPRPFQ18PEPWg00A_$0?Q1;Q1<n0100000020001Q1=DkeY0;P9O1n10210110I01021110C11102b6c0IPiP9E6W0Y07P:P9O2n2001000010121000000W0WuP:P9O2n2001000010121000000W0WtP:P9O2n2001000010121000000W0XhPZ0FJZ0LHL1gbzPRPFQ0XPHQ09Q08Q0ZQ0[Q0\Q05&2^ZQ0cP:N:2>P:DJeWnY0>o"). Qed.

End Main.
