(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/example_large_fuzzer; the NOpen conjunct that keeps the path below TASK_SIZE, with its comment, adapted from projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 9 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITreeFO.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Export RelSpec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Nodes () := "I47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4aregK45stdpp9bitvector;definitions2bv01K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02K47Corelib4Init5Logic4True01I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8bytes_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes;iovec_bytesI46Stdlib5Lists4List7Forall200I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C47Corelib4Init9Datatypes3sndC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions;bv_unsignedC47Corelib4Init9Datatypes3fstC4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEI47Corelib4Init5Peano2le00K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z3mulC46Stdlib5Lists4List6concatC4ELinuxProcessSemantics?LinuxProcessSem5State<MAX_RW_COUNTK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes3nat00C47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC46Stdlib5Lists4List9nth_errorI4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import00C4ELinuxProcessSemantics?LinuxProcessSem5State=import_iovecsK4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import01C46Stdlib5Lists4List;Forall2_indK46Stdlib5Lists4List7Forall201K47Corelib4Init9Datatypes4list02K46Stdlib5Lists4List7Forall202K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesHcopy_iovecs_aux_bytes_inC4ELinuxProcessSemantics?LinuxProcessSem5State?copy_iovecs_auxC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4negbC4ELinuxProcessSemantics?LinuxProcessSem5State:access_okbK4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import02I4ELinuxProcessSemantics?LinuxProcessSem5State9iov_entry00C4ELinuxProcessSemantics?LinuxProcessSem5State@read_iovec_entryC56Stdlib6ZArith6BinInt1Z3minK47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes4list01K4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import03C56Stdlib6ZArith6BinInt1Z3ltbC4ELinuxProcessSemantics?LinuxProcessSem5State7IOV_MAXC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natC4ELinuxProcessSemantics?LinuxProcessSem5State?iovs_access_okbC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec@access_okb_of_leC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem;wa_unsignedC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula03I47Corelib4Init5Logic5False00C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalK4ELinuxProcessSemantics?LinuxProcessSem5State9iov_entry01C47Corelib4Init9Datatypes3appC46Stdlib5Lists4List9app_nil_rC56Stdlib6ZArith6BinInt1Z5min_lC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litK4ELinuxProcessSemantics?LinuxProcessSem5State9iov_entry02K4ELinuxProcessSemantics?LinuxProcessSem5State9iov_entry03C56Stdlib6ZArith4Znat5Nat2Z8inj_succC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z6ltb_geK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesBiovs_access_okb_ofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesBword_to_nat_of_natC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbI4ELinuxProcessSemantics?LinuxProcessSem5State9ProcInput00C4ELinuxProcessSemantics?LinuxProcessSem5StateAin_channel_readerI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupK47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry02C4ELinuxProcessSemantics?LinuxProcessSem2Fs9fs_lookupC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC4ELinuxProcessSemantics?LinuxProcessSem5State:init_modelK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry03K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry04K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry05C4ELinuxProcessSemantics?LinuxProcessSem5State5m_tidC6ELinuxProcessSemantics?LinuxProcessSem3Sys6Kernel4Fork@PID_MAX_ENVELOPEI4ELinuxProcessSemantics?LinuxProcessSem5State9SockState00K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry07K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry08K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry09K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry0:C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedI4ELinuxProcessSemantics?LinuxProcessSem5State9StreamEnd00K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry0;I4ELinuxProcessSemantics?LinuxProcessSem5State:EventfdCtx00K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry0<K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry0=I4ELinuxProcessSemantics?LinuxProcessSem5State8AnonFile00K4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry0>C4ELinuxProcessSemantics?LinuxProcessSem5State@m_channel_readerC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC4ELinuxProcessSemantics?LinuxProcessSem5State5in_fsC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqK47Corelib4Init9Datatypes:comparison02C4ELinuxProcessSemantics?LinuxProcessSem5State@m_tid_init_modelC4ELinuxProcessSemantics?LinuxProcessSem5State?m_fs_init_modelC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State@m_fds_init_modelC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4minvI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes7at_nodeK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node06C4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes:node_factsC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes7PerNode9facts_detK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00I4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00C47Corelib4Init5Logic3iffC4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputC6ELinuxProcessSemantics?LinuxProcessSem3Sys6Kernel4ForkDset_tid_address_specC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses>iff_TransitiveK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C47Corelib7Classes9Morphisms?eq_proper_proxyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_96C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesEset_tid_known_outcomeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree4respI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4eff0C4ELinuxProcessSemantics?LinuxProcessSem5State8with_tidC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes5stripK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes>strip_mkEffectC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes5nstepC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecEset_tid_fresh_outcomeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec6Ok_injC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes7PerNode=minv_with_tidK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node02C56Stdlib6ZArith6BinInt1Z5ldiffC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenBopen_ignored_flagsC46Stdlib5Lists4List2InC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes5nsafeC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei>path_has_slashC4ELinuxProcessSemantics?LinuxProcessSem2Fs8path_eqbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei;dotdot_pathC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes;bytes_at_inC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteI4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenEmodeled_open_flags_rdC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenBmodeled_open_flagsC45stdpp9bitvector;definitions4BvWfC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open;openat_specC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32C4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi:AT_FDCWD32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_56C47Corelib7Classes?RelationClasses;reflexivityC47Corelib7Classes?RelationClasses=iff_ReflexiveC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8PerNode2=AT_FDCWD32_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a2_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a1_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a0_siC4ELinuxProcessSemantics?LinuxProcessSem5State6in_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes>wa_unsigned_idC56Stdlib5Arith8PeanoNat3Nat9leb_spec0C4ELinuxProcessSemantics?LinuxProcessSem5State8path_maxC56Stdlib5Arith8PeanoNat3Nat3lebI4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result00C4ELinuxProcessSemantics?LinuxProcessSem5State=read_cstr_auxK4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesNread_cstr_aux_toolong_bytes_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes<bytes_in_appC4ELinuxProcessSemantics?LinuxProcessSem5State9read_cstrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes9facts_detC4ELinuxProcessSemantics?LinuxProcessSem5State<with_copyinsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec:open_readsC4ELinuxProcessSemantics?LinuxProcessSem5State9errno_retC4ELinuxProcessSemantics?LinuxProcessSem5State<ENAMETOOLONGC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecFopenat_toolong_outcomeC56Stdlib5Arith8PeanoNat3Nat6leb_leC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes6efferrC4ELinuxProcessSemantics?LinuxProcessSem5State6ENOENTC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi8dot_pathC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes;open_resultK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry06C47Corelib4Init5Logic7and_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesBstrip_with_copyinsK4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesFread_cstr_aux_bytes_inC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC46Stdlib9micromega;ZifyClasses9not_morphC56Stdlib5Arith8PeanoNat3Nat6leb_gtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecDopenat_empty_outcomeC4ELinuxProcessSemantics?LinuxProcessSem2Fs;path_eqb_eqC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8PerNode2>facts_open_outC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec8open_outC4ELinuxProcessSemantics?LinuxProcessSem5State8with_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_insertC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecBopenat_dot_outcomeC47Corelib4Init9Datatypes3orbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open>path_is_dirrefC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecCopenat_file_outcomeC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecEopenat_absent_outcomeK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite9read_specC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_63C5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7fd32_idC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8PerNode2=access_okb_wrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes=minv_fd_casesI47Corelib4Init5Logic2or00C4ELinuxProcessSemantics?LinuxProcessSem5State6EISDIRC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec@read_dir_outcomeC4ELinuxProcessSemantics?LinuxProcessSem6BvBase8len_wordC4ELinuxProcessSemantics?LinuxProcessSem2Fs9file_readC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Uaccess@delivered_writesC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem5State5EBADFC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MStateCZ_to_bv_bv_unsignedC4ELinuxProcessSemantics?LinuxProcessSem5State>rw_count_clampC4ELinuxProcessSemantics?LinuxProcessSem5StateDrw_count_clamp_smallC47Corelib5Lists7ListDef6firstnC47Corelib5Lists7ListDef5skipnC47Corelib4Init3Nat3minC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z8min_specK46Stdlib9micromega5Tauto8GFormula06C46Stdlib5Lists4List=length_firstnC4ELinuxProcessSemantics?LinuxProcessSem2FsCfile_read_unguardedC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8PerNode2Dwr_at_read_bytes_mapC4ELinuxProcessSemantics?LinuxProcessSem5State>read_bytes_mapC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics@ms_writable_byteC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecAread_file_outcomeC4ELinuxProcessSemantics?LinuxProcessSem5State7in_wmemC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes:in_wmem_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes@minv_update_fileC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesBread_ebadf_outcomeK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node01C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8PerNode3=iovs_ok_of_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes6iov_okC46Stdlib5Lists4List>Forall2_lengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8std_chanC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite;writev_specC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_66C47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9mod_smallC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite8iovcnt32C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesFimport_iovecs_bytes_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes9in_mem_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes=iovs_total_okC4ELinuxProcessSemantics?LinuxProcessSem5State:iovs_totalC4ELinuxProcessSemantics?LinuxProcessSem5State=gather_iovecsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes@gather_iovecs_okC4ELinuxProcessSemantics?LinuxProcessSem5StateFimport_iovecs_accessesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecHwritev_chan_zero_outcomeC47Corelib5Lists7ListDef3mapK4ELinuxProcessSemantics?LinuxProcessSem5State5event02K47Corelib4Init5Logic2or01C4ELinuxProcessSemantics?LinuxProcessSem5StateCiov_prefix_accessesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecCwritev_chan_outcomeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes;minv_readerK47Corelib4Init5Logic2or02C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap>mmap_modeled_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_noaccess_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@place_declined_bC4ELinuxProcessSemantics?LinuxProcessSem5State8m_kernelC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@mmap_noreserve_bC47Corelib4Init9Datatypes4andbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_off_aligned_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_anon_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapAmmap_plain_anon_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapEmmap_fixed_noaccess_bC56Stdlib6ZArith6BinInt1Z3lebC4ELinuxProcessSemantics?LinuxProcessSem5State:two_pow_64C4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC4ELinuxProcessSemantics?LinuxProcessSem5State;region_freeC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State<map_containsC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsI6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result00C6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude>check_ret_onlyC4ELinuxProcessSemantics?LinuxProcessSem5State6EINVALK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result03C6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<errno_ret_inC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_errnosK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result01K6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result02C5ELinuxProcessSemantics?LinuxProcessSem6Checks9Placement>linux_place_isC4ELinuxProcessSemantics?LinuxProcessSem5State6kb_thpC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapHmmap_noreserve_backed_okC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude:listNN_eqbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapAwith_mmap_backingC4ELinuxProcessSemantics?LinuxProcessSem5State;with_vmmapsK4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spC7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4MmapIcheck_mmap_fixed_overflowC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapCwith_mmap_destroyedC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapImmap_fixed_destroyed_nextC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapEwith_mmap_replacementC4ELinuxProcessSemantics?LinuxProcessSem5State=maps_subtractC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapMmmap_fixed_noaccess_span_nextC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_fixed_rw_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapGmmap_fixed_rw_budget_okC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_fixed_rw_nextC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapLmmap_fixed_rw_span_budget_okC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapGmmap_fixed_rw_span_nextC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapImmap_noreplace_noaccess_bC4ELinuxProcessSemantics?LinuxProcessSem5State6EEXISTC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapCmmap_noreplace_rw_bC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7PreludeKcheck_ret_only_no_unmodeledC7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4MmapVcheck_mmap_fixed_overflow_no_unmodeledC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes;mmap_safe_bC7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap:check_mmapI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes7vm_onlyC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node04K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node05K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node07K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node08C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap9check_brkC4ELinuxProcessSemantics?LinuxProcessSem3RunDspurious_refusal_cfgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2FO6FOCore@alloc_forced_cfgC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes:pure_inputC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes=nstep_brk_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes?check_brk_shapeK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node09C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes>nstep_mmap_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes@check_mmap_shapeK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node0:C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap<check_munmapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes@nstep_munmap_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesBcheck_munmap_shapeK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node0;C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm8Mprotect>check_mprotectC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesBnstep_mprotect_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesDcheck_mprotect_shape".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Definition areg (ms : machine_state) (r : bv 5) : word := reg_get (ms_regs ms) r.
Lemma in_a0_si : forall segs ms x8, in_arg (sys_input segs ms x8) 0 = areg ms 10.
Proof. reflexivity. Qed.
Lemma in_a1_si : forall segs ms x8, in_arg (sys_input segs ms x8) 1 = areg ms 11.
Proof. reflexivity. Qed.
Lemma in_a2_si : forall segs ms x8, in_arg (sys_input segs ms x8) 2 = areg ms 12.
Proof. reflexivity. Qed.
Lemma in_a3_si : forall segs ms x8, in_arg (sys_input segs ms x8) 3 = areg ms 13.
Proof. reflexivity. Qed.
Lemma in_a4_si : forall segs ms x8, in_arg (sys_input segs ms x8) 4 = areg ms 14.
Proof. reflexivity. Qed.
Lemma in_a5_si : forall segs ms x8, in_arg (sys_input segs ms x8) 5 = areg ms 15.
Proof. ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p'2g0000g000PO1g001Og002Vg0039S10g003WS11Q11Q11Q11Q11Q11g004<S12O1O1O1O1O1O1O1O1S13g004aQ13g005;f1g006YQ10g007<S14Q11Q12O1O1O1g007aQ14Q14Q14Q12O1O1O1O1g008?O3O2O2i202x8pB0120i212mspB0121i224segspB0122o").
Qed.
Lemma in_mem_si : forall segs ms x8, in_mem (sys_input segs ms x8) = ms_read_byte ms.
Proof. reflexivity. Qed.
Lemma in_wmem_si : forall segs ms x8, in_wmem (sys_input segs ms x8) = ms_writable_byte segs ms.
Proof. reflexivity. Qed.

Definition bytes_in (mp : word -> option byte) (a : Z) (bs : list byte) : Prop :=
  0 <= a /\ a + Z.of_nat (length bs) <= 2^64 /\
  forall i, (i < length bs)%nat -> mp (wa (a + Z.of_nat i)) = nth_error bs i.

Lemma ms_read_byte_mrd : forall segs ms a,
  ms_rom ms = seg_rom segs -> ms_read_byte ms a = mrd segs (ms_mem ms) a.
Proof. intros segs ms a H. unfold ms_read_byte, mrd. rewrite H. reflexivity. Qed.

Lemma bytes_at_in : forall segs ms a bs,
  ms_rom ms = seg_rom segs -> bytes_at segs (ms_mem ms) a bs -> bytes_in (ms_read_byte ms) a bs.
Proof.
  intros segs ms a bs Hrom (Ha & Hl & H). split; [lia|]. split; [lia|].
  intros i Hi. rewrite (ms_read_byte_mrd segs) by exact Hrom. apply H. exact Hi.
Qed.

Lemma bytes_in_app : forall mp a bs1 bs2,
  bytes_in mp a (bs1 ++ bs2) <-> bytes_in mp a bs1 /\ bytes_in mp (a + Z.of_nat (length bs1)) bs2.
Proof.
  intros mp a bs1 bs2. unfold bytes_in. rewrite length_app. split.
  - intros (Ha & Hl & H). repeat split; try lia.
    + intros i Hi. rewrite (H i) by lia. rewrite nth_error_app1 by lia. reflexivity.
    + intros i Hi. replace (a + Z.of_nat (length bs1) + Z.of_nat i) with (a + Z.of_nat (length bs1 + i)) by lia.
      rewrite (H (length bs1 + i)%nat) by lia. rewrite nth_error_app2 by lia. f_equal. lia.
  - intros ((Ha & Hl1 & H1) & (Ha2 & Hl2 & H2)). repeat split; try lia.
    intros i Hi. destruct (Nat.ltb_spec0 i (length bs1)).
    + rewrite nth_error_app1 by lia. apply H1. lia.
    + rewrite nth_error_app2 by lia. rewrite <- (H2 (i - length bs1)%nat) by lia. f_equal. f_equal. lia.
Qed.

Lemma bytes_in_cons : forall mp a b bs,
  bytes_in mp a (b :: bs) -> mp (wa a) = Some b /\ bytes_in mp (a + 1) bs.
Proof.
  intros mp a b bs H. change (b :: bs) with ([b] ++ bs) in H. apply bytes_in_app in H as [H1 H2].
  split; [|exact H2]. destruct H1 as (_ & _ & H1). specialize (H1 0%nat ltac:(cbn; lia)).
  rewrite Z.add_0_r in H1. exact H1.
Qed.

Lemma read_bytes_aux_bytes_in : forall bs mp a,
  bytes_in mp a bs -> read_bytes_aux mp (wa a) (length bs) = Some bs.
Proof.
  induction bs as [|b bs IH]; intros mp a H; [reflexivity|].
  apply bytes_in_cons in H as [Hb H]. cbn [read_bytes_aux length]. rewrite Hb.
  rewrite wa_succ, (IH _ _ H). reflexivity.
Qed.

Lemma word_to_nat_of_nat : forall n, Z.of_nat n < 2^64 -> word_to_nat (Z_to_bv 64 (Z.of_nat n)) = n.
Proof. intros. unfold word_to_nat. rewrite unsigned_lit by lia. lia. Qed.

Lemma read_bytes_map_bytes_in : forall bs mp a,
  bytes_in mp a bs -> Z.of_nat (length bs) < 2^64 ->
  read_bytes_map mp (wa a) (Z_to_bv 64 (Z.of_nat (length bs))) = Some bs.
Proof.
  intros bs mp a H Hl. rewrite read_bytes_map_eq. rewrite word_to_nat_of_nat by exact Hl.
  apply read_bytes_aux_bytes_in, H.
Qed.

Lemma read_cstr_aux_bytes_in : forall str fuel mp a,
  (length str < fuel)%nat -> ~ In (Z_to_bv 8 0) str ->
  (a + Z.of_nat (length str) < TASK_SIZE)%Z ->
  bytes_in mp a (str ++ [Z_to_bv 8 0]) ->
  read_cstr_aux mp (wa a) fuel = CstrOk str.
Proof.
  induction str as [|b str IH]; intros fuel mp a Hf Hnz Hlo H.
  - destruct fuel as [|fuel]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _).
    cbn [app] in H. apply bytes_in_cons in H as [Hb _].
    assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
    assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
    rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb. reflexivity.
  - destruct fuel as [|fuel]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _).
    cbn [app] in H. apply bytes_in_cons in H as [Hb H].
    cbn [length] in Hlo.
    assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
    assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
    rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb.
    assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
    { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
    rewrite Hne, wa_succ. rewrite (IH fuel mp (a + 1)); [reflexivity| cbn in Hf; lia | | lia |exact H].
    intro Hin. apply Hnz. right. exact Hin.
Qed.

Lemma read_cstr_aux_toolong_bytes_in : forall fuel str mp a,
  (fuel <= length str)%nat -> ~ In (Z_to_bv 8 0) str ->
  (fuel <> 0%nat -> a + Z.of_nat fuel <= TASK_SIZE)%Z ->
  bytes_in mp a str ->
  read_cstr_aux mp (wa a) fuel = CstrTooLong.
Proof.
  induction fuel as [|fuel IH]; intros str mp a Hf Hnz Hlo H; [reflexivity|].
  specialize (Hlo ltac:(lia)).
  destruct str as [|b str]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _). apply bytes_in_cons in H as [Hb H].
  assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
  assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
  rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb.
  assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
  { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
  rewrite Hne, wa_succ. rewrite (IH str mp (a + 1)); [reflexivity| cbn in Hf; lia | | intros _; lia |exact H].
  intro Hin. apply Hnz. right. exact Hin.
Qed.

Definition iovec_bytes (iovs : list (word * word)) : list byte :=
  flat_map (fun p => le8 (fst p) ++ le8 (snd p)) iovs.

Lemma read_u64_bytes_in : forall mp a v,
  bytes_in mp a (le8 v) -> read_u64 mp (wa a) = Some v.
Proof.
  intros mp a v H. unfold read_u64.
  pose proof (read_bytes_map_bytes_in _ _ _ H ltac:(rewrite length_le8; cbn; lia)) as R. rewrite length_le8 in R.
  change (Z.of_nat 8) with 8 in R. rewrite R. rewrite le_bytes_to_word_le8. reflexivity.
Qed.

Lemma wa_add : forall a (k : word), (wa a + k)%bv = wa (a + bv_unsigned k).
Proof. intros. rewrite <- (Z_to_bv_bv_unsigned k) at 1. unfold wa. apply lit_add_lit. Qed.

Lemma wa_unsigned_id : forall w : word, wa (bv_unsigned w) = w.
Proof. intros. unfold wa. apply Z_to_bv_bv_unsigned. Qed.

Lemma copy_iovecs_aux_bytes_in : forall iovs (bufs : list (list byte)) mp a,
  bytes_in mp a (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63) iovs bufs ->
  copy_iovecs_aux mp (wa a) (length iovs) = ImpOk iovs.
Proof.
  induction iovs as [|[b l] iovs IH]; intros bufs mp a H HF; [reflexivity|].
  inversion HF as [|iov bs iovs' bufs' [Hl Hlen] HF' E1 E2]; subst.
  cbn [iovec_bytes flat_map fst snd] in H. rewrite <- app_assoc in H.
  apply bytes_in_app in H as [H1 H]. apply bytes_in_app in H as [H2 H3].
  rewrite !length_le8 in H2. rewrite !length_le8 in H3.
  cbn [copy_iovecs_aux length]. unfold read_iovec_entry. rewrite (read_u64_bytes_in _ _ _ H1).
  rewrite !wa_add. change (bv_unsigned (8%bv : word)) with 8. change (bv_unsigned (16%bv : word)) with 16.
  replace (a + Z.of_nat 8) with (a + 8) in H2 by lia. rewrite (read_u64_bytes_in _ _ _ H2).
  cbn [snd] in Hl. subst l. rewrite unsigned_lit by lia.
  replace (2 ^ 63 <=? Z.of_nat (length bs)) with false by (symmetry; apply Z.leb_gt; lia).
  replace (a + Z.of_nat 8 + Z.of_nat 8) with (a + 16) in H3 by lia.
  unfold iovec_bytes in IH. rewrite (IH _ _ _ H3 HF'). reflexivity.
Qed.

Lemma iovs_access_okb_of : forall iovs (bufs : list (list byte)),
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs ->
  iovs_access_okb iovs = true.
Proof.
  intros iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  unfold iovs_access_okb in *. cbn [forallb fst snd]. rewrite IH, andb_true_r.
  cbn [snd] in Hl. subst l. cbn [fst] in Hb. rewrite unsigned_lit by lia. apply access_okb_of_le; [lia| exact Hb].
Qed.

Lemma import_iovecs_bytes_in : forall iovs (bufs : list (list byte)) mp a,
  bytes_in mp a (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs ->
  (1 <= length iovs <= 1024)%nat ->
  a + 16 * Z.of_nat (length iovs) <= TASK_SIZE ->
  Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT ->
  import_iovecs mp (wa a) (Z_to_bv 64 (Z.of_nat (length iovs))) = ImpOk iovs.
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g008[S11g002VS12g0039S13g003WS14Q14Q14Q14Q14Q14g004<S15O1O1O1S16O1S17O1O1S18O1S19O1S1:Q1:O2S1;O1S1<Q10Q10Q12Q13Q16O1O1S1=O1S1>O1S1?Q1:g009;Q1=O1S1@pB1000g009]S1Ag00:;S1Bf1f0g00;]S1Cf3O1O3g00=BS1DQ1;Q1>Q1;Q1>g00=`S1Eg00>;S1FQ1:g00>US1GQ1:Q1:f1O3g00?2S1HQ19g00?XS1Ig00@8S1JQ1=f0O2O1S1KO2O3S1LQ1Eg00@XS1MQ1Kg00A4S1Ng007aS1OQ14Q15O1O1S1PQ1Og007<S1QQ1QQ1QQ1QQ1QQ15O1O1O1O1O1S1RO1S1SO2S1TO2S1Ug00AQS1Vg00AmS1Wg00BJS1XQ19g00C4S1YQ1:Q1:f1O3O2Q1KO2g00CQS1ZO2O2O2i202bspB0120i213iovpB0121S1[f4f3O5Q1Eg00DIS1\g00DcS1]g00EBS1^O1Q1JQ1;f5O2S1_O2Q1\Q1_Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1]Q1^O1O1S1`O1S1aO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1bO2O2Q1VQ1Wf3g00EaS1cQ1OQ17O1S1dQ1IQ1JQ1;f6O2O1S1eO2O2Q1ZO2Q1VQ1IQ1JQ1=g00F>S1fQ1=f6O2O2O1g00FYS1gO2f4Q1Bf6f5Q1Cf8O1O3Q1EQ1Vg00GTS1hf6O2Q1EQ1VQ1Wf6Q1IQ1JQ1=Q1Cf9O1O2O1O2Q1NQ1PQ1OQ18O1S1iO2S1jO2g00H2S1kg00HQS1lf0Q1JQ1=Q1Cf:O1O2O2Q1FQ1@f9g00HiS1mQ1Wf8Q1If1O1O2O1O1g00JCS1nQ1=Q1Cf;O1f1O3O3pB1000i221ipB1122O2Q1Fg00JaS1og00K\S1pf8Q1mf7O1Q1HQ19Q1IQ1JQ1;f:O2O1O2O3g00LXS1qf:O1O3f0Q1VQ1hf8O2Q1EQ1VQ1Wf9Q1IQ1JQ1=Q1Cf<O1O2O1O2Q1jO2Q1kQ1lf0Q1JQ1=Q1Cf=O1O2S1rO2Q1FQ1@f<Q1mQ1Wf;Q1If1O1O2O1O1Q1nQ1=Q1Cf>O1f1O3O3pB1000pB1122O2Q1EQ1VQ1Wf:Q1IQ1rO1O2Q1jO2Q1kQ1lf0Q1JQ1=Q1Cf>O1O2O2Q1FQ1@f=Q1mQ1Wf<Q1If1O1O2O1O1Q1nQ1=Q1Cf?O1f1O3O3pB1000pB1122Q1FQ1oQ1pf<Q1mf;O1Q1HQ19Q1IQ1JQ1;f>O2O1O2O3Q1qf>O1O3f0Q1VQ1Wf<Q1IQ1JQ1=Q1Cf?O1O2O1O2Q1jO2Q1kQ1lf0Q1JQ1=Q1CfAO1O2O2Q1FQ1@f@Q1mQ1Wf?Q1If1O1O2O1O1Q1nQ1=Q1CfBO1f1O3O3pB1000pB1122g00MSQ1;Q1>Q1[Q1<Q1?Q1DQ1;Q1>Q1;Q1>Q1EQ1LQ1UO2pB0120pB0121S1sf1f0O5i234bufspB0123i244iovspB0124g00N3Q1;Q1>Q1sO3Q1;Q1>Q1<Q1?Q1EQ1FQ1:Q1GQ1:Q1:f3O3Q1HQ19Q1IQ1JQ1=f2O2O1S1tO2O3Q1EQ1MQ1tQ1TO2Q1VQ1WQ1XQ19Q1YQ1:Q1:f3O3O2Q1tO2Q1ZO2O2O2S1uQ1EQ1FQ1:Q1GQ1:Q1:f4O3Q1HQ19Q1IQ1JQ1=f3O2O1S1vO2O3S1wQ1EQ1MQ1vQ1TO2Q1VQ1WQ1XQ19Q1YQ1:Q1:f4O3O2S1xQ1vO2Q1ZO2O2S1yQ1DQ1;Q1>Q1[f3f2O5S1zQ1DQ1;Q1>Q1sf4f3O5Q1DQ1;Q1>Q1sg00NQS1{Q1;f7f5O3S1|Q1{Q1>f6f4O3S1}O5pB1000pB1000f0Q1FQ1:Q1GQ1:Q1:f6O3Q1HQ19Q1IQ1JQ1=f5O2O1O2O3S1~Q1EQ1MQ1IQ1JQ1=f6O2O1S20Q1TO2Q1VQ1WQ1XQ19Q1YQ1:Q1:f7O3O2Q20O2Q1ZO2O2S21Q1EQ1MQ1IQ1JQ1=f7O2O1S22Q1TO2S23Q1VQ1WQ1XQ19Q1YQ1:Q1:f8O3O2Q22O2Q1ZO2S24Q1DQ1;Q1>Q1[f7f6O5S25Q1DQ1;Q1>Q1sf8f7O5Q1DQ1;Q1>Q1sQ1{Q1;f;f9O3Q1{Q1>f:f8O3S26O5pB1000pB1000f0Q1MQ1IQ1JQ1=f9O2O1S27Q1TO2S28Q1VQ1WQ1XQ19Q1YQ1:Q1:f;O3O2Q1IQ1JQ1=f:O2O1O2Q1ZO2S29Q1DQ1;Q1>Q1[f:f9O5S2:Q1DQ1;Q1>Q1sf;f:O5g00O1Q1;Q1>Q1sf>f=f<f;g00OOQ1FQ1:Q1GQ1:Q1:f>O3Q1HQ19Q1IQ1JQ1=f=O2O1S2;O2O3Q1MQ2;Q1TO2f7f3O4f0O9i252IHpB0125i263_H0pB0126i272_HpB0127i282H2pB0128f1f0O2n2011000010121000000i291HpB0129i2:2H1pB012:f1f0O2n2111000010121000000pB0129i2;2l'pB012;i2<1lpB012<i2=1ypB012=i2>1xpB012>fAf@f<O9Q1DQ1;Q1>Q1sfAf@O5g00OjfBfAf@f?f>f0O6Q1FQ1og00Q\S2<f@Q1mf?O1Q1JQ1;fBO2O3Q1qfBO1O3g00RZS2=Q1AQ1IQ1JQ1;fCO2S2>O1S2?Q1AQ1FQ1og00S8S2@Q1og00SXS2Af0Q1XQ19Q1HQ19Q1OQ15O1O2S2BO2S2CO2Q2@Q1og00T5S2Dg00TSS2EQ1mfAO1Q1dO2O1g00ULS2Fg00VGS2GQ1og00WAS2HfBQ1mfAO1O2Q2@Q1oQ2DQ2Ef1g00X@S2IQ1XQ19f0O2Q1gO2O2O1Q2FQ1qQ1{Q1;g00X]S2JQ1:Q1:f1f0O4g00Y=S2KQ1;O1S2LO3O1S2Mn0100000020001S2NQ2Fg00Y]S2Oi2?4basei2@3lenn0112>00032112?12@0000n0100000020001S2PQ2@Q1oQ2Af0Q1XQ19Q1HQ19Q1hO2S2QO2S2RO2Q1qQ2LO1S2SQ2@Q1og00ZXS2Tg00[5S2Uf0O2Q2OQ2@Q1oQ2DQ2EQ1mfAO1Q1cQ1df0O2O2O1Q2FQ1oQ1oQ2<fBQ1mfAO1g00[kS2VQ1HQ19Q1IQ1JQ1;fDO2O1S2WO2O1O3Q2@Q1og00\fS2Xf0O1Q1qf0O1Q2Fn0100000020000S2YQ2FQ2On0112>0003101240000S2Zn0100000020001n0100000020001n0100000020001n0100000020101Q1qfDO1O3i2A1zpB012AQ2=Q1AQ1OQ15O1Q1AQ1FQ1oQ2@Q1oQ2AQ2Wf0O2S2[Q2PQ2@Q1oQ2AQ2WQ2RO2Q2SQ2@Q1oQ2TQ2UQ2WO2Q2OQ2@Q1oQ2DQ2EQ1mfAO1Q1cQ1dQ2WO2O2O1Q2FQ2Zn0100000020001n0100000020001S2\n0100000020001n0100000020101Q1qfDO1O3pB012AQ2=Q1AQ1hQ1AQ1FQ1oQ2@Q1oQ2AQ2WQ1OQ15O1O2S2]Q2PQ2@Q1oQ2[Q2SQ2\n0100000020001n0100000020101Q1qfDO1O3pB012Ag00]dQ2?Q1OQ15O1O2g00^FS2^Q1FQ1AQ2?Q1OQ15O1O3Q2AQ2?Q1OQ15O1O2O2Q2]Q2@Q2^Q1FQ1AQ1IQ1JQ1;fEO2S2_O1S2`Q1OQ15O1O3Q1FQ1oQ2@Q1of1Q2@Q1oQ2DQ2EQ1mfDO1Q1dO2S2aO1S2bQ2FQ2GQ1oQ2HfEQ1mfDO1O2Q2NQ2FQ2On0112>00032112?12@0000n0100000020001Q2@Q1oQ2AQ1IQ1JQ1;fGO2S2cO1S2dQ1hO2S2eQ2SQ2@Q1oQ2TQ2UQ2dO2Q2OQ2@Q1oQ2DQ2EQ1mfDO1Q1cQ1dQ2dO2O2O1Q2FQ1oQ1oQ2<fEQ1mfDO1Q2VQ1HQ19Q2dO2O1O3Q2YQ2FQ2On0112>0003101240000n0100000020001n0100000020001n0100000020001n0100000020101Q1qfGO1O3f1Q1FQ1AQ1IQ1JQ1;fFO2O1Q1OQ15O1O3S2fg00^iS2gQ2@Q2bg00_ES2hQ2=Q2@g00_eS2iQ2@Q1FQ2@Q2Df0O1Q2hO3i2B1bpB012BS2jg004aS2kQ2@Q2hO2S2lQ2ag00`ES2mQ1mfDO1Q1dg00b1S2nQ1EQ1\Q1]Q1^O1Q2cO2S2oQ1\Q2cQ1bO2S2pO2Q1EQ1VQ1OQ15O1Q2dO2S2qQ1VQ2dQ1OQ14Q14Q14Q14Q18O1O1O1O1S2rO1S2sO2S2tO2S2ug00bXS2vQ2oQ2pQ2qQ2tg00cAS2wQ1kQ1AQ1\Q1IQ1Vg00cfS2xQ1]Q1^O1Q1OQ15O1Q2kQ1AQ1OQ15O1O2S2yQ2cQ2dQ2kQ1AQ2dO2S2zO<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ2cQ2dQ2zQ1bQ2sQ2kQ1AQ2sO2S2{O<O6fAO4S2|Q2ug00dHS2}Q1JQ1=Q1fQ1=fGO2O2S2~O1S30Q1VQ1hQ1IQ2~O1O2S31Q2}Q1JQ1;fIO2S32O1S33Q1VQ1hQ1IQ32O1S34O2S35Q2Kg00dmS36O1Q10Q36O1g00eYS37Q1AO1g00f7S38Q1AO1g00fUS39g00g9S3:Q1AO1g00gdS3;g00hCS3<Q3<g00hcS3=g00iCS3>Q1Ag00inS3?Q1AQ1hO2S3@g00jQS3AQ3?Q1AQ1dO2S3BO4g00k8S3CO7g00kXQ3:Q1AO1Q3=O2S3Dg00l:f0f2Q2kQ2@Q2iO2Q1FQ2@g00llf0f2O2Q2iO3dg00mXQ1AQ1hf1O3O4S3Ei2C4__ffpB212Ci2D8__varmappB212Di2E5__witpB212EQ1VQ1hQ1dO2f0i2F7__arithpB212Fi2G5cstr0pB212Gi2H4cstrpB212Hi2I3Hn0pB212IQ2=Q1AfDQ1AQ1VQ1Wf0Q1dO2Q1ZO2pB012AQ2|Q2uQ30Q31Q33Q35Q1AQ1AQ1AQ1{Q36g00n7S3Fg00ncS3GQ1Ag00oLS3HQ1Ag0105Q1Ag010VQ17O1O2S3Ig0114S3JQ1AQ1`O2S3KO3Q3GQ1AQ3JQ1AQ1]Q1^O1O2Q3JQ1AQ1^O2S3LO3S3MO3g011]S3NO2Q2KQ36O1O3Q10Q36O1g012IS3OQ1Ag012gS3PQ1Af2O2S3Qf1Q3PQ1Af3O2O4S3RQ38Q1AO1g013ES3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1Ag013iS3TQ1AQ1QQ15O1O2S3Ug014LS3VQ3?Q1AQ1OQ15O1O2S3WO4Q3CO7g0153S3XQ3<O1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1Ag015US3YQ1AQ3TQ1AQ15O2S3Zg0168S3[Q1AQ3BQ3UO3O3Q3AQ3TQ1AQ14Q15O1O2S3\O4Q3CO7Q3XQ3<O1Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3YQ1AQ3ZQ3BO3Q3AQ3\O4Q3CO7O8O8Q3DQ3EpB212CpB212DpB212Ei2J4__x1pB012Ji2K4__x2pB012Ki2L4__x3pB012LQ1AQ1AQ1AQ1FQ1Af2Q1OQ15O1O3Q1VQ1Wf1Q1cQ1df3O2S3]O2f2O2Q1VQ1Wf2Q1dO2f3O2pB1000pB1000pB112JpB112KpB112Lf0Q1IQ1JQ1;fKO2S3^O1S3_Q1ZfHf4fDO5pB212FpB212GpB212HpB212IQ1XQ19Q1mfDO1O2g016[S3`fDQ2|Q2uQ30Q31Q33Q35g018>S3aQ1PQ1iO2S3bQ1MQ1hQ1PO2S3cQ1VQ1hQ1iO2Q1MQ1hQ1jO2S3dpB1000S3epB1000S3fQ1VQ1hQ1PO2S3gg018fS3hg019BS3iQ1PQ1if1O3pB0000i2M2HapB012MS3jQ3gQ3hQ1VQ1hQ1jO2pB1000pB112MS3kf1Q2kg019fg01:LQ1hQ1PO2O2Q3ceS3lO1S3mQ3eQ1AQ1AQ1{Q36Q3FQ3GQ1AQ3HQ1AQ3IQ3JQ1AQ1aO2S3nO3Q3MO3Q3NO2Q2KQ36O1O3Q10Q36O1Q3OQ1AQ3Qf1Q37Q1AO1O4S3oQ38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3\Q3VQ3WO4Q3CO7Q3XQ3<O1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3@Q3AQ3ZO4Q3CO7S3pQ3XQ3<O1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3YQ1AQ3ZQ3[Q1AQ3BQ3\O3O3S3qQ3AQ3?Q1AQ1OQ14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q2rO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3rO2O4Q3CO7Q3XQ3<O1g01:mS3sQ3:Q1AO1Q3;Q3<Q3<Q3=Q3pQ39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3Zg01;QS3tg01<8S3uQ1AQ3?Q1AQ1PO2S3vQ19O3S3wO4Q3CO7S3xO7S3yO8O8S3zO8Q3DQ3EpB212CpB212DpB212EpB012JpB012KQ1AQ1AQ1FQ1Af1Q1OQ15O1O3Q1VQ1hf1O2S3{Q1VQ1Wf2Q3]O2Q3rO2Q1EQ1VQ1hf3O2Q1Mf3Q1jO2O2pB1000pB1000S3|pB1000pB112JpB112Kf0Q1IQ1JQ1;fNO2O1fKf7fBfGO5pB212Fi2N6__sat3pB212Ni2O6__sat2pB212OpB212NpB212GpB212HpB212IQ1EQ1VQ1hfDO2Q1MfDQ1jO2O2eO2O6O4O6O4Q1FQ2@Q2hQ2bO3g01<[S3}Q2@Q2hQ2@Q1FQ1oQ2@Q1of0Q2FQ2GQ1oQ2HfGQ1mfFO1O2Q2NQ2FQ2On0112>00032112?12@0000n0100000020001Q1qfIO1O3pB012BQ10Q1;Q1BfGfFQ1Cf0O1O3Q1DQ1;Q1>Q1[f1fIO5Q1EQ1\Q1]Q1^O1Q1JQ1;f2O2S3~O2Q1\Q3~Q1bO2O2Q1VQ1WfIQ1cQ1dQ1IQ1JQ1;f3O2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sf4fLO5Q1FQ1oQ2<fLQ1mfKO1Q1_O3Q1qf5O1O3Q1FQ1AQ1eQ1OQ15O1O3Q1FQ1oQ2GQ1oQ2HfNQ1mfMO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qf7O1O3i2P2E1pB112Pi2Q5HcopypB112Qi2R3HF'pB112RpB112Mi2S2HnpB112Si2T2HFpB112TpB1129fHQ1BfFfEQ1CQ2LO1O3Q1DQ1;Q1>Q1[Q2LfHO5S40Q1EQ1\Q1]Q1^O1Q1JQ1;Q2LO2S41O2S42Q1\Q41Q1bO2S43O2S44Q1VQ1WfHQ1cQ1dQ1IQ41O1S45O2O2Q1ZO2Q1DQ1;Q1>Q1sQ2LfKO5Q1FQ1oQ2<fKQ1mfJO1Q41O3Q2SO3Q1FQ1AQ45Q1OQ15O1O3Q2nQ1FQ1AQ1IQ1^O1Q1OQ15O1O3Q1FQ1AQ1hQ1OQ15O1O3S46Q2wQ1AQ1AQ1FQ1AO1Q1Af0pB012>Q1FQ1AO1Q1AQ1Ag01=7Q1FQ1Af1f0O3S47O1pB012=pB012>S48Q1IQ1^O1Q1Af0pB012>Q1hO1g01=US49Q1kQ1AQ1AQ1AQ1IQ1IQ1Af0pB012>Q1Af0pB012>Q1kQ2kQ1AQ1If0O1O2pB012>S4:Q1^Q1hQ2kQ1AQ1hO2O<Q1OQ15O1Q1OQ15O1Q2yO<f0O4Q46Q2nQ44Q1EQ1VQ1OQ15O1Q45O2S4;Q1VQ45Q2sO2S4<O2S4=Q2vQ42Q43Q4;Q4<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ1]Q1^O1Q1OQ15O1Q2yQ41Q45Q2kQ1AQ45O2S4>O<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ41Q45Q4>Q1bQ2sQ2{O<O6f5O4Q4=Q2}Q1JQ1=Q1fQ1=fPO2O2S4?O1Q1VQ1hQ1IQ4?O1O2Q2}Q41O1Q1VQ1hQ45O2p-0Q2KQ36O1Q10Q36O1Q37Q1AO1Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3@Q3VQ3WO4Q3CO7Q3XQ3<O1g01>:S4@Q3:Q1AO1Q3;Q3<Q3<Q3=f2O6O8Q3DQ3EpB212CpB212DpB212Ei2U4__p1pB012Up-0Q46f1pB1000pB112Uf0Q1FQ1oQ2GQ1oQ2HfRQ1mfQO1O2Q2NQ2FQ2On0112>00032112?12@0000S4AQ2SO3f4O2pB212FpB212GpB212HpB212Ii2V2E0pB212VpB012PpB012QpB012RpB012MpB012SpB012TpB0129Q1;Q11Q1:Q1:Q1<Q1BfKfJQ1CQ1{Q1;f1f0O3S4BO1O3Q1DQ1;Q1>Q1[Q1{Q1;f2f1O3S4CfMO5Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;f3f2O3S4DO2S4EO2Q1\Q4EQ1bO2O2Q1VQ1WfMQ1cQ1dQ1IQ1JQ1;Q1{Q1;f4f3O3S4FO2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sQ1{Q1;f5f4O3S4GfPO5Q1FQ1oQ2<fPQ1mfOO1Q1JQ1;Q1{Q1;f6f5O3S4HO2O3Q1qQ4HO1O3Q1FQ1AQ1IQ1JQ1;Q1{Q1;f7f6O3S4IO2O1Q1OQ15O1O3Q1FQ1oQ4AQ1qQ1{Q1;f8f7O3O1O3pB112PpB112QpB112RpB112MpB112SpB112TpB1129pB112<f0Q1:Q1:Q1<Q10Q1;Q1BfOfNQ1CQ1{Q1;Q2JQ1:Q1:f3f2O4S4Jf0O3O1O3Q1DQ1;Q1>Q1[Q1{Q1;Q2JQ1:Q1:f4f3O4S4Kf1O3fQO5Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q2JQ1:Q1:f5f4O4S4Lf2O3O2S4MO2Q1\Q4MQ1bO2O2Q1VQ1WfQQ1cQ1dQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:f6f5O4S4Nf3O3O2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:f7f6O4S4Of4O3fTO5Q1FQ1oQ2<fTQ1mfSO1Q1JQ1;Q1{Q1;Q2JQ1:Q1:f8f7O4S4Pf5O3S4QO2O3Q1qQ4QO1O3Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:f9f8O4S4Rf6O3O2O1Q1OQ15O1O3Q1FQ1oQ2GQ1oQ2HfVQ1mfUO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:f:f9O4S4Sf7O3O1O3pB112PpB112QpB112RpB112MpB112SpB112TpB1129f0Q1BfNfMQ1CQ1{Q1;Q2JQ1:Q1:f2f1O4Q2LO3S4TO1O3Q1DQ1;Q1>Q1[Q1{Q1;Q4JQ2LO3S4UfPO5Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q4KQ2LO3S4VO2S4WO2Q1\Q4WQ1bO2O2Q1VQ1WfPQ1cQ1dQ1IQ1JQ1;Q1{Q1;Q4LQ2LO3O2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sQ1{Q1;Q4NQ2LO3fSO5Q1FQ1oQ2<fSQ1mfRO1Q1JQ1;Q1{Q1;Q4OQ2LO3S4XO2O3Q1qQ4XO1O3Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q4PQ2LO3O2O1Q1OQ15O1O3Q1DQ1;Q1>Q1[Q1FQ1<f2Q1{Q1;Q2JQ1:Q1:f<f;O4S4YQ2LO3S4ZO3Q1FQ1?f2fZO3Q1FQ1oQ2GQ1oQ2HfZQ1mfYO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:f>f=O4S4[Q2LO3O1O3S4\pB1000pB1000f5Q1FQ1<Q2LQ1{Q1;Q4RQ2LO3S4]O3Q1FQ1?Q2KQ1>O1S4^fWO3Q1FQ1<Q2LQ1{Q1;Q2JQ1:Q1:f;f:O4S4_Q2LO3S4`O3Q3}Q1<Q2LQ1<Q10Q1;p-0f0Q3hg01>^S4an10112<00020020000000i2W1epB012Wg008?S4bQ4Zf0O6Q4ag01?;S4cQ1FQ1?Q4^fZO3Q4\pB112:f0O2pB212:i2X2H0pB012Xf1f0O2pB012:pB012XQ1;Q1>Q1<Q1?Q1uQ1EQ1wQ1yQ1zQ1FQ1<Q1{Q1;f6f4O3Q1{Q1;Q2JQ1:Q1:fFfEO4S4dQ2LO3O3Q1FQ1?Q1}fdO3Q1FQ1oQ2GQ1oQ2HfdQ1mfcO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:fHfGO4Q2LO3O1S4eO3pB1000pB1000pB1000f0Q1~Q21Q1EQ23Q24Q25Q1FQ1<Q1{Q1;f:f8O3Q1{Q1;Q2JQ1:Q1:fJfIO4Q2LO3O3Q1FQ1?Q26fhO3Q1FQ1oQ2GQ1oQ2HfhQ1mfgO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:fLfKO4Q2LO3O1O3pB1000pB1000pB1000f0Q28Q29Q2:Q1FQ1<Q1{Q1;f=f;O3Q1{Q1;Q2JQ1:Q1:fMfLO4Q2LO3O3Q1FQ1?Q1{Q1>f=f;O3fkO3Q1FQ1<Q1{Q1;f?f=O3Q1{Q1;Q2JQ1:Q1:fOfNO4Q2LO3O3g01?ZS4fQ1<Q1<Q1<Q10Q1;Q1<f0f?f0i2Y1pn10112<0002002012Y12<pB012WQ1{Q1;f@f>O3Q1{Q1;Q2JQ1:Q1:fPfOO4Q2LO3f0O6Q1FQ1<f>Q2LO3Q4fQ1<Q1;Q1<Q10Q1;Q1;f0fBf1n10112<0002002012Y12<pB012WQ1{Q1;fAf?O3Q1{Q1;Q2JQ1:Q1:fQfPO4S4gQ2LO3f1O6Q1FQ1;fAQ4gO3Q1FQ1;fBQ2JQ1:Q1:fRfQO4O3f0Q1FQ1;fCQ2JQ1:Q1:fSfRO4O3Q2=Q1;Q2JQ1:Q1:fTfSO4Q1;Q1FQ1<fCQ2LO3S4hQ1FQ1?Q1{Q1>fEfCO3fsO3S4iQ1FQ1:Q1GQ1:Q1:f2O3Q1HQ19Q1IQ1JQ1=fFO2O1O2O3Q1MQ1IQ1JQ1=fGO2O1S4jQ1TO2Q1VQ1WQ1xQ1IQ1JQ1=fHO2O1S4kO2Q1ZO2Q1DQ1;Q1>Q1[fHfGO5Q1FQ1oQ2GQ1oQ2HfwQ1mfvO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:f[fZO4S4lQ2LO3O1O3i2Z3HF2pB112Zi2[2HbpB112[i2\4HlenpB112\i2]2HlpB112]pB112:pB1000pB012YQ1FQ1<fBQ2LO3f0Q4hQ2=Q1<Q2LQ1<Q1FQ1?Q1{Q1>fFfDO3ftO3S4mQ1FQ1:Q1GQ1:Q1:Q2JQ1:Q1:fXfWO4O3Q1HQ19Q4jO2O3S4nQ1MQ4kQ1TO2S4oQ1VQ1WQ1XQ19Q1YQ1:Q1:Q2JQ1:Q1:fZfYO4O3O2Q1IQ1JQ1=fIO2O1S4pO2Q1ZO2S4qQ1DQ1;Q1>Q1[f4fHO5Q1FQ1oQ2GQ1oQ2HfxQ1mfwO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:f\f[O4Q2LO3S4rO1O3pB112ZpB112[pB112\pB112]pB112:pB012<Q4if0Q4mQ3}Q1?Q1{Q1>fGfEO3Q1?Q1FQ1:Q1GQ1:Q1:Q2JQ1:Q1:fYfXO4O3Q1HQ19Q4kO2O3Q1MQ4pQ1TO2Q1VQ1WQ1XQ19Q1YQ1:Q1:Q4lO3O2Q1IQ1JQ1=fJO2O1O2Q1ZO2Q1DQ1;Q1>Q1[Q2LfIO5Q1FQ1oQ2GQ1oQ2HfyQ1mfxO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:f]f\O4Q2LO3S4sO1O3pB112ZpB112[pB112\pB112]pB012<Q4nQ4oQ4qQ40Q3}Q1?Q1{Q1>fKfIO3S4tQ1?Q1DQ1;Q1>Q1[Q4sf0O5Q1VQ1IQ1JQ1=Q1fQ1=f1O2O2O1Q1gO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:f_f^O4Q2LO3f2O5Q1FQ1oQ2GQ1oQ2Hf|Q1mf{O1O2S4uQ2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:f`f_O4Q2LO3O1O3pB112Ri2^4HmaxpB112^pB112TpB0123Q1DQ1;Q1>Q1[Q4rQ4tO5Q1VQ1IQ1JQ1=Q1fQ1=Q1{Q1>fLfJO3O2O2O1Q1gO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:f^f]O4Q2LO3Q1{Q1>fMfKO3O5Q2Hf{Q1mfzO1O2Q2GQ2kQ2Gf0O2Q1FQ2GQ4uf0O3Q2GQ1FQ2GQ2Hf~Q1mf}O1O2f0O3Q1FQ1oQ2GQ1of1Q2MQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:fcfbO4Q2LO3O1S4vO3Q1FQ1oQ2GQ1of2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:fdfcO4Q2LO3O1S4wO3pB112Qi2_2ErpB112_f1Q1:Q1:Q1FQ2GQ2Hp+01BQ1mp+01AO1O2g01@7S4xf1f0O2O3Q1FQ1oQ1qQ4TO1Q1qQ1{Q1;Q2JQ1:Q1:fffeO4Q2LO3O1O3Q4fQ1oQ1:Q1oQ1oQ1:f0Q10Q1;Q1:f0f4Q11Q1:Q1:Q1:f1f0n200112Y00012012B12Bn10112<0002002012Y12<f3f3n011220003111240000pB012WQ1qQ4UO1Q1qQ1{Q1;Q2JQ1:Q1:fgffO4Q2LO3O1f0O6Q1FQ1:f2ffO3Q4fQ1oQ1:Q1oQ1oQ1:f0Q10Q1;Q1:f0f6Q11Q1:Q1:Q1:f1f1n200112Y00012012B12Bn10112<0002002012Y12<f5f5n011220003111240000pB012WQ1qQ4VO1Q1qQ1{Q1;Q2JQ1:Q1:fhfgO4Q2LO3O1f1O6Q1FQ1:f4fhO3Q1FQ1:f5fiO3Q3}Q1:f6Q1:Q1Bp+01Hp+01GQ1CQ1{Q1;Q2JQ1:Q1:f0fjO4Q2LO3O1O3Q1DQ1;Q1>Q1[Q1{Q1;Q2JQ1:Q1:f1fkO4Q2LO3Q1{Q1>f[fYO3O5Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q2JQ1:Q1:f2flO4Q2LO3O2S4yO2Q1\Q4yQ1bO2O2Q1VQ1Wp+01JQ1cQ1dQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:f3fmO4Q2LO3O2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:f4fnO4Q2LO3Q1{Q1>f^f\O3O5Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:f5foO4Q2LO3O2O1Q1OQ15O1O3Q1FQ1:Q1GQ1:Q1:Q2JQ1:Q1:f6fpO4O3Q1HQ19Q1IQ1JQ1=f`O2O1S4zO2O3Q1VQ1WQ1XQ19Q1YQ1:Q1:Q2JQ1:Q1:f7fqO4O3O2Q1IQ1JQ1=faO2O1O2Q1ZO2Q1FQ1:f>frO3Q1FQ1oQ2@Q1oQ2DQ2Ef@Q2IQ1XQ19f?O2Q1gO2O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:f@f?O4S4{Q2LO3S4|O1n0100000020001Q1qQ1{Q1;Q2JQ1:Q1:f9fsO4Q2LO3O1O3pB1000pB112[pB112]pB112PpB112RpB112MpB112SpB112TpB1129pB012BQ1Bp+01Gp+01FQ1CQ1{Q1;Q2JQ1:Q1:f6fiO4Q2LO3O1O3Q1DQ1;Q1>Q1[Q1{Q1;Q2JQ1:Q1:f7fjO4Q2LO3Q1{Q1>fZfXO3O5Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q2JQ1:Q1:f8fkO4Q2LO3O2S4}O2Q1\Q4}Q1bO2O2Q1VQ1Wp+01IQ1cQ1dQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:f9flO4Q2LO3O2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:f:fmO4Q2LO3Q1{Q1>f]f[O3O5Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:f;fnO4Q2LO3O2O1Q1OQ15O1O3Q1FQ1:Q1GQ1:Q1:Q2JQ1:Q1:f<foO4O3Q1HQ19Q1IQ1JQ1=f_O2O1O2O3Q1VQ1WQ1XQ19Q1YQ1:Q1:Q2JQ1:Q1:f=fpO4O3O2Q4zO2Q1ZO2Q1FQ1:f=fqO3Q3}Q1:f>Q1:Q1Bp+01Qp+01PQ1CQ1{Q1;Q2JQ1:Q1:f@f0O4Q2LO3O1O3Q1VQ1Wp+01QQ1cQ1dQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:fAf1O4Q2LO3O2O1O2O2Q1ZO2Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q2JQ1:Q1:fBf2O4Q2LO3O2S4~O2Q1\Q4~Q1bO2O2Q1DQ1;Q1>Q1[Q1{Q1;Q2JQ1:Q1:fCf3O4Q2LO3Q1{Q1>fffdO3S50O5Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:fDf4O4Q2LO3Q1{Q1>fgfeO3O5Q1FQ1:Q1GQ1:Q1:Q2JQ1:Q1:fEf5O4O3Q1HQ19Q1IQ1JQ1=fhO2O1O2O3Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:fFf6O4Q2LO3O2O1Q1OQ15O1O3Q1VQ1WQ1XQ19Q1YQ1:Q1:Q2JQ1:Q1:fGf7O4O3O2Q1IQ1JQ1=fjO2O1S51O2Q1ZO2Q1FQ1oQ2@Q1oQ2DQ2EfHQ2IQ1XQ19fGO2Q1gO2O2O1Q2FQ4en0100000020001Q1qQ1{Q1;Q2JQ1:Q1:fHf8O4Q2LO3O1O3pB112[pB112PpB112]pB112RpB112TpB112SpB112MpB1129pB012<Q1Bp+01Pp+01OQ1CQ1{Q1;Q2JQ1:Q1:f?f>O4Q2LO3O1O3Q1VQ1Wp+01PQ1cQ1dQ1IQ1JQ1;Q4|O2O1O2O2Q1ZO2Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q2JQ1:Q1:fAf@O4Q2LO3O2S52O2Q1\Q52Q1bO2O2Q1DQ1;Q1>Q1[Q1{Q1;Q2JQ1:Q1:fBfAO4Q2LO3Q1{Q1>fefcO3O5Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:fCfBO4S53Q2LO3Q50O5Q1FQ1:Q1GQ1:Q1:Q2JQ1:Q1:fDfCO4O3Q1HQ19Q1IQ1JQ1=fgO2O1O2O3Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:fEfDO4Q2LO3O2O1Q1OQ15O1O3Q1VQ1WQ1XQ19Q1YQ1:Q1:Q4dO3O2Q1IQ1JQ1=fiO2O1O2Q1ZO2Q2=Q1:Q1HQ19Q51O2S54Q1:Q1Bp+01Yp+01XQ1CQ1{Q1;Q2JQ1:Q1:fHf0O4Q2LO3O1O3Q1DQ1;Q1>Q1[Q1{Q1;Q2JQ1:Q1:fIf1O4Q2LO3Q1{Q1>flfjO3O5Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q2JQ1:Q1:fJf2O4Q2LO3O2S55O2Q1\Q55Q1bO2O2Q1VQ1Wp+01[Q1cQ1dQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:fKf3O4Q2LO3O2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:fLf4O4Q2LO3Q1{Q1>fofmO3O5Q1FQ2GQ2Hp+01^Q1mp+01]O1O2Q4xfMf5O2O3Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:fNf6O4Q2LO3O2O1Q1OQ15O1O3Q1FQ1oQ2@Q1oQ2DQ2EfOQ2IQ1XQ19f7O2Q1gO2O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:fOf7O4Q2LO3O1S56n0100000020001Q56O3pB112PpB112_pB112RpB112MpB112SpB112TpB1129pB012;Q1Bp+01Xp+01WQ1CQ1{Q1;Q2JQ1:Q1:fGQ54O4Q2LO3O1O3Q1DQ1;Q1>Q1[Q1{Q1;Q2JQ1:Q1:fHQ1HQ19Q1IQ1JQ1=fkO2O1O2O4Q2LO3Q1{Q1>fkfiO3O5Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q2JQ1:Q1:fIQ1HQ19Q1IQ1JQ1=flO2O1O2O4Q2LO3O2S57O2Q1\Q57Q1bO2O2Q1VQ1Wp+01ZQ1cQ1dQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:fJQ1HQ19Q1IQ1JQ1=fmO2O1O2O4Q2LO3O2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:fKQ1HQ19Q1IQ1JQ1=fnO2O1O2O4Q2LO3Q1{Q1>fnflO3O5Q1FQ2GQ2Hp+01]Q1mp+01\O1O2Q4xfLQ1HQ19Q1IQ1JQ1=foO2O1O2O2O3Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q2JQ1:Q1:fMQ1HQ19Q1IQ1JQ1=fpO2O1O2O4Q2LO3O2O1Q1OQ15O1O3Q2=Q1AQ1IQ1JQ1=fqO2O1S58Q1AQ1FQ1oQ2@Q1oQ2DQ2EfOQ2If0Q1gO2O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:fOQ1HQ19Q1IQ1JQ1=frO2S59O1S5:O2O4Q2LO3O1S5;n0100000020001Q5;O3pB012AQ1DQ1;Q1>Q1[Q1FQ1<f2Q2LO3Q1FQ1?f2fsO3Q1FQ1oQ2@Q1oQ2DQ2EfSQ2IQ1IQ1JQ1=fvO2O1S5<Q1gO2O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:fSQ1HQ19Q5<O2O4Q2LO3S5=O1S5>n0100000020001Q5>O3pB1000pB1000fVQ1FQ1<Q2LQ2LO3S5?Q1FQ1?Q4^fpO3Q5?Q1FQ1?Q4^frO3f0Q1FQ1?Q4^fsO3Q3}Q1?Q4^Q1?Q1FQ1oQ2@Q1oQ2DQ2EfTQ2IQ1IQ1JQ1=fwO2O1S5@Q1gO2O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:fTQ1HQ19Q5@O2O4Q2LO3S5AO1S5Bn0100000020001Q5BO3pB012<Q3}Q1?Q4^Q1?Q1DQ1;Q1>Q1[Q5AQ1{Q1>fwf0O3O5Q1VQ1IQ1JQ1=Q1fQ1=Q1{Q1>fxf1O3O2O2O1Q1gO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:fVQ1HQ19Q1IQ1JQ1=fyO2O1O2O4Q2LO3Q1{Q1>fyf2O3O5Q1DQ1;Q1>Q1[Q2Lf3O5Q1FQ1oQ2@Q1oQ2DQ2EfXQ2IQ1IQ1JQ1=f{O2O1S5CQ1gO2S5DO2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:fXQ1HQ19Q5CO2O4Q2LO3S5EO1S5Fn0100000020001Q5FO3pB112ZpB112RpB112^pB112Ti2`5bufs'pB012`Q1DQ1;Q1>Q1[Q5=Q1{Q1>fvQ4^O3O5Q1VQ1IQ1JQ1=Q1fQ1=Q1{Q1>fwQ4^O3O2O2O1Q1gO2Q1DQ1;Q1>Q1sQ1{Q1;Q2JQ1:Q1:fUQ1HQ19Q1IQ1JQ1=fxO2O1O2O4Q2LO3Q1{Q1>fxQ4^O3O5Q1DQ1;Q1>Q1[Q2LQ4^O5Q3}Q1>g01A1Q1=fzQ2KQ1=O1O3Q1>Q1VQ1KQ1gO2pB012<f2fzg01ANQ1=fzO2O6Q1VQ1IQ1JQ1=fzO2O1Q1gO2Q2=Q1AQ5CQ1AQ1FQ1oQ2@Q1oQ2DQ2EfYf0O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:fYQ1HQ19Q1IQ1JQ1=f|O2S5GO1S5HO2O4Q2LO3O1S5In0100000020001Q5IO3pB012AQ2=Q2@Q2iQ2@Q1FQ1oQ2@Q1oQ2Df0O1Q2FQ5In0100000020001Q5IO3pB012BQ2kQ1oQ5FO2Q2EfXQ5CO2Q2mfXQ5CQ2nQ1EQ1\Q1]Q1^O1Q1JQ1;Q5EO2S5JO2S5KQ1\Q5JQ1bO2S5LO2Q1EQ1VQ1OQ15O1Q1IQ5JO1S5MO2S5NQ1VQ5MQ2sO2S5OO2S5PQ2vQ5KQ5LQ5NQ5OQ2wQ1kQ1AQ1\Q1IQ1VQ2xQ1]Q1^O1Q1OQ15O1Q2yQ5JQ5MQ2kQ1AQ5MO2S5QO<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ5JQ5MQ5QQ1bQ2sQ2{O<O6f>O4S5RQ5PQ2}Q5GO1S5SQ1VQ1hQ5HO2S5TQ2}Q1JQ1;Q1{Q1;Q2JQ1:Q1:fZQ1HQ19Q1IQ1JQ1=f}O2O1O2O4Q2LO3O2S5UO1S5VQ1VQ1hQ1IQ5UO1O2S5WQ3aQ1PQ1SO2S5XQ3cQ1VQ1hQ1SO2Q1MQ1hQ1TO2pB1000S5YpB1000S5ZQ3gQ3hQ3iQ1PQ1Sf1O3pB0000pB012MS5[Q3gQ3hQ1VQ1hQ1TO2pB1000pB112MS5\Q3mQ5YQ1AQ2KQ36O1Q10Q36O1Q3PQ1Af1O2S5]Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q3pQ3XQ3<O1Q3pO8Q3DQ3EpB212CpB212DpB212EpB012JQ1AQ1VQ1hf0O2S5^Q3{pB1000pB112Jf0Q1IQ1JQ1=p+01CO2O1S5_f5O2pB212FpB212NpB212OpB212NpB212GpB212HpB212IfAO4O6Q5Dg01AlQ5CQ1gQ5RQ5PQ5SQ5TQ5VQ5WQ5XQ5ZQ5[Q5\Q3mQ5YQ1AQ1AQ2KQ36O1Q10Q36O1Q3oQ38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3ZQ3AQ3\O4Q3CO7S5`Q3XQ3<O1Q5`O8Q3DQ3EpB212CpB212DpB212EpB012JpB012KQ1AQ1AQ1Vf0f1O2S5aQ1Vf1f2O2S5bpB1000pB112JpB112Kf0Q1gQ5_f7O3pB212FpB212NpB212OpB212NpB212GpB212HpB212IO3O6pB212^pB012ZpB012RpB012^pB012Tftf1f:fYf7f[O:ftf0O6pB212XpB012:pB012Xf1f0O2pB012:pB012XQ1;Q1>Q1<Q1?Q1uQ1DQ1;Q1>Q1[f2f1O5Q1FQ1<Q1{Q1;f5f3O3Q2LO3Q1FQ1?Q1{Q1>f5f3O3f|O3Q1FQ1<Q1|Q2LO3Q3}Q1<Q1{Q1;f8f6O3Q1<Q10Q1;p-0f0Q4aQ3hn10112<00020020000000pB012WQ4bQ2Lf0O6Q4aQ4cQ1FQ1?Q1{Q1>f8f6O3p+01@O3Q1EQ1FQ1:Q1GQ1:Q1:f:O3Q1HQ19Q27O2O3Q1EQ28Q1VQ1WQ1XQ19Q1YQ1:Q1:f:O3O2Q27O2Q1ZO2O2O2Q1DQ1;Q1>Q1[f9f8O5Q1FQ1oQ2@Q1oQ2DQ2EfaQ2IQ1IQ1JQ1=p+01EO2O1S5cQ1gO2O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:faQ1HQ19Q5cO2O4Q2LO3O1S5dn0100000020001Q5dO3pB112:pB112Xi2a2H3pB112af0O2pB212XpB0128f1f0f3f2O4pB012apB0128pB012:pB012XpB012;pB012<pB012=pB012>f5f4f3f2f1f0O6i2b2l0n3001312<12b0000102016112>12=12<12;000000Q1<Q1?Q1FQ1<f1Q2LO3Q1FQ1?f1frO3Q1FQ1oQ2@Q1oQ2DQ2EfRQ2IQ1IQ1JQ1=fuO2O1S5eQ1gO2O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:fRQ1HQ19Q5eO2O4Q2LO3O1S5fn0100000020001Q5fO3pB1000pB1000pB012<pB012<Q2LfoO2f0Q2kQ1<Q2LO2Q2kQ1?fpO2O2pB212XQ1XQ19Q1HQ19Q58O2S5gO2g01BKS5hQ58Q2nQ1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q2JQ1:Q1:fNQ5gO4Q2LO3O2S5iO2S5jQ1\Q5iQ1bO2S5kO2Q1EQ1VQ1OQ15O1Q1IQ5iO1S5lO2S5mQ1VQ5lQ2sO2S5nO2S5oQ2vQ5jQ5kQ5mQ5nQ2wQ1kQ1AQ1\Q1IQ1VQ2xQ1]Q1^O1Q1OQ15O1Q2yQ5iQ5lQ2kQ1AQ5lO2S5pO<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ5iQ5lQ5pQ1bQ2sQ2{O<O6f4O4Q5oQ2}Q59O1Q1VQ1hQ5:O2Q2}Q1JQ1=Q1fQ1=Q1{Q1>fsfqO3O2O2S5qO1Q1VQ1hQ1IQ5qO1O2Q2}Q1JQ1;Q1{Q1;Q2JQ1:Q1:fQQ1HQ19Q1IQ1JQ1=ftO2O1O2O4Q2LO3O2S5rO1Q1VQ1hQ1IQ5rO1O2Q5XQ5ZQ5[Q5\Q3bQ3fQ3jQ3kQ3mQ3ef4Q3lO1Q5YQ1AQ2KQ36O1Q10Q36O1Q5]Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q3pQ3XQ3<O1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3ZQ3tQ3uQ1AQ3vQ13Q1RO1O3O4Q3CO7Q3XQ3<O1Q3yO8O8Q3DQ3EpB212CpB212DpB212EpB012JQ1AQ5^Q1Mf1Q1TO2Q1EQ1VQ1hf2O2Q1Mf2Q1jO2O2pB1000pB1000pB112Jf0Q5Hf9fcO3pB212Fi2c6__sat5pB212cpB212NpB212OpB212Ni2d6__sat4pB212dpB212ci2e5cstr1pB212epB212GpB212HpB212IO2O6pB012PpB012_pB012RpB012MpB012SpB012TpB0129fFf2f7f4f5f6f3fEf1O=Q1FQ1oQ2@Q1oQ2DQ2EfGQ2IQ1XQ19fFO2Q1gO2O2O1Q2FQ1qQ1{Q1;Q2JQ1:Q1:fGfFO4Q2LO3O1S5sn0100000020001Q5sO3epB012[pB012PpB012]pB012RpB012TpB012SpB012MpB0129frf0f8f5f6f7f4f2f3f1O>pB012XpB012[pB012]pB012PpB012RpB012MpB012SpB012TpB0129fjf0fgf=fefdf;fafAf?O>pB012Xf0O1pB212Xf0O1pB212XpB012QpB012_pB012;i2f2b'pB012ff1f0O2Q1FQ2GQ2Hf}Q1mf|O1O2S5tg01D2O3Q1FQ1oQ2FQ1qQ1{Q1;Q2JQ1:Q1:fbfaO4Q2LO3O1S5uO3Q3}Q1oQ2FQ1oQ1op-0f0Q4aQ3hQ4an011220003101240000pB012WQ4bQ4vf0O6Q4aQ4cQ1FQ1oQ2FQ4wO3f0O2pB212XpB012QpB012_Q1FQ2GQ5tg01DlO3Q1FQ1oQ2OQ5uO3Q3}Q1oQ2OQ1oQ1op-0f0Q4aQ4aQ3hn011220003101240000pB012WQ4bQ4vf0O6Q4aQ4cQ1FQ1oQ2OQ4wO3f0O2pB212XpB012QpB012_n0112201032112?12@0101f0fYO2pB212_pB2122pB012RpB012^pB012Tfyf5fXfrfUO9pB012ZpB012[pB012\pB012]fuf0O6pB212:i2g2E3pB012gfDf0O6pB212:pB012XfDf0O6pB212Xi2h2E2pB012hf0O1pB212Xf0O1pB212XpB012hf1f0f8f4f3f2O6pB012:pB012XpB012ZpB012[pB012\f1f0O2n2011000010121000000pB012XpB012]f1f0O2n2111000010121000000pB012XpB012`i2i5iovs'pB012ipB0120pB0121f5f4f3f2f1f0O6n3001312<12b0000102016112>12=12<12;000000Q1<Q1?Q1FQ1<f1Q4`O3Q1FQ1?f1fYO3Q1FQ1oQ2GQ1oQ2HfYQ1mfXO1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q2JQ1:Q1:f=f<O4Q2LO3O1O3pB1000pB1000pB012<pB012<Q4]fVO2f0Q2kQ1<Q1{Q1;Q4SQ2LO3O2Q2kQ1?fWO2O2pB212XpB012PpB012QpB012RpB012MpB012SpB012TpB0129Q1;Q1<Q1BfRfQQ1CQ1{Q1;Q4NQ4BO3O1O3Q1DQ1;Q1>Q1[Q1{Q1;Q4OQ4CO3fTO5Q1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q4PQ4DO3O2S5vO2Q1\Q5vQ1bO2O2Q1VQ1WfTQ1cQ1dQ1IQ1JQ1;Q1{Q1;Q4RQ4FO3O2O1O2O2Q1ZO2Q1DQ1;Q1>Q1sQ1{Q1;Q4SQ4GO3fWO5Q1FQ1oQ2<fWQ1mfVO1Q1JQ1;Q1{Q1;Q4_Q4HO3S5wO2O3Q1qQ5wO1O3Q1FQ1AQ1IQ1JQ1;Q1{Q1;Q4YQ4IO3O2O1Q1OQ15O1O3Q2nQ1FQ1AQ1IQ1]Q1]Q1JQ1;f7O2S5xO1S5yO1S5zO1S5{Q1OQ15O1O3Q1FQ1AQ1WQ1WQ1IQ5xO1S5|Q1OQ15O1O2Q1OQ15O1O2Q1OQ15O1O3S5}Q2wQ1AQ1AQ1FQ1AO1Q1Af0pB012>Q1FQ1AO1Q48Q5{Q1Af0pB012>Q1AQ1Wf0Q1OQ15O1O2pB012>S5~Q5~Q5|O1S60O1S61O1Q49Q1kQ1AQ1AQ1AQ1IQ1IQ1Af0pB012>Q1Af0pB012>Q4:Q5zQ61Q49Q1kQ1kQ1AQ1AQ1]Q1IQ1IQ5~g01EfS62Q5yQ60Q49Q1kQ1kQ1AQ1AQ1]Q1IQ1IQ5~Q62Q5xQ5|Q2kQ1AQ5|O2O<O<O<Q1OQ15O1Q1OQ15O1Q2yO<f0O4Q5}Q2nQ1EQ1\Q1]Q1^O1Q1JQ1;Q1{Q1;Q4[Q1{Q1;f9f8O3O3O2S63O2S64Q1\Q63Q1bO2S65O2Q1EQ1VQ1OQ15O1Q1IQ63O1S66O2S67Q1VQ66Q2sO2S68O2S69Q2vQ64Q65Q67Q68Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ1]Q1^O1Q1OQ15O1Q2yQ63Q66Q2kQ1AQ66O2S6:O<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ63Q66Q6:Q1bQ2sQ2{O<O6f5O4Q69Q2}Q1JQ1=Q1fQ1=f\O2O2S6;O1Q1VQ1hQ1IQ6;O1O2Q2}Q1JQ1;Q1{Q1;Q4{Q1{Q1;f;f:O3O3O2S6<O1Q1VQ1hQ1IQ6<O1O2Q2}Q1JQ1;f;O2S6=O1Q1VQ1hQ1IQ6=O1O2p-0Q1AQ2KQ36O1Q10Q36O1Q3OQ1AQ3OQ1AQ37Q1AO1f1Q5]O4f1Q37Q1AO1O4Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3@Q3AQ3TQ1AQ14Q1QQ15O1O1O2S6>O4Q3CO7Q3XQ3<O1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3YQ1AQ3YQ1AQ6>Q3WO3Q3WO3Q3VQ3WO4Q3CO7Q3XQ3<O1Q4@Q3:Q1AO1Q3;Q3<Q3<Q3=f3O6S6?O8O8Q3DQ3EpB212CpB212DpB212EpB012JpB012Up-0Q1AQ5^Q1FQ1AQ1WQ1Wf1Q1OQ15O1O2Q1OQ15O1O2Q1OQ15O1O3f3pB1000pB1000pB112JpB112Uf0Q1FQ1oQ2GQ1oQ2Hf_Q1mf^O1O2Q2NQ2FQ2On0112>00032112?12@0000Q1qQ1{Q1;Q53Q1{Q1;f>f=O3O3O1O3Q1IQ1JQ1;f=O2O1f1f5O4pB212FpB212epB212GpB212HpB212IpB212VpB012PpB012QpB012RpB012MpB012SpB012TpB0129pB012bpB012Yf1f0O2n10112<0102012112Y12<pB012bpB012<pB012Bf1f0O2n200112Y01012112B12BpB012Yf1f0O2n10112<0102012112Y12<fDfCfBfAf6f5f1O7Q2DQ2EQ1mfEO1Q1dO2O1f0O6pB212XpB012Pf0O1g01FJS6@Q2fO1Q2gQ2@Q2eQ2hQ1AQ1AQ1EQ1FQ2@Q2Af1f0O2Q2hO3Q6@Q1FQ1Af2f1O3O1S6ApB1000Q6@Q47O1Q1FQ2@Q2Af2f1O2Q2hO3pB1000S6BQ6AQ1FQ2@Q2Af3f2O2Q2hO3pB1000g01Fcf1f0O2f0n2001000000120000000pB012=pB012>Q1AQ1AQ6BpB112=pB112>f0Q1IQ1JQ1;fHO2S6CO1S6DQ1hQ2nQ1EQ1\Q1]Q1^O1Q6CO2S6EQ1\Q6CQ1bO2S6FO2Q1EQ1VQ1OQ15O1Q6DO2S6GQ1VQ6DQ2sO2S6HO2S6IQ2vQ6EQ6FQ6GQ6HQ2wQ1kQ1AQ1\Q1IQ1VQ2xQ1]Q1^O1Q1OQ15O1Q2yQ6CQ6DQ2kQ1AQ6DO2S6JO<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ6CQ6DQ6JQ1bQ2sQ2{O<O6fBO4Q6IQ2}Q1JQ1=Q1fQ1=fHO2O2S6KO1Q1VQ1hQ1IQ6KO1O2Q2}Q1JQ1;fJO2S6LO1Q1VQ1hQ1IQ6LO1S6MO2p-0Q1AQ2KQ36O1Q10Q36O1Q5]Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q3sQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3WQ3AQ3ZO4Q3CO7S6NQ6?O7S6OQ3XQ3<O1g01GDQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3ZQ3VQ3@O4Q3CO7O6O8Q3DQ3EpB212CpB212DpB212EpB012JpB012Up-0Q1AQ1EQ1VQ1OQ15O1f0O2S6Pf1O2S6QQ1FQ1Af1Q1hO3Q4apB1000pB1000pB112JpB112Uf0Q1VQ1IQ1JQ1;fLO2S6RO1S6SQ2sO2Q6Sf3O3pB212FpB212GpB212HpB212IO3pB212XO4Q1FQ2@Q2hQ2eO3Q3}Q2@Q2hQ2@Q1FQ1oQ2@Q1of0Q2SQ2@Q1oQ2TQ2UQ34O2S6TQ2OQ2@Q1oQ2DQ2EQ1mfFO1Q1cQ1dQ34O2S6UO2S6VO1S6WQ2FQ1oQ1oQ2<fGQ1mfFO1Q2VQ1HQ19Q34O2O1O3Q2YQ2FQ2On0112>0003101240000n0100000020001n0100000020001n0100000020001Q1qfIO1O3pB012BQ2gQ2@Q2TQ2UQ6DO2S6XQ2hQ1AQ1AQ1EQ1FQ2@Q2Tf1f0O2Q2hO3Q5bpB1000Q5aQ1FQ2@Q2Tf2f1O2Q2hO3pB1000S6YQ5bQ1FQ2@Q2Tf3f2O2Q2hO3pB1000g01Ghf1f0O2f0n2001000000120000000pB012=pB012>Q1AQ1AQ6YpB112=pB112>f0Q2UQ34Q2nQ1EQ1\Q1]Q1^O1Q32O2S6ZQ1\Q32Q1bO2S6[O2Q1EQ1VQ1OQ15O1Q34O2S6\Q1VQ34Q2sO2S6]O2S6^Q2vQ6ZQ6[Q6\Q6]Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ1]Q1^O1Q1OQ15O1Q2yQ32Q34Q2kQ1AQ34O2S6_O<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ32Q34Q6_Q1bQ2sQ2{O<O6fCO4S6`Q6^Q2}Q1JQ1=Q1fQ1=fIO2O2S6aO1S6bQ1VQ1hQ1IQ6aO1O2S6cQ2}Q3^O1S6dQ1VQ1hQ3_O2S6ep-0Q1AQ2KQ36O1Q10Q36O1Q5]Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q3sQ3:Q1AO1Q3;Q3<Q3<Q3=Q6?Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3ZQ3AQ3?Q1AQ2sO2O4Q3CO7S6fO7S6gQ3XQ3<O1Q6fO8Q3DQ3EpB212CpB212DpB212EpB012JpB012Up-0Q1AQ1Ef1Q1Vf0Q2sO2S6hO2S6iQ1Vf1Q2sO2pB1000pB112JpB112Uf0Q1VQ1OQ15O1Q1IQ1JQ1;fMO2O1S6jO2Q6jf3O3pB212FpB212GpB212HpB212IQ1VQ34Q2UO2eO3pB212XO4Q1FQ2@Q2hQ6XO3Q3}Q2@Q2hQ2@Q1FQ1oQ2@Q1of0Q2OQ2@Q1oQ2DQ2EQ1mfGO1Q1cQ1dQ6MO2S6kO2O1S6lQ2FQ1oQ1oQ2<fHQ1mfGO1Q2VQ1HQ19Q6MO2O1S6mO3Q2YQ2FQ2On0112>0003101240000n0100000020001n0100000020001Q1qfJO1O3pB012BQ2gQ2@Q6WQ2hQ2=Q2@Q2iQ2jQ2lQ6VQ2mQ1mfFO1Q6UQ6`Q6^Q6bQ6cQ6dQ6ep-0Q1AQ1{Q36g01HHQ3LQ3FQ3GQ1AQ3LQ3KO3Q3NO2O2Q2KQ36O1O3Q10Q36O1Q5]Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q6OQ3XQ3<O1Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3@Q3AQ3[Q1AQ3BQ3ZO3O4Q3CO7O8Q3DQ3EpB212CpB212DpB212EpB012JpB012Up-0Q1AQ6QQ1VQ1hQ1cQ1df1O2S6nO2pB1000pB112JpB112Uf0Q1VQ6jQ2sO2Q6jf3O3pB212FpB212GpB212HpB212IQ2=Q1AfFQ1AQ1VQ1Wf0Q6kO2Q1ZO2pB012AQ6`Q6^Q6bQ6cQ6dQ6eQ1AQ1AQ1AQ2KQ36O1Q10Q36O1Q3RQ38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3qQ3AQ3UO4Q3CO7S6oQ3XQ3<O1Q6oO8Q3DQ3EpB212CpB212DpB212EpB012JpB012KpB012LQ1AQ1AQ1AQ1VQ1Wf0Q6nO2f2O2Q1VQ1Wf1Q1cQ1df2O2O2f3O2pB1000pB112JpB112KpB112Lf0Q1ZQ6jfJfFO4pB212FpB212GpB212HpB212IQ1XQ19Q1mfFO1O2Q3`fFQ6`Q6^Q6bQ6cQ6dQ6eQ3bQ3fQ3jQ3kQ3mQ3ep-0Q1AQ1AQ1{Q36Q3FQ3GQ1Ag01I4Q1Ag01I]Q1AQ1dO2Q3nO3Q3MO3Q3NO2Q2KQ36O1O3Q10Q36O1Q3oQ38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q3sQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3WQ3AQ3\O4Q3CO7Q4@Q3:Q1AO1Q3;Q3<Q3<Q3=f4O6O7Q3XQ3<O1Q3zO8Q3DQ3EpB212CpB212DpB212EpB012JpB012KpB012Up-0Q1AQ1AQ1EQ1VQ1OQ15O1f1O2f2O2Q3|pB1000pB112JpB112KpB112Uf0Q1VQ1IQ1JQ1;fPO2O1S6pQ2sO2Q6pfMf6fDfIO6pB212FpB212Oi2j6__sat1pB212jpB212OpB212GpB212HpB212IQ1EQ1VQ1hfFO2Q1MfFQ1jO2O2eO2O6O4O6O4Q1FQ2@Q2hQ6WO3Q3}Q2@Q2hQ2@Q1FQ1oQ2@Q1of0Q2FQ1oQ1oQ2<fIQ1mfHO1Q2VQ1HQ19Q3_O2O1O3Q2YQ2FQ2On0112>0003101240000n0100000020001Q1qfKO1O3pB012BQ2=Q1kQ6LQ1kQ1FQ1oQ1oQ1oQ2<fIQ1mfHO1f0O3Q2YQ2FQ2On0112>0003101240000Q1qfKO1O3i2k1npB012kQ2=Q1oQ1qfJO1Q1oQ1FQ1oQ1oQ1of0Q2YQ2FQ2On0112>0003101240000Q1qfKO1O3pB0122Q2=Q2@Q2iQ2@Q1FQ1oQ2@Q1of0Q1qfKO1Q2Fn0100000020000Q1qfKO1O3pB012BQ2kQ1oQ1qfJO1O2Q2XfJO1g01JFfJfIfEO3O6Q2<fHQ1mfGO1Q6LO3f7O6Q6mg01L2Q6LQ2nQ1EQ1\Q1]Q1^O1Q6LO2S6qQ1\Q6LQ1bO2S6rO2Q1EQ1VQ1OQ15O1Q6MO2S6sQ1VQ6MQ2sO2S6tO2S6uQ2vQ6qQ6rQ6sQ6tQ2wQ1kQ1AQ1\Q1IQ1VQ2xQ1]Q1^O1Q1OQ15O1Q2yQ6LQ6MQ2kQ1AQ6MO2S6vO<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ6LQ6MQ6vQ1bQ2sQ2{O<O6fDO4Q6uQ2}Q1JQ1=Q1fQ1=fJO2O2S6wO1Q1VQ1hQ1IQ6wO1O2Q2}Q6RO1Q1VQ1hQ6SO2Q3bQ3fQ3jQ3kQ3mQ3ep-0Q1AQ2KQ36O1Q10Q36O1Q5]Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q6gQ3XQ3<O1Q3xO8Q3DQ3EpB212CpB212DpB212EpB012JpB012Up-0Q1AQ6iQ1Mf1Q1jO2S6xpB1000pB112JpB112Uf0Q1VQ1OQ15O1Q1IQ1JQ1;fQO2O1S6yO2Q6yf6O3pB212FpB212OpB212jpB212OpB212GpB212HpB212IO2O6Q6lf0O6pB212XQ6Tf0O6pB212XQ2AQ6DQ1hO2f0O6pB212Xi2l2N1pB012lf0O1i2m1rn10212B12m01021112W1112kpB212BpB212mQ2RQ5hQ1hQ2nQ1EQ1\Q1]Q1^O1Q2>O2S6zQ1\Q2>Q1bO2S6{O2Q1EQ1VQ1OQ15O1Q2?O2S6|Q1VQ2?Q2sO2S6}O2S6~Q2vQ6zQ6{Q6|Q6}Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ1]Q1^O1Q1OQ15O1Q2yQ2>Q2?Q2kQ1AQ2?O2S70O<Q2wQ1kQ1AQ1\Q1IQ1VQ2xQ2>Q2?Q70Q1bQ2sQ2{O<O6f=O4S71Q6~Q2}Q1JQ1=Q1fQ1=fCO2O2S72O1S73Q1VQ1hQ1IQ72O1O2S74Q2}Q2_O1S75Q1VQ1hQ2`O2S76Q3bQ3fQ3jQ3kQ3mQ3eQ2KQ36O1Q10Q36O1Q37Q1AO1Q38Q1AO1Q3sQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3@Q3AQ3@O4Q3CO7Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3@Q3tQ3wO4Q3CO7O7Q3DQ3EpB212CpB212DpB212EQ1EQ1VQ1hQ1hO2Q3dO2f0pB212FpB212OpB212jpB212OpB212GpB212HpB212IO2O6Q2CQ5hQ1OQ15O1Q71Q6~Q73Q74Q75Q76Q3bQ3fQ3jQ3kQ3mQ3eQ2KQ36O1Q10Q36O1Q37Q1AO1Q38Q1AO1Q3sQ3:Q1AO1Q3;Q3<Q3<Q3=Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3@Q3AQ3WO4Q3CO7Q39Q3:Q1AO1Q3;Q3<Q3<Q3=Q3>Q1AQ3WQ3tQ3wO4Q3CO7O7Q3DQ3EpB212CpB212DpB212EQ1EQ1VQ1hQ1OQ15O1O2Q1MQ1OQ15O1Q1jO2O2f0pB212FpB212OpB212jpB212OpB212GpB212HpB212IO2O6Q1XQ19Q1HQ19Q2?O2S77O2S78Q5hQ2?Q71Q6~Q73Q74Q75Q76Q3bQ3fQ3jQ3kQ3mQ3eQ1AQ2KQ36O1Q10Q36O1Q5]Q38Q1AO1Q3SQ3:Q1AO1Q3;Q3<Q3<Q3=Q3sQ3:Q1AO1Q3;Q3<Q3<Q3=Q6NQ6fO7Q3XQ3<O1Q3yO8Q3DQ3EpB212CpB212DpB212EpB012JQ1AQ1EQ6PQ6hO2Q1EQ3{Q6xO2pB1000pB112Jf0Q6Mf6O2pB212FpB212OpB212jpB212OpB212GpB212HpB212IO2O6Q1FQ1oQ2@Q1og01M^S79Q19Q77Q2BO3Q2@Q1oQ2DQ2EQ1mf@O1Q1dO2O1Q2FQ2GQ1oQ2HfAQ1mf@O1O2Q2NQ2FQ2On0112>00032112?12@0000n0100000020001Q2@Q1oQ79Q19Q77Q2QO3Q2SQ2@Q1oQ2TQ2UQ78O2Q2OQ2@Q1oQ2DQ2EQ1mf@O1Q1cQ1dQ78O2O2O1Q2FQ1oQ1oQ2<fAQ1mf@O1Q2VQ77O1O3Q2YQ2FQ2On0112>0003101240000n0100000020001n0100000020001n0100000020001n0100000020101Q1qfCO1O3eQ1FQ1oQ1pfAQ1mf@O1Q77O3Q1qfCO1O3epB212QpB212RpB0126pB0127f1f0O2n2011000010121000000pB012Xi2n3Ha0pB012nf1f0O2n2011000010121000000pB212XpB012^pB012MpB012SpB012TpB0129i2o1apB012oi2p2mppB012ppB0123pB0124o").
Qed.

Definition iov_ok (mp : word -> option byte) (iov : word * word) (bs : list byte) : Prop :=
  snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^64 /\ bytes_in mp (bv_unsigned (fst iov)) bs.

Lemma gather_iovecs_ok : forall mp iovs bufs,
  Forall2 (iov_ok mp) iovs bufs -> gather_iovecs mp iovs = Some (concat bufs).
Proof.
  intros mp iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  cbn [gather_iovecs fst snd] in *. subst l.
  rewrite <- (wa_unsigned_id b). rewrite (read_bytes_map_bytes_in _ _ _ Hb Hlen). rewrite IH. reflexivity.
Qed.

Lemma iovs_total_ok : forall mp iovs bufs,
  Forall2 (iov_ok mp) iovs bufs -> iovs_total iovs = Z.of_nat (length (concat bufs)).
Proof.
  intros mp iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  cbn [iovs_total fst snd concat] in *. subst l. rewrite length_app, IH.
  rewrite unsigned_lit by lia. lia.
Qed.

Lemma read_bytes_aux_wr_at : forall segs m a n k,
  wr_at segs m a n -> Z.of_nat k <= n ->
  exists w, read_bytes_aux (wview segs m) (wa a) k = Some w.
Proof.
  intros segs m a n k W Hk. destruct W as (Ha & Hn & H). revert a n Ha Hn H Hk.
  induction k as [|k IH]; intros a n Ha Hn H Hk; cbn [read_bytes_aux]; [eexists; reflexivity|].
  destruct (wview segs m (wa a)) eqn:E.
  2:{ exfalso. apply (H 0); [lia|]. rewrite Z.add_0_r. exact E. }
  rewrite wa_succ.
  destruct (IH (a + 1) (n - 1)) as [w Hw]; try lia.
  { intros i Hi. replace (a + 1 + i) with (a + (1 + i)) by lia. apply H. lia. }
  rewrite Hw. eexists; reflexivity.
Qed.

Inductive node : Type :=
| NWritev (fd : Z) (bufs : list (list byte))
| NOpen (path : list byte)
| NRead (fd : Z) (buf : Z) (count : Z)
| NClose (fd : Z)
| NIoctl (fd : Z) (req : Z)
| NSetTid
| NExit (code : Z)
| NBrk (req : Z)
| NMmap (addr len prot flags : Z)
| NMunmap (addr len : Z)
| NMprotect (addr len prot : Z).

Definition pure_input (no : Z) (args : list word) : SyscallInput :=
  mkInput (Z_to_bv 64 no) args (fun _ => None) (fun _ => None).

Definition node_input (n : node) : option SyscallInput :=
  match n with
  | NBrk req => Some (pure_input 214 [Z_to_bv 64 req])
  | NMmap addr len prot flags =>
      Some (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0])
  | NMunmap addr len => Some (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len])
  | NMprotect addr len prot => Some (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot])
  | _ => None
  end.

Section AtNode.
Variable segs : list Segment.

Definition at_node (n : node) (ms : machine_state) : Prop :=
  match n with
  | NWritev fd bufs =>
      ms_svc_pending ms = Some (Z_to_bv 64 66) /\
      (fd = 1 \/ fd = 2) /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 (Z.of_nat (length bufs)) /\
      (1 <= length bufs <= 1024)%nat /\
      Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT /\
      ms_rom ms = seg_rom segs /\
      bv_unsigned (areg ms 11) + 16 * Z.of_nat (length bufs) <= 0x800000000000 /\
      exists iovs : list (word * word),
        bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (iovec_bytes iovs) /\
        Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                               bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                               bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs
  | NOpen path =>
      ms_svc_pending ms = Some (Z_to_bv 64 56) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      Z.ldiff (bv_unsigned (areg ms 12)) open_ignored_flags = 0 /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) /\
      (* lps 727298f3: read_cstr_aux tests access_okb at every byte, so the NUL lies below
         TASK_SIZE *)
      bv_unsigned (areg ms 11) + Z.of_nat (length path) < 0x800000000000
  | NRead fd buf count =>
      ms_svc_pending ms = Some (Z_to_bv 64 63) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 buf /\
      areg ms 12 = Z_to_bv 64 count /\
      0 < count <= 0x7ffff000 /\
      buf + count <= 0x800000000000 /\
      wr_at segs (ms_mem ms) buf count
  | NClose fd =>
      ms_svc_pending ms = Some (Z_to_bv 64 57) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd
  | NIoctl fd req =>
      ms_svc_pending ms = Some (Z_to_bv 64 29) /\
      0 <= fd <= 2 /\ req = 21523 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 req
  | NSetTid =>
      ms_svc_pending ms = Some (Z_to_bv 64 96)
  | NExit code =>
      (ms_svc_pending ms = Some (Z_to_bv 64 93) \/ ms_svc_pending ms = Some (Z_to_bv 64 94)) /\
      areg ms 10 = Z_to_bv 64 code
  | NBrk req =>
      ms_svc_pending ms = Some (Z_to_bv 64 214) /\
      areg ms 10 = Z_to_bv 64 req
  | NMmap addr len prot flags =>
      ms_svc_pending ms = Some (Z_to_bv 64 222) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\
      areg ms 12 = Z_to_bv 64 prot /\ areg ms 13 = Z_to_bv 64 flags /\
      areg ms 14 = Z_to_bv 64 (-1) /\ areg ms 15 = Z_to_bv 64 0
  | NMunmap addr len =>
      ms_svc_pending ms = Some (Z_to_bv 64 215) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
  | NMprotect addr len prot =>
      ms_svc_pending ms = Some (Z_to_bv 64 226) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\ areg ms 12 = Z_to_bv 64 prot
  end.

End AtNode.

Ltac at_node_red :=
  cbn [at_node]; unfold areg; cbn [ms_regs ms_svc_pending ms_rom ms_mem MSsvc MS];
  repeat match goal with
  | |- context [reg_get ?R ?r] =>
      let p := eval vm_compute in (bv_key r) in
      let R' := eval hnf in R in
      change (reg_get R r) with (match tget p R' with Some v => v | None => w0 end);
      cbv beta iota delta [tget]
  end.

Ltac split_spine :=
  lazymatch goal with
  | |- _ /\ _ => split; [|split_spine]
  | |- _ => idtac
  end.

Definition eff0 (r : word) : resp := mkEffect r [] [].
Definition efferr (e : Z) : resp := eff0 (errno_ret e).

Definition strip (eff : resp) : resp :=
  mkEffectU (eff_ret eff) (eff_writes eff) (eff_zeros eff) (eff_unmaps eff) (eff_copies eff) [].

Lemma nret_strip : forall ms eff, nret ms (strip eff) = nret ms eff.
Proof. reflexivity. Qed.

Lemma strip_mkEffect : forall r ws zs, strip (mkEffect r ws zs) = mkEffect r ws zs.
Proof. reflexivity. Qed.

Lemma strip_with_copyins : forall R eff, strip (with_copyins R eff) = strip eff.
Proof. reflexivity. Qed.

Lemma strip_strip : forall eff, strip (strip eff) = strip eff.
Proof. reflexivity. Qed.

Definition open_result (mo : Model) (ent : FdEntry) (eff : resp) (mo' : Model) : Prop :=
  (exists e, In e openat_errnos /\ eff = efferr e /\ mo' = mo)
  \/ (let fd := alloc_fd (m_fds mo) in
      fd_lookup (m_fds mo) fd = None /\ eff = eff0 fd /\
      mo' = with_fds (fd_insert (m_fds mo) fd ent) mo).

Definition nstep (n : node) (mo : Model) (eff : resp) (mo' : Model) (evs : list event) : Prop :=
  match n with
  | NWritev fd bufs =>
      mo' = mo /\
      let bs := concat bufs in
      (bs = [] /\ eff = eff0 (Z_to_bv 64 0) /\ evs = [])
      \/ (exists k, (1 <= k <= length bs)%nat /\
                    eff = eff0 (Z_to_bv 64 (Z.of_nat k)) /\
                    evs = map (WriteEv (Z_to_bv 64 fd)) (firstn k bs))
  | NOpen path =>
      evs = [] /\
      if (path_max <=? length path)%nat then eff = efferr ENAMETOOLONG /\ mo' = mo
      else match path with
           | [] => eff = efferr ENOENT /\ mo' = mo
           | _ => if path_eqb path dot_path then open_result mo FdDir eff mo'
                  else match fs_lookup (m_fs mo) path with
                       | None => eff = efferr ENOENT /\ mo' = mo
                       | Some _ => open_result mo (FdFile path (Z_to_bv 64 0)) eff mo'
                       end
           end
  | NRead fd buf count =>
      evs = [] /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some FdDir => eff = efferr EISDIR /\ mo' = mo
      | Some (FdFile p off) =>
          match fs_lookup (m_fs mo) p with
          | None => False
          | Some data =>
              let bs := file_read data off (Z_to_bv 64 count) in
              eff = mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [] /\
              mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo
          end
      | Some _ => False
      end
  | NClose fd =>
      evs = [] /\ 3 <= fd < 2^32 /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some _ => eff = eff0 (Z_to_bv 64 0) /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo
      end
  | NIoctl fd req => evs = [] /\ eff = efferr ENOTTY /\ mo' = mo
  | NSetTid =>
      evs = [] /\ exists t, eff = eff0 t /\
      match m_tid mo with
      | Some t0 => t = t0 /\ mo' = mo
      | None => 0 < bv_unsigned t < PID_MAX_ENVELOPE /\ mo' = with_tid t mo
      end
  | NExit _ => False
  | NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ =>
      evs = [] /\
      match node_input n with
      | Some i => syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff
      | None => False
      end
  end.

Definition nexit (n : node) (mo : Model) (code : word) (mo' : Model) : Prop :=
  match n with
  | NExit c => code = bv_and (Z_to_bv 64 c) (Z_to_bv 64 255) /\ mo' = with_halted code mo
  | _ => False
  end.

Definition minv (mo : Model) : Prop :=
  fd_lookup (m_fds mo) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) /\
  fd_lookup (m_fds mo) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) /\
  fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) /\
  (forall k c, fd_lookup (m_fds mo) k = Some (FdChannel c) -> bv_unsigned k < 3) /\
  (forall k p off, fd_lookup (m_fds mo) k = Some (FdFile p off) -> fs_lookup (m_fs mo) p <> None) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileW p off)) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileA p off)) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileRW p off)) /\
  (forall t, m_tid mo = Some t -> 0 < bv_unsigned t < PID_MAX_ENVELOPE) /\
  (forall k s, fd_lookup (m_fds mo) k <> Some (FdSocket s)) /\
  (forall k i w, fd_lookup (m_fds mo) k <> Some (FdPipe i w)) /\
  (forall k rd wr, fd_lookup (m_fds mo) k <> Some (FdDevNull rd wr)) /\
  (forall k, fd_lookup (m_fds mo) k <> Some FdUrandom) /\
  m_vm_lazy mo = [] /\
  m_vm_materialized mo = [] /\
  (forall k i s st, fd_lookup (m_fds mo) k <> Some (FdStream i s st)) /\
  (forall k c, fd_lookup (m_fds mo) k <> Some (FdEventfd c)) /\
  (forall k f, fd_lookup (m_fds mo) k <> Some (FdDgram f)) /\
  (forall k i af, fd_lookup (m_fds mo) k <> Some (FdAnon i af)) /\
  m_channel_reader mo = true.

Lemma minv_init : forall reserved brk mbase sp lim inp,
  in_channel_reader inp = true ->
  minv (init_model reserved brk mbase sp lim inp).
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p%4p'2g0000S10g008[S11g002VS12g0039S13g003WS14Q14Q14Q14Q14Q14g004<S15O1O1O1S16O1O1O1O1S17O1S18Q18O2S19O1S1:Q18Q18Q18g009]S1;g01NKg00>;S1<g00S8S1=g01OES1>f0O1g00_eS1?O3g00RZS1@Q10Q11Q18g01PES1AO2S1BO1S1Cg00NQS1DQ1Bg00X]S1EQ18Q1Ag00?2S1FQ17g00GTS1GO2S1Hg01Q=S1IQ1HO1S1JO4Q1DQ1BQ1EQ18Q1AQ1FQ17g007aS1KQ15O1O2S1LQ1IQ1LO1S1MO4Q1DQ1BQ1EQ18Q1AQ1FQ17Q1KQ14Q15O1O1O2S1NQ1IQ1NO1S1OO4g00Y=S1PQ1BO1O3O3O3S1QQ1Cg00=`S1RQ1<g009;S1SQ1AO1g01R5S1Tf0Q1HO2g01RmS1UQ1AQ1JO2S1VO3Q1RQ1<Q1SQ1AO1Q1Tf0Q1LO2Q1UQ1AQ1MO2S1WO3Q1RQ1<Q1SQ1AO1Q1Tf0Q1NO2Q1UQ1AQ1OO2S1XO3Q1RQ18Q18Q1<Q1SQ1AO1Q1Tf2f1O2S1YQ1UQ1AQ1If0O1O2S1ZO3g00@XS1[g00BJS1\Q17f2O2S1]Q1Kg007<Q15O1O1S1^O2S1_pB1000i201cpB1120i211kpB1121Q1RQ18g01SOS1`Q18Q1<Q1SQ1AO1Q1Tf3f2O2S1aQ1UQ1Ag01T?S1bf1f0O2O2S1cO3g01FJS1dQ1<Q1SQ10Q12Q13Q16O1O1O1S1eO1S1fg01U7S1gg01UlS1hg01V_S1if;f:f9f8f7f6O6O1f2O2g0153S1jQ1eO1S1kO3O1pB1000i223offpB1122i231ppB1123pB1121Q1RQ18Q1`Q18Q1dQ1<Q1SQ1AO1Q1aQ1UQ1Ag01WXS1lf1f0O2O2S1mO3O1pB1122pB1123pB1121Q1RQ18Q1`Q18Q1dQ1<Q1SQ1AO1Q1aQ1UQ1Ag01XPS1nf1f0O2O2S1oO3O1pB1122pB1123pB1121Q1RQ18Q1`Q18Q1dQ1<Q1SQ1AO1Q1aQ1UQ1Ag01YHS1pf1f0O2O2S1qO3O1pB1122pB1123pB1121Q1RQ18Q1<Q1SQ18O1S1rg01Z@S1sQ1if8f7f6f5f4f3O6S1tO1Q1UQ18f0O2S1uO3Q1RQ1[Q1GQ1\Q17f1O2S1vO2S1wQ1[Q1vg01[4S1xO2S1yO2S1zpB1000i241tpB1124S1{Q1RQ18g01\=S1|Q1dQ1<Q1SQ1AO1Q1YQ1UQ1Ag01]7S1}f0O1O2S1~O3O1i251spB1125pB1121Q1RQ18Q18Q1=Q1dQ1<Q1SQ1AO1Q1aQ1UQ1Ag01]oS20f1f0O2O2S21O3O1i261wpB1126i271ipB1127pB1121Q1RQ18Q1=Q1=Q1dQ1<Q1SQ1AO1Q1aQ1UQ1Ag01^gS22f1f0O2O2S23O3O1i282wrpB1128i292rdpB1129pB1121Q1RQ18Q1dQ1<Q1SQ1AO1Q1Tf1f0O2Q1UQ1Ag01__O2S24O3O1pB1121Q1RQ1<Q1:g01`WS25Q1if7f6f5f4f3f2O6S26O1Q1PQ19O1S27O3S28Q1RQ1<Q10Q18O1S29g01aOS2:Q26O1Q1PQ18O1S2;O3S2<Q1RQ18Q18Q1=g01bOS2=Q1dQ1<Q1SQ1AO1Q1Tf4f3O2Q1UQ1Ag01cIS2>f2f1f0O3O2S2?O3O1i2:2stpB112:pB1125pB1127pB1121Q1RQ18g01dAS2@Q1dQ1<Q1SQ1AO1Q1YQ1UQ1Ag01e<S2Af0O1O2S2BO3O1pB1120pB1121Q1RQ18Q1;Q1dQ1<Q1SQ1AO1Q1YQ1UQ1Ag01f4S2Cf0O1O2S2DO3O1i2;1fpB112;pB1121Q1RQ18Q18g01flS2EQ1dQ1<Q1SQ1AO1Q1aQ1UQ1Ag01geS2Ff1f0O2O2S2GO3O1i2<2afpB112<pB1127pB1121Q1<Q1=g01h]S2HQ26O1S2IQ1?O3S2JO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2i2=1lpB012=Q1@g01i\S2Kg01jJS2Lf1O1Q2KQ1RQ1<Q1SQ1AO1Q1TQ1QQ1HO2Q1VO3S2MQ1RQ1<Q1SQ1AO1Q1TQ1QQ1LO2Q1WO3S2NQ1RQ1<Q1SQ1AO1Q1TQ1QQ1NO2Q1XO3S2OQ1RQ18Q18Q1<Q1SQ1AO1Q1TQ1Qf1O2S2PQ1ZO3S2QQ1_pB1000pB1120pB1121S2RQ1RQ18Q1`Q18Q1<Q1SQ1AO1Q1TQ1Qf2O2S2SQ1cO3S2TQ1dQ1<Q1fQ1gf4f2O2Q1kO3O1pB1000pB1122pB1123pB1121Q1RQ18Q1`Q18Q1dQ1<Q1SQ1AO1Q2SQ1mO3S2UO1S2VpB1122pB1123pB1121S2WQ1RQ18Q1`Q18Q1dQ1<Q1SQ1AO1Q2SQ1oO3S2XO1S2YpB1122pB1123pB1121S2ZQ1RQ18Q1`Q18Q1dQ1<Q1SQ1AO1Q2SQ1qO3S2[O1S2\pB1122pB1123pB1121S2]Q1RQ1{Q1RQ18Q1|Q1dQ1<Q1SQ1AO1Q2PQ1~O3S2^O1S2_pB1125pB1121S2`Q1RQ18Q18Q1=Q1dQ1<Q1SQ1AO1Q2SQ21O3S2aO1S2bpB1126pB1127pB1121S2cQ1RQ18Q1=Q1=Q1dQ1<Q1SQ1AO1Q2SQ23O3S2dO1S2epB1128pB1129pB1121S2fQ1RQ18Q1dQ1<Q1SQ1AO1Q1TQ1Qf0O2Q24O3S2gO1S2hpB1121S2iQ1RQ28Q1RQ2<Q1RQ18Q18Q1=Q2=Q1dQ1<Q1SQ1AO1Q1TQ1Qf3O2Q2?O3S2jO1S2kpB112:pB1125pB1127pB1121S2lQ1RQ18Q2@Q1dQ1<Q1SQ1AO1Q2PQ2BO3S2mO1S2npB1120pB1121S2oQ1RQ18Q1;Q1dQ1<Q1SQ1AO1Q2PQ2DO3S2pO1S2qpB112;pB1121S2rQ1RQ18Q18Q2EQ1dQ1<Q1SQ1AO1Q2SQ2GO3S2sO1S2tpB112<pB1127pB1121S2uQ2JO2O2O2O2O2O2O2O2O2O2S2vO2O2O2O2O2O2O2O2O2pB012;Q1@Q1rQ1jQ18O1S2wQ1rQ1RQ2MQ1RQ2NQ1RQ2OQ1RQ2RQ1RQ18Q1`Q18Q2TQ1dQ1<Q1fQ1gQ2Lf6O1f2O2Q1kO3O1pB1000pB1122pB1123pB1121S2xQ1RQ2WQ1RQ2ZQ1RQ2]Q1RQ18Q1<Q1rf1Q1uO3Q1zpB1000pB1124Q2vO2O2O2O2O2O2O2O2O2i2>1opB012>g004aS2yQ1=Q2HQ1if6f5f4f3f2f1O6S2zO1S2{O2Q1<Q1=Q1>f1O1Q2{O3g01<[S2|Q1=Q1>f2O1Q1=Q1RQ2MQ1RQ2NQ1RQ2OQ1RQ2RQ1RQ18Q1`Q18Q2TQ1dQ1<Q1fQ1gQ2Lf7O1f2O2Q1kO3O1pB1000pB1122pB1123pB1121Q1RQ2WQ1RQ2ZQ1RQ2]Q1RQ18Q1<Q1rQ2wQ1uO3S2}Q1zpB1000pB1124S2~Q1RQ2`Q1RQ2cQ1RQ2fQ1RQ2iQ1RQ1<Q1:Q25Q1tO1Q27O3Q1RQ1<Q29Q2:Q1tO1Q2;O3Q1RQ2lQ1RQ2oQ1RQ2rQ1RQ2uQ1<Q1=f0Q1?O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2i2?1bpB012?g00OOS30Q2MQ1RQ2NQ1RQ2OQ1RQ2RQ1RQ2xQ1RQ2WQ1RQ2ZQ1RQ2]Q1RQ2~Q1RQ2`Q1RQ2cQ1RQ2fQ1RQ2iQ1RQ28Q1RQ2<Q1RQ2lQ1RQ2oQ1RQ2rQ1RQ2uQ1<Q1=Q1>f2O1Q1?O3S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2Q2yQ1SQ1AO1Q1VO2Q30Q2NQ3BQ2yQ1SQ1AO1Q1WO2Q30Q2OQ3AQ2yQ1SQ1AO1Q1XO2Q30Q2RQ3@Q18Q18Q2Qg01M^S3CQ17Q1Hf2O3S3DQ1=Q2yQ1=f0O2S3EQ1<Q1=Q3CQ17Q1Hf3O3S3Ff0O3Q1=Q1<Q1=Q3CQ17Q1Hf5O3f0O3Q1<Q1SQ1AO1Q1=Q1SQ1AO1f1Q1VQ1=Q1SQ1AO1Q3CQ17Q1Lf6O3S3GQ1WQ1=Q1SQ1AO1Q3CQ17Q1Nf6O3S3HQ1XQ1jQ1AO1n0100000020000S3In0100000020001S3Jn0100000020001Q1UQ1AQ1If5O1O2O3Q1[Q1\Q17f7O2Q1^O2i2@1HpB112@i2A2E0pB112Af1Q1<Q1=Q3CQ17Q1Hf4O3S3KQ1?O3Q1<Q1SQ1AO1Q1VQ1UQ1AQ1If4O1O2S3LO3Q18Q18Q1RQ1<Q1=Q3CQ17f1f0O3Q1?O3Q1<Q18f2f1O3pB1000S3MQ1<Q18f1f0O3Q1<Q1=Q3CQ17f2f1O3Q1?O3S3NpB1000Q3NQ1<Q18f3f2O3pB1000g01k>Q17f1f0O3f1n2001000000120000000pB012?i2B1apB012BS3OQ18Q18Q3MpB112?pB112BS3Pf0Q1Hf7f2O3Q1<Q18Q1Hf7O3Q2|Q18Q1HQ18Q1[Q1\Q17f0O2Q1^O2pB0121Q2yg019fg01l3O2S3QQ1[Q1\Q17Q1HO2Q1^O2df8f0O6pB212Ai2C2H0pB212CpB012@pB012AQ1<Q1=Q3Kg00_ES3RO3Q1<Q1SQ1AO1Q1=Q1SQ1AO1Q3CQ17Q1Lf5O3S3SQ1WQ1=Q1SQ1AO1Q3CQ17Q1Nf5O3S3TQ1XQ1jQ1AO1n0100000020000S3Un0100000020001S3VQ3LO3Q3GQ1=Q3EQ1<Q1=Q3CQ17Q1Lf7O3f0O3Q1=Q1<Q1=Q3CQ17Q1Lf9O3f0O3Q1<Q1SQ1AO1Q1=Q1SQ1AO1f1Q1WQ1=Q1SQ1AO1Q3CQ17Q1Nf:O3S3WQ1XQ1jQ1AO1n0100000020000n0100000020001Q1UQ1AQ1If9O1O2O3Q1[Q1\Q17f;O2Q1^O2pB112@i2D2E1pB112Df1Q1<Q1=Q3CQ17Q1Lf8O3S3XQ1?O3Q1<Q1SQ1AO1Q1WQ1UQ1AQ1If8O1O2S3YO3Q3OQ3Pf0Q1Lf;f2O3Q1<Q18Q1Lf;O3Q2|Q18Q1LQ18Q1<Q1=Q3CQ17Q1Hf0O3Q3RO3S3ZQ1[Q1vQ1^O2pB112ApB0121Q1<Q1=Q3CQ17Q1HQ1LO3Q3RO3Q3QQ1[Q1\Q17Q1LO2Q1^O2dpB012Af<f0f7O7pB212DpB212CpB012@pB012DQ1<Q1=Q3XQ3RO3Q1<Q1SQ1AO1Q1=Q1SQ1AO1Q3CQ17Q1Nf9O3Q1XQ1jQ1AO1n0100000020000Q3YO3Q3WQ1=Q3EQ1<Q1=Q3CQ17Q1Nf;O3f0O3Q1=Q1<Q1=Q3CQ17Q1Nf=O3f0O3Q1<Q1SQ1AO1Q1=Q1SQ1AO1f1Q1XQ1jQ1AO1n0100000020000Q1UQ1AQ1If=O1O2S3[O3Q1[Q1\Q17f?O2Q1^O2S3\pB112@i2E2E2pB112Ef1Q1<Q1=Q3CQ17Q1Nf<O3S3]Q1?O3Q1<Q1SQ1AO1Q1XQ1UQ1AQ1If<O1O2S3^O3Q3OQ3Pf0Q1Nf?f2O3Q1<Q18Q1Nf?O3Q2|Q18Q1NQ18Q3ZQ1<Q1=Q3CQ17Q1Lf1O3Q3RO3Q1_pB112DpB112ApB0121Q1<Q1=Q3CQ17Q1HQ1NO3Q3RO3Q1<Q1=Q3CQ17Q1LQ1NO3Q3RO3Q3QQ1[Q1\Q17Q1NO2Q1^O2dpB012DpB012Af@f0f;f7O8pB212EpB212CpB012@pB012EQ1<Q1=Q3]Q3RO3Q1<Q1SQ1AO1Q1jQ1AO1Q3^O3Q2|Q1SQ1AO1Q1jQ1AO1Q1SQ1AO1Q1SQ1Ap-0f0g01>^S3_g018fS3`n10112>00021000000i2F1epB012FS3ag008?S3bQ3[f0O6Q3_g01?;S3cQ3\f0O2pB212CpB012@pB012En0112?01020101f0f2O2pB212EpB212?pB012@pB012Dn0112?01020101f0f2O2pB212DpB212?pB012@pB012An0112?01020101f0f2O2pB212ApB212?pB012@pB0120pB0121Q30Q2xQ3?Q18Q1`Q18Q2TQ3FQ1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1VQ3Vn0100000020001S3dQ1UQ1AQ1bf4f3O2O2O3Q1dQ1<Q1fQ1gQ2Lf9O1f5O2Q1kO3O1pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ1bf3f2O2O2S3eO3Q1<Q1fQ1gQ2Lf8O1f4O2Q1kO3S3fQ2|Q1SQ1AO1Q1VQ1SQ1AO1Q1SQ1Ap-0f0Q1Ap-0f0Q3`Q3_Q3_Q3_Q3_Q3_Q3_Q3_Q3_Q3_Q3_Q3_Q3_Q3_i2G4chani2H6offseti2I2ski2J2idi2K6writeri2L4sidei2M3ctxi2N6familyn0112;000>1012G2012312H2012312H2012312H2012312H001012I2012J12K20129128003012J12L12:1012M1012N2012J12<Q3_n10112>00021012;00pB012FS3gQ3bQ1UQ1AQ1bf5f4O2O2S3hf1O6Q3_Q3cQ3_f0O2S3ii2O2H1pB212OpB012CQ1dQ3fO1epB012@Q1<Q1SQ1AO1Q1=Q1SQ1AO1Q3CQ17Q1Lf4O3S3jQ1WQ1=Q1SQ1AO1Q3CQ17Q1Nf4O3Q1XQ1jQ1AO1n0100000020000S3kn0100000020001S3lQ3eO3Q3SQ1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1WQ1=Q1SQ1AO1Q3CQ17Q1Nf7O3S3mQ1XQ1jQ1AO1n0100000020000S3nn0100000020001S3oQ1UQ1AQ1bf6f5O2O2O3Q1dQ1<Q1fQ1gQ2Lf;O1f7O2Q1kO3O1pB112@f0Q1<Q1SQ1AO1Q1WQ3hO3Q1<Q1fQ1gQ2Lf:O1f6O2Q1kO3S3pQ2|Q1SQ1AO1Q1WQ3gQ3bQ1UQ1AQ1bf7f6O2O2S3qf1O6Q3_Q3ipB212OpB012CQ1dQ3pO1epB012@Q1<Q1SQ1AO1Q3IQ3hO3Q3mQ1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1XQ1jQ1AO1n0100000020000S3rQ1UQ1AQ1bf8f7O2O2O3Q1dQ1<Q1fQ1gQ2Lf=O1f9O2Q1kO3O1pB112@f0Q1<Q1SQ1AO1Q1XQ3qO3Q1<Q1fQ1gQ2Lf<O1f8O2Q1kO3S3sQ2|Q1SQ1AO1Q1XQ3gQ3bQ1UQ1AQ1bf9f8O2O2S3tf1O6Q3_Q3ipB212OpB012CQ1dQ3sO1S3uepB012@Q1<Q1SQ1AO1Q1jQ1AO1Q3qO3Q3sQ2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ3tf1O6Q3_Q3ipB212OpB012CQ3uepB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@pB0122pB0123pB0121Q30Q2WQ3>Q18Q1`Q18Q2UQ3FQ1=Q1=Q1<Q1SQ1AO1Q3dQ1UQ1AQ1lf4f3O2O2S3vO3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ1lf3f2O2O2S3wO3Q2|Q1SQ1AO1Q1VQ3gQ3bQ3vf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3lQ3wO3Q3SQ1=Q1=Q1<Q1SQ1AO1Q3oQ1UQ1AQ1lf6f5O2O2S3xO3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ1lf5f4O2O2S3yO3Q2|Q1SQ1AO1Q1WQ3gQ3bQ3xf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3IQ3yO3Q3mQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ1lf8f7O2O2S3zO3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ1lf7f6O2O2S3{O3Q2|Q1SQ1AO1Q1XQ3gQ3bQ3zf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q3{O3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ3zf0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2VepB0122pB0123pB0121Q30Q2ZQ3=Q18Q1`Q18Q2XQ3FQ1=Q1=Q1<Q1SQ1AO1Q3dQ1UQ1AQ1nf4f3O2O2S3|O3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ1nf3f2O2O2S3}O3Q2|Q1SQ1AO1Q1VQ3gQ3bQ3|f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3lQ3}O3Q3SQ1=Q1=Q1<Q1SQ1AO1Q3oQ1UQ1AQ1nf6f5O2O2S3~O3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ1nf5f4O2O2S40O3Q2|Q1SQ1AO1Q1WQ3gQ3bQ3~f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3IQ40O3Q3mQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ1nf8f7O2O2S41O3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ1nf7f6O2O2S42O3Q2|Q1SQ1AO1Q1XQ3gQ3bQ41f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q42O3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ41f0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2YepB0122pB0123pB0121Q30Q2]Q3<Q18Q1`Q18Q2[Q3FQ1=Q1=Q1<Q1SQ1AO1Q3dQ1UQ1AQ1pf4f3O2O2S43O3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ1pf3f2O2O2S44O3Q2|Q1SQ1AO1Q1VQ3gQ3bQ43f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3lQ44O3Q3SQ1=Q1=Q1<Q1SQ1AO1Q3oQ1UQ1AQ1pf6f5O2O2S45O3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ1pf5f4O2O2S46O3Q2|Q1SQ1AO1Q1WQ3gQ3bQ45f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3IQ46O3Q3mQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ1pf8f7O2O2S47O3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ1pf7f6O2O2S48O3Q2|Q1SQ1AO1Q1XQ3gQ3bQ47f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q48O3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ47f0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2\epB0122pB0123pB0121Q30Q2~Q3;Q18Q2}Q30Q1wQ1yQ2|Q1rQ2wQ1rQ1SQ18p-0f0Q3_Q3`n10112>00021000000pB012FQ3bQ1UQ18f1O2f0O6S49Q3_Q3cQ1[Q1GQ1]O2f0O2pB212CQ49Q3_Q3cQ1[Q1]Q1xO2f0O2pB212CO4pB0000pB0124Q30Q2`Q3:Q18Q1|Q2^Q3DQ1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1VQ3ln0100000020001S4:Q1UQ1AQ1}f3O1O2S4;O3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ1}f2O1O2S4<O3Q2|Q1SQ1AO1Q1VQ3gQ3bQ4;f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1=Q1SQ1AO1Q3CQ17Q1Lf3O3S4=Q1WQ1=Q1SQ1AO1Q3CQ17Q1Nf3O3Q1XQ1jQ1AO1n0100000020000n0100000020001S4>Q4<O3Q3jQ1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1WQ3In0100000020001S4?Q1UQ1AQ1}f5O1O2S4@O3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ1}f4O1O2S4AO3Q2|Q1SQ1AO1Q1WQ3gQ3bQ4@f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3UQ4AO3Q3HQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ1}f7O1O2S4BO3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ1}f6O1O2S4CO3Q2|Q1SQ1AO1Q1XQ3gQ3bQ4Bf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q4CO3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ4Bf0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2_epB0125pB0121Q30Q2cQ39Q18Q18Q1=Q2aQ3FQ1=Q1=Q1<Q1SQ1AO1Q3dQ1UQ1AQ20f4f3O2O2S4DO3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ20f3f2O2O2S4EO3Q2|Q1SQ1AO1Q1VQ3gQ3bQ4Df0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3lQ4EO3Q3SQ1=Q1=Q1<Q1SQ1AO1Q3oQ1UQ1AQ20f6f5O2O2S4FO3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ20f5f4O2O2S4GO3Q2|Q1SQ1AO1Q1WQ3gQ3bQ4Ff0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3IQ4GO3Q3mQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ20f8f7O2O2S4HO3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ20f7f6O2O2S4IO3Q2|Q1SQ1AO1Q1XQ3gQ3bQ4Hf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q4IO3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ4Hf0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2bepB0126pB0127pB0121Q30Q2fQ38Q18Q1=Q1=Q2dQ3FQ1=Q1=Q1<Q1SQ1AO1Q3dQ1UQ1AQ22f4f3O2O2S4JO3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ22f3f2O2O2S4KO3Q2|Q1SQ1AO1Q1VQ3gQ3bQ4Jf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3lQ4KO3Q3SQ1=Q1=Q1<Q1SQ1AO1Q3oQ1UQ1AQ22f6f5O2O2S4LO3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ22f5f4O2O2S4MO3Q2|Q1SQ1AO1Q1WQ3gQ3bQ4Lf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3IQ4MO3Q3mQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ22f8f7O2O2S4NO3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ22f7f6O2O2S4OO3Q2|Q1SQ1AO1Q1XQ3gQ3bQ4Nf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q4OO3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ4Nf0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2eepB0128pB0129pB0121Q30Q2iQ37Q18Q2gQ3CQ17Q1Hf1O3Q1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1VQ4>n0100000020001Q24O3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ24O3Q2|Q1SQ1AO1Q1VQ3gQ3bQ24f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1=Q1SQ1AO1Q3CQ17Q1Lf2O3Q1WQ1=Q1SQ1AO1Q3CQ17Q1Nf2O3Q1XQ1jQ1AO1n0100000020000n0100000020001Q24O3Q4=Q1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1WQ3Un0100000020001Q24O3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ24O3Q2|Q1SQ1AO1Q1WQ3gQ3bQ24f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3kQ24O3Q3TQ1=Q1=Q1<Q1SQ1AO1Q3rQ24O3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ24O3Q2|Q1SQ1AO1Q1XQ3gQ3bQ24f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q24O3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ24f0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2hepB0121Q30Q28Q36Q2yQ1:Q27O2Q30Q2<Q35Q2yQ29Q2;O2Q30Q2lQ34Q18Q18Q1=Q2=Q2jQ3KQ1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1VQ3Jn0100000020001Q1UQ1AQ2>f5f4f3O3O2S4PO3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ2>f4f3f2O3O2S4QO3Q2|Q1SQ1AO1Q1VQ3gQ3bQ4Pf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3VQ4QO3Q3GQ1=Q1=Q1<Q1SQ1AO1Q1=Q1SQ1AO1f0Q1WQ1=Q1SQ1AO1Q3CQ17Q1Nf8O3S4RQ1XQ1jQ1AO1n0100000020000n0100000020001Q1UQ1AQ2>f7f6f5O3O2S4SO3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ2>f6f5f4O3O2S4TO3Q2|Q1SQ1AO1Q1WQ3gQ3bQ4Sf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3nQ4TO3Q4RQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ2>f9f8f7O3O2S4UO3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ2>f8f7f6O3O2S4VO3Q2|Q1SQ1AO1Q1XQ3gQ3bQ4Uf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q4VO3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ4Uf0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2kepB012:pB0125pB0127pB0121Q30Q2oQ33Q18Q2@Q2mQ3DQ1=Q1=Q1<Q1SQ1AO1Q4:Q1UQ1AQ2Af3O1O2S4WO3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ2Af2O1O2S4XO3Q2|Q1SQ1AO1Q1VQ3gQ3bQ4Wf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q4>Q4XO3Q3jQ1=Q1=Q1<Q1SQ1AO1Q4?Q1UQ1AQ2Af5O1O2S4YO3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ2Af4O1O2S4ZO3Q2|Q1SQ1AO1Q1WQ3gQ3bQ4Yf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3UQ4ZO3Q3HQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ2Af7O1O2S4[O3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ2Af6O1O2S4\O3Q2|Q1SQ1AO1Q1XQ3gQ3bQ4[f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q4\O3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ4[f0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2nepB0120pB0121Q30Q2rQ32Q18Q1;Q2pQ3DQ1=Q1=Q1<Q1SQ1AO1Q4:Q1UQ1AQ2Cf3O1O2S4]O3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ2Cf2O1O2S4^O3Q2|Q1SQ1AO1Q1VQ3gQ3bQ4]f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q4>Q4^O3Q3jQ1=Q1=Q1<Q1SQ1AO1Q4?Q1UQ1AQ2Cf5O1O2S4_O3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ2Cf4O1O2S4`O3Q2|Q1SQ1AO1Q1WQ3gQ3bQ4_f0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3UQ4`O3Q3HQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ2Cf7O1O2S4aO3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ2Cf6O1O2S4bO3Q2|Q1SQ1AO1Q1XQ3gQ3bQ4af0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q4bO3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ4af0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2qepB012;pB0121Q30Q2uQ31Q18Q18Q2EQ2sQ3FQ1=Q1=Q1<Q1SQ1AO1Q3dQ1UQ1AQ2Ff4f3O2O2S4cO3Q3_pB112@f0Q1<Q1SQ1AO1Q1VQ1UQ1AQ2Ff3f2O2O2S4dO3Q2|Q1SQ1AO1Q1VQ3gQ3bQ4cf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3lQ4dO3Q3SQ1=Q1=Q1<Q1SQ1AO1Q3oQ1UQ1AQ2Ff6f5O2O2S4eO3Q3_pB112@f0Q1<Q1SQ1AO1Q1WQ1UQ1AQ2Ff5f4O2O2S4fO3Q2|Q1SQ1AO1Q1WQ3gQ3bQ4ef0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q3IQ4fO3Q3mQ1=Q1=Q1<Q1SQ1AO1Q3rQ1UQ1AQ2Ff8f7O2O2S4gO3Q3_pB112@f0Q1<Q1SQ1AO1Q1XQ1UQ1AQ2Ff7f6O2O2S4hO3Q2|Q1SQ1AO1Q1XQ3gQ3bQ4gf0O6Q3_Q3ipB212CpB012@Q1<Q1SQ1AO1Q1jQ1AO1Q4hO3Q2|Q1SQ1AO1Q1jQ1AO1Q3aQ3bQ4gf0O6Q3_Q3ipB212CpB012@n0112?00020100f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@n0112?01020101f1O1pB212?pB012@Q2tepB012<pB0127pB0121f1O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q2If0O6pB212@Q1sQ2zO1g01lYf6f5f4f3f2f1O6O6Q1hQ2zO1g01mXf6f5f4f3f2f1O6O6g01nVQ2zO1g01oJf6f5f4f3f2f1O6O6g020IQ2zO1ei2P4HrdrpB012Pi2Q3inppB012Qi2R3limpB012Ri2S2sppB012Si2T5mbasepB012Ti2U3brkpB012Ui2V8reservedpB012Vo").
Qed.

Definition munmap_safe_b (addr len : word) (h : VmMaps) : bool :=
  if negb (Z.eqb (bv_unsigned addr mod page_size) 0) || w_is0 len then true
  else
    let nZ := page_round_up_Z (bv_unsigned len) in
    if (TASK_SIZE <? bv_unsigned addr + nZ) then true
    else
      let n := Z_to_bv 64 nZ in
      map_has (vm_maps h) addr n || munmap_free_ok h addr nZ.

Definition mprotect_safe_b (addr len prot : word) (h : VmMaps) : bool :=
  if mprotect_grows_conflict_b prot then true
  else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
  else if w_is0 len then true
  else if (two_pow_64 <=? bv_unsigned addr + page_round_up_Z (bv_unsigned len)) then true
  else if mprotect_modeled_b prot then
    let nZ := page_round_up_Z (bv_unsigned len) in
    let n := Z_to_bv 64 nZ in
    (map_contains (vm_noaccess h) addr n && map_contains (vm_maps h) addr n)
    || (map_contains (vm_maps h) addr n && region_free (vm_noaccess h) addr n)
  else false.

Definition mmap_safe_b (addr len prot flags fd off : word) (h : VmMaps) : bool :=
  negb (mmap_noreserve_b flags) &&
  (if negb (mmap_off_aligned_b off) then true
   else if negb (mmap_anon_b flags) then false
   else if w_is0 len then mmap_plain_anon_b flags
   else if mmap_modeled_b prot flags off then true
   else if mmap_noaccess_b prot flags off then true
   else if mmap_fixed_noaccess_b prot flags off then
     let nZ := page_round_up_Z (bv_unsigned len) in
     let n := Z_to_bv 64 nZ in
     if (two_pow_64 <=? bv_unsigned addr + nZ) then true
     else if negb (bv_unsigned addr + nZ <=? alloc_top h) then false
     else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
     else if negb (0 <? bv_unsigned addr) then false
     else (region_free (vm_reserved h) addr n && map_contains (vm_maps h) addr n)
          || region_free (vm_reserved h ++ vm_maps h) addr n
          || region_free (vm_reserved h) addr n
   else false).

Lemma place_declined_b_null : forall kb h nZ,
  place_declined_b kb h (Z_to_bv 64 0) nZ = false.
Proof.
  intros kb h nZ. unfold place_declined_b. cbv zeta.
  assert (G0 : hint_address (Z_to_bv 64 0) = 0%Z).
  { unfold hint_address, page_round_down_Z. rewrite unsigned_lit by lia. reflexivity. }
  rewrite G0. reflexivity.
Qed.

Definition nsafe (n : node) (mo : Model) : Prop :=
  match n with
  | NOpen path => path_has_slash path = false /\ path_eqb path dotdot_path = false
  | NMmap addr len prot flags =>
      mmap_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                  (Z_to_bv 64 (-1)) (Z_to_bv 64 0) (m_vmmaps mo) = true
      /\ (mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true \/
          mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
          place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
            (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false)
  | NMunmap addr len => munmap_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (m_vmmaps mo) = true
  | NMprotect addr len prot =>
      mprotect_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (m_vmmaps mo) = true
      /\ region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo)))
           (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))) = true
  | _ => True
  end.

Section Generic.
Variable segs : list Segment.

Lemma sstep_svc_inv : forall ms mo x8 evs X,
  ms_svc_pending ms = Some x8 -> sstep segs (mkCfg ms mo) evs X ->
  (exists eff mo' mo'', syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) /\ m_halted mo' = None /\
                  materialize_model_accesses mo' (syscall_effect_accesses eff) = Some mo'' /\
                  X = SNext (mkCfg (nret ms eff) mo''))
  \/ (exists eff mo' evs0, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_halted mo' = None /\
                  materialize_model_accesses mo' (syscall_effect_accesses eff) = None /\
                  evs = [] /\ X = SError)
  \/ (exists eff mo' evs0 code, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_halted mo' = Some code /\
                  evs = evs0 ++ [ExitEv code (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (exists eff mo' evs0 sig, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_killed mo' = Some sig /\
                  evs = evs0 ++ [KillEv sig (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (syscall_spec (sys_input segs ms x8) mo Unmodeled /\ evs = [] /\ X = SError).
Proof.
  intros ms mo x8 evs X Hsvc Hst. inversion Hst; subst; try congruence;
    match goal with H : ms_svc_pending ms = Some ?x |- _ => rewrite Hsvc in H; inversion H; subst end.
  - left. eexists _, _, _. eauto.
  - right; left. eexists _, _, _. eauto 6.
  - right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; right. auto.
Qed.

Lemma killed_not_running : forall mo sig, m_killed mo = Some sig -> m_halted mo <> None.
Proof. intros mo sig Hk Hh. rewrite (m_killed_of_m_halted_none mo Hh) in Hk. discriminate. Qed.

Definition node_facts (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> nstep n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Lemma minv_lazy : forall mo, minv mo -> m_vm_lazy mo = [].
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))))))))). Qed.

Lemma minv_materialized : forall mo, minv mo -> m_vm_materialized mo = [].
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))))))))))). Qed.

Lemma minv_reader : forall mo, minv mo -> m_channel_reader mo = true.
Proof. intros mo H. unfold minv in H. tauto. Qed.

Definition vm_backed_bytes (h : VmMaps) : Z := live_bytes (vm_backed_maps h).

Lemma node_kit : forall ms mo n,
  node_facts ms mo n -> m_halted mo = None ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo' /\ sstep segs (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_svc_inv _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [Hh'' _]. congruence.
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [Hh'' _].
      exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp). rewrite nret_strip.
    eapply sstep_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + exists (strip eff), mo', evs. apply Hc. exact Hr.
    + exfalso. exact (Hnu Hr).
Qed.

Lemma exit_kit : forall ms mo x8 code,
  ms_svc_pending ms = Some x8 -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
     o = Ok (eff0 (Z_to_bv 64 0)) (with_halted code mo) []) ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted code mo)) /\ evs = [ExitEv code (m_fs mo)])
  /\ sstep segs (mkCfg ms mo) [ExitEv code (m_fs mo)] (SNext (mkCfg ms (with_halted code mo))).
Proof.
  intros ms mo x8 code Hsvc Hh Hchar. split.
  - intros evs X Hst. destruct (sstep_svc_inv _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code' & Hsp & Hh' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hh'. discriminate.
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hh'. discriminate.
    + apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & ->). cbn in Hh'. inversion Hh'; subst.
      split; reflexivity.
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hk'. discriminate.
    + exfalso. apply Hchar in Hsp. discriminate Hsp.
  - change [ExitEv code (m_fs mo)] with ([] ++ [ExitEv code (m_fs (with_halted code mo))]).
    eapply sstep_exit; [exact Hh|exact Hsvc| |reflexivity|reflexivity].
    apply Hchar. reflexivity.
Qed.

(* -------------------------------------------------------------------------
   The same kits over the filtered relation [Run.sstep_cfg] (forced-only port).  A syscall step of
   [sstep_cfg] is an [sstep] step whose outcome is not a spurious refusal; soundness is therefore only
   asked of non-spurious outcomes, and progress picks a non-spurious outcome by excluded middle
   ([FOCore.nonspurious_outcome_exists]).
   ------------------------------------------------------------------------- *)

Lemma in_sysno_si : forall ms x8, in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Lemma sstep_cfg_svc_inv : forall cfg ms mo x8 evs X,
  ms_svc_pending ms = Some x8 -> sstep_cfg segs cfg (mkCfg ms mo) evs X ->
  (exists eff mo' mo'', syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) /\
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff /\ m_halted mo' = None /\
     materialize_model_accesses mo' (syscall_effect_accesses eff) = Some mo'' /\
     X = SNext (mkCfg (nret ms eff) mo''))
  \/ (exists eff mo' evs0, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff /\ m_halted mo' = None /\
     materialize_model_accesses mo' (syscall_effect_accesses eff) = None /\ evs = [] /\ X = SError)
  \/ (exists eff mo' evs0 code, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     m_halted mo' = Some code /\ m_killed mo' = None /\
     evs = evs0 ++ [ExitEv code (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (exists eff mo' evs0 sig, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     m_killed mo' = Some sig /\ evs = evs0 ++ [KillEv sig (m_fs mo')] /\ X = SNext (mkCfg ms mo'))
  \/ (syscall_spec (sys_input segs ms x8) mo Unmodeled /\ evs = [] /\ X = SError).
Proof.
  intros cfg ms mo x8 evs X Hsvc Hst. inversion Hst; subst; try congruence;
    match goal with H : ms_svc_pending ms = Some ?x |- _ => rewrite Hsvc in H; inversion H; subst end.
  - left. eexists _, _, _. eauto 7.
  - right; left. eexists _, _, _. eauto 7.
  - right; right; left. eexists _, _, _, _. eauto 6.
  - right; right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; right. auto.
Qed.

(** [node_facts] over the filtered relation at the zlib re-issue's configuration: soundness is asked of
    non-spurious outcomes only, completeness also returns that the outcome is not spurious, and every
    outcome keeps the process running (so an exit or kill arm cannot hide behind the filter). *)
Definition node_facts_fo (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff -> nstep n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)
                  /\ ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> m_halted mo' = None) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Lemma node_kit_cfg : forall ms mo n,
  node_facts_fo ms mo n -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hh0 & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_cfg_svc_inv _ _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hns & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hns & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & Hk' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. congruence.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp & Hns). rewrite nret_strip.
    eapply sstep_cfg_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hns | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hs2 & Hns2).
      exists (strip eff2), mo2, evs2. exact (Hc _ _ _ Hs2 Hns2).
    + exfalso. exact (Hnu Hr).
Qed.

Lemma exit_kit_cfg : forall cfg ms mo x8 code,
  ms_svc_pending ms = Some x8 -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
     o = Ok (eff0 (Z_to_bv 64 0)) (with_halted code mo) []) ->
  (forall evs X, sstep_cfg segs cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted code mo)) /\ evs = [ExitEv code (m_fs mo)])
  /\ sstep_cfg segs cfg (mkCfg ms mo) [ExitEv code (m_fs mo)] (SNext (mkCfg ms (with_halted code mo))).
Proof.
  intros cfg ms mo x8 code Hsvc Hh Hchar. split.
  - intros evs X Hst.
    exact (proj1 (exit_kit ms mo x8 code Hsvc Hh Hchar) evs X (sstep_cfg_sub segs cfg _ _ _ Hst)).
  - change [ExitEv code (m_fs mo)] with ([] ++ [ExitEv code (m_fs (with_halted code mo))]).
    eapply sstep_cfg_exit; [exact Hh|exact Hsvc| |reflexivity|reflexivity].
    apply Hchar. reflexivity.
Qed.

(** A node whose syscall the forced-only configuration does not filter keeps its unfiltered facts. *)
Lemma node_facts_fo_of_node_facts : forall ms mo n,
  (forall x8, ms_svc_pending ms = Some x8 -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false) ->
  node_facts ms mo n -> node_facts_fo ms mo n.
Proof.
  intros ms mo n Hon (x8 & Hsvc & Hsnd & Hcpl & Hnu & Hpres).
  pose proof (Hon x8 Hsvc) as Hoff.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hc _. exact (Hsnd _ _ _ Hc).
  - intros rsp mo' evs HP. destruct (Hcpl _ _ _ HP) as (eff & Hst & Hc).
    exists eff. split; [exact Hst|]. split; [exact Hc|]. apply spurious_refusal_family_on. exact Hoff.
  - exact Hnu.
  - intros eff mo' evs Hc. exact (proj1 (Hpres _ _ _ (Hsnd _ _ _ Hc))).
  - exact Hpres.
Qed.

End Generic.

(** The filter reads the input through its number, its first argument and the outcomes the spec
    admits: two inputs that agree on those (the machine's and the node's) filter alike. *)
Lemma spurious_iff_of_checks : forall cfg i1 i2 m eff,
  in_sysno i1 = in_sysno i2 -> in_arg i1 0 = in_arg i2 0 ->
  (forall e, check_syscall i1 e m = check_syscall i2 e m) ->
  spurious_refusal_cfg cfg i1 m eff <-> spurious_refusal_cfg cfg i2 m eff.
Proof.
  intros cfg i1 i2 m eff Hno Ha0 Hc.
  unfold spurious_refusal_cfg, injected_family_off, refusal_b. rewrite Hno, Ha0.
  split; intros (H1 & H2 & (eff' & m' & evs' & Hs & Hr)); (split; [exact H1|]); (split; [exact H2|]);
    exists eff', m', evs'; (split; [| exact Hr]); apply check_syscall_ok_iff;
    [rewrite <- Hc | rewrite Hc]; apply check_syscall_ok_iff; exact Hs.
Qed.

Lemma w_is0_lit : forall z, 0 <= z < 2^64 -> w_is0 (Z_to_bv 64 z) = (z =? 0).
Proof. intros z Hz. unfold w_is0, bv_eqb. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma close_ebadf_outcome : forall fd i m o,
  fd_lookup (m_fds m) fd = None ->
  close_spec fd i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd i m o Hlk. unfold close_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Lemma set_tid_known_outcome : forall i m t0 o,
  m_tid m = Some t0 ->
  set_tid_address_spec i m o <-> o = Ok (mkEffect t0 [] []) m [].
Proof.
  intros i m t0 o Htid. unfold set_tid_address_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Htid in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Htid. split; reflexivity.
Qed.

Lemma exit_outcome : forall code i m o,
  exit_spec code i m o <-> o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_halted (bv_and code (Z_to_bv 64 255)) m) [].
Proof.
  intros code i m o. unfold exit_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma syscall_spec_93 : forall i m o,
  bv_unsigned (in_sysno i) = 93%Z ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_94 : forall i m o,
  bv_unsigned (in_sysno i) = 94%Z ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma read_ebadf_outcome : forall fd buf count i m o,
  fd_lookup (m_fds m) fd = None ->
  read_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o Hlk. unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Section PerNode.
Variable segs : list Segment.

Lemma facts_det : forall ms mo n x8 E mo1 evs1,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <-> o = Ok E mo1 evs1) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs <-> (rsp = strip E /\ mo' = mo1 /\ evs = evs1)) ->
  m_halted mo1 = None -> minv mo1 ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n x8 E mo1 evs1 Hsvc Hchar Hn Hh1 Hm1. exists x8. split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. apply Ok_inj in Hsp as (-> & -> & ->). apply Hn. repeat split; reflexivity.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). exists E. split; [reflexivity|]. apply Hchar. reflexivity.
  - intros Hsp. apply Hchar in Hsp. discriminate Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). auto.
Qed.

Lemma fd_lookup_filter : forall fds fd k, bv_eqb fd k = false ->
  fd_lookup (List.filter (fun p => negb (bv_eqb (fst p) fd)) fds) k = fd_lookup fds k.
Proof.
  induction fds as [|[k' e] fds IH]; intros fd k Hne; [reflexivity|].
  cbn [List.filter fst]. destruct (bv_eqb k' fd) eqn:E; cbn [negb fd_lookup].
  - apply bv_eqb_eq in E; subst k'. rewrite Hne. apply IH. exact Hne.
  - rewrite IH by exact Hne. reflexivity.
Qed.

Lemma fd_lookup_insert : forall fds fd e k,
  fd_lookup (fd_insert fds fd e) k = if bv_eqb fd k then Some e else fd_lookup fds k.
Proof.
  intros. unfold fd_insert. cbn [fd_lookup]. destruct (bv_eqb fd k) eqn:E; [reflexivity|].
  apply fd_lookup_filter. exact E.
Qed.

Lemma fd_lookup_remove : forall fds fd k,
  fd_lookup (fd_remove fds fd) k = if bv_eqb fd k then None else fd_lookup fds k.
Proof.
  intros. unfold fd_remove. destruct (bv_eqb fd k) eqn:E.
  - apply bv_eqb_eq in E; subst k. induction fds as [|[k' e] fds IH]; [reflexivity|].
    cbn [List.filter fst]. destruct (bv_eqb k' fd) eqn:E'; cbn [negb fd_lookup]; [exact IH|].
    rewrite E'. exact IH.
  - apply fd_lookup_filter. exact E.
Qed.

Lemma minv_with_fds : forall mo fds',
  minv mo ->
  fd_lookup fds' (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  fd_lookup fds' (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup fds' (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  (forall k e, fd_lookup fds' k = Some e ->
     fd_lookup (m_fds mo) k = Some e \/
     match e with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end) ->
  minv (with_fds fds' mo).
Proof.
  intros mo fds' (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd)
    H0 H1 H2 Hnew.
  unfold minv.
  change (m_fds (with_fds fds' mo)) with fds'. change (m_fs (with_fds fds' mo)) with (m_fs mo).
  change (m_tid (with_fds fds' mo)) with (m_tid mo). change (m_vm_lazy (with_fds fds' mo)) with (m_vm_lazy mo).
  change (m_vm_materialized (with_fds fds' mo)) with (m_vm_materialized mo).
  change (m_channel_reader (with_fds fds' mo)) with (m_channel_reader mo).
  split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
  split; [|split; [|split; [|split; [|split; [|split; [exact MT|split; [|split; [|split; [|split; [|split; [exact ML|
    split; [exact MM|split; [|split; [|split; [|split; [|exact MRd]]]]]]]]]]]]]]]].
  10: { intros k i s st Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MSt _ _ _ _ H)|destruct H]. }
  10: { intros k c Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MEv _ _ H)|destruct H]. }
  10: { intros k f Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MDg _ _ H)|destruct H]. }
  10: { intros k i af Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MAn _ _ _ H)|destruct H]. }
  - intros k c Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MC _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MF _ _ _ H)|exact H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MW _ _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MA _ _ _ H)|destruct H].
  - intros k p off Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MR _ _ _ H)|destruct H].
  - intros k s Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MS _ _ H)|destruct H].
  - intros k i w Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MP _ _ _ H)|destruct H].
  - intros k rd wr Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MN _ _ _ H)|destruct H].
  - intros k Hk. destruct (Hnew _ _ Hk) as [H|H]; [exact (MU _ H)|destruct H].
Qed.

Lemma minv_open_insert : forall mo ent,
  minv mo ->
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
  minv (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo).
Proof.
  intros mo ent Hminv Hfree Hent. pose proof Hminv as (M0 & M1 & M2 & _).
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (Hne : forall k e, fd_lookup (m_fds mo) k = Some e -> bv_eqb fd k = false).
  { intros k e Hk. destruct (bv_eqb fd k) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k. congruence. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k e. rewrite fd_lookup_insert. destruct (bv_eqb fd k).
  - intros H. inversion H; subst. right. exact Hent.
  - intros H. left. exact H.
Qed.

Lemma minv_update_file : forall mo k p off off',
  minv mo -> fd_lookup (m_fds mo) k = Some (FdFile p off) ->
  minv (with_fds (fd_insert (m_fds mo) k (FdFile p off')) mo).
Proof.
  intros mo k p off off' Hminv Hk. pose proof Hminv as (M0 & M1 & M2 & MC & MF & _).
  assert (Hne : forall k' c, fd_lookup (m_fds mo) k' = Some (FdChannel c) -> bv_eqb k k' = false).
  { intros k' c Hk'. destruct (bv_eqb k k') eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k'. congruence. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k' e. rewrite fd_lookup_insert. destruct (bv_eqb k k').
  - intros H. inversion H; subst. right. exact (MF _ _ _ Hk).
  - intros H. left. exact H.
Qed.

Lemma minv_remove : forall mo fd, minv mo -> 3 <= fd < 2^32 ->
  minv (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo).
Proof.
  intros mo fd Hminv Hfd. pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hne : forall z, 0 <= z < 3 -> bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 z) = false).
  { intros z Hz. unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_remove; rewrite ?Hne by lia; try assumption.
  intros k e. rewrite fd_lookup_remove. destruct (bv_eqb _ k); [discriminate|]. intros H. left. exact H.
Qed.

Lemma m_fds_with_tid : forall mo t, m_fds (with_tid t mo) = m_fds mo. Proof. reflexivity. Qed.
Lemma m_fs_with_tid : forall mo t, m_fs (with_tid t mo) = m_fs mo. Proof. reflexivity. Qed.
Lemma m_tid_with_tid : forall mo t, m_tid (with_tid t mo) = Some t. Proof. reflexivity. Qed.
Lemma m_vm_lazy_with_tid : forall mo t, m_vm_lazy (with_tid t mo) = m_vm_lazy mo. Proof. reflexivity. Qed.

Lemma m_vm_materialized_with_tid : forall mo t, m_vm_materialized (with_tid t mo) = m_vm_materialized mo. Proof. reflexivity. Qed.

Lemma minv_with_tid : forall mo t, minv mo -> 0 < bv_unsigned t < PID_MAX_ENVELOPE -> minv (with_tid t mo).
Proof.
  intros mo t (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd) Ht.
  unfold minv.
  rewrite m_fds_with_tid, m_fs_with_tid, m_tid_with_tid, m_vm_lazy_with_tid, m_vm_materialized_with_tid.
  change (m_channel_reader (with_tid t mo)) with (m_channel_reader mo).
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|]. split; [exact MF|].
  split; [exact MW|]. split; [exact MA|]. split; [exact MR|]. split; [|split; [exact MS| split; [exact MP| split; [exact MN| split; [exact MU| split; [exact ML| split; [exact MM|
    split; [exact MSt| split; [exact MEv| split; [exact MDg| split; [exact MAn| exact MRd]]]]]]]]]]].
  intros t' Heq. inversion Heq; subst. lia.
Qed.

Lemma std_chan : forall mo fd, minv mo -> (fd = 1 \/ fd = 2) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd)) /\
  w_is0 (Z_to_bv 64 fd) = false.
Proof.
  intros mo fd (M0 & M1 & M2 & _) [-> | ->]; split; first [exact M1 | exact M2 | reflexivity].
Qed.

Lemma minv_fd_cases : forall mo k e,
  minv mo -> fd_lookup (m_fds mo) k = Some e ->
  (exists c, e = FdChannel c /\ bv_unsigned k < 3) \/ e = FdDir \/
  (exists p off d, e = FdFile p off /\ fs_lookup (m_fs mo) p = Some d).
Proof.
  intros mo k e (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & _) Hk.
  destruct e as [c|p off|p off|p off|p off| |s|i w|rd wr| |si sside sst|ectx|fam|ai aaf].
  - left. exists c. split; [reflexivity| exact (MC _ _ Hk)].
  - right; right. destruct (fs_lookup (m_fs mo) p) as [d|] eqn:E.
    + exists p, off, d. auto.
    + exfalso. exact (MF _ _ _ Hk E).
  - exfalso. exact (MW _ _ _ Hk).
  - exfalso. exact (MA _ _ _ Hk).
  - exfalso. exact (MR _ _ _ Hk).
  - right; left. reflexivity.
  - exfalso. exact (MS _ _ Hk).
  - exfalso. exact (MP _ _ _ Hk).
  - exfalso. exact (MN _ _ _ Hk).
  - exfalso. exact (MU _ Hk).
  - exfalso. exact (MSt _ _ _ _ Hk).
  - exfalso. exact (MEv _ _ Hk).
  - exfalso. exact (MDg _ _ Hk).
  - exfalso. exact (MAn _ _ _ Hk).
Qed.

Lemma close_facts : forall ms mo fd,
  at_node segs (NClose fd) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NClose fd).
Proof.
  intros ms mo fd (Hsvc & Hfd & Ha0) Hminv Hh.
  assert (Hd : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 57)) mo o <->
                         close_spec (Z_to_bv 64 fd) (sys_input segs ms (Z_to_bv 64 57)) mo o).
  { intros o. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (Z_to_bv 64 0) [] []) (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo) []);
      [exact Hsvc | | | exact Hh | apply minv_remove; [exact Hminv| exact Hfd]].
    + intros o. rewrite Hd. apply (close_outcome _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold eff0. rewrite strip_mkEffect. tauto.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (errno_ret EBADF) [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite Hd. apply (close_ebadf_outcome _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma ioctl_facts : forall ms mo fd req,
  at_node segs (NIoctl fd req) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NIoctl fd req).
Proof.
  intros ms mo fd req (Hsvc & Hfd & Hreq & Ha0 & Ha1) Hminv Hh. subst req.
  pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hl : exists c, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel c)).
  { assert (fd = 0 \/ fd = 1 \/ fd = 2) as [-> | [-> | ->]] by lia; eexists; eassumption. }
  destruct Hl as [e Hlk].
  apply (facts_det ms mo _ (Z_to_bv 64 29) (mkEffect (errno_ret ENOTTY) [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
  - intros o. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hlk); [discriminate|]. vm_compute. reflexivity.
  - intros rsp mo' evs. cbn [nstep]. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma set_tid_facts : forall ms mo,
  at_node segs NSetTid ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo NSetTid.
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p'2g001Og021gS10g022]p,4segsg024>S11f1O3g020IS12f1O1g00>;S13g009;S14g002VS15g0039S16g003WS17Q17Q17Q17Q17Q17g004<S18O1O1O1S19O1O1O1O1S1:O1S1;O1S1<g025^S1=f2O1g0153Q1;O1S1>O3S1?g01Z@S1@f3O1Q1<g004aS1AQ1<f0O2Q13Q1<Q1@f4O1f0O3Q14Q1;Q13Q1<Q1@f6O1f0O3g026Up,4segsf8f7Q11O4i204HtidpB1120f1Q1;Q13Q1<Q1@f7O1g01RmS1BQ1;f0O2S1CO3g0289f9f8Q11g00?2Q1:g007aQ17Q17Q17Q17Q17g007<Q18O1O1O1O1O1O1O1S1DO2S1Eg029dS1Ff1g00Y=S1Gg008[S1HQ1;g0000S1IQ15Q16Q19O1O1O1O2O1S1JQ1GQ1HQ1;Q1;O2O1S1KQ1KQ1Gg02:bS1LO1Q1GQ1HQ1;g00H2O2O1S1MO6S1Nf8Q1Gg02;ZS1OO1f7g02<PS1Pg02=HS1QO1g02>FS1Rg02>_S1Sg02?ZS1Tp,4segsf:Q1EO3S1Uf9f0O3S1Vg02@PS1WQ1Uf9f0O3O2g02A]S1Xp-0Q1Rg02BWS1YQ1SQ1Tp,4segsf;Q1EO3S1Zf:f1O3S1[Q1WQ1Zf:f1O3f0Q13Q1PQ1QO1f1g02CHS1\Q1QQ1Ff3Q1JQ1KQ1KQ1GQ1LO1Q1MO6S1]f:Q1GQ1OO1O4O3S1^Q1^g02D@S1_p-0Q1^O2O9i215lemmapB0121g02DlS1`Q1Uf9f0Q1Ag009]Q1DO2S1aO4g02FWQ1Uf9f2f0f1O5O2i221opB0122g02HFS1bQ10Q1IQ1OO1g00RZS1cQ1<Q1BQ1;f4O2Q1<Q1Rg00=`S1dQ13Q1IQ1OO1f1Q1GQ1OO1O3S1eg02IdS1fQ1;Q1;Q1dQ13Q1bf4g02J>S1gf0O1O3S1hQ14Q1;p-0f1Q1dQ13Q1;f1f0O3S1iQ13Q10f4f>O3S1jO2Q1dQ1dg00@XS1kg00GTS1lg00BJS1mQ1:f0O2S1nO2Q1kQ1ng01[4S1oO2O2S1pQ13Q10f3g02K\S1qf0f=O2S1rO3O2i231xi242t0n10112300021012400O2i251tpB0125O2O2Q1dQ13Q1bf3g02LSS1sQ1Ff5Q1JQ1KQ1KQ1GQ1LO1Q1MO6S1tO1O3Q1dQ13Q10f2f<O3S1uQ1eO2S1vO2O2pB0122Q1cQ1bQ1Ff4Q1JQ1KQ1KQ1GQ1LO1Q1MO6S1wQ1bQ1RQ1dQ1eQ1fQ1;Q1;Q1dQ13Q1bf4Q1Ff0Q1JQ1KQ1KQ1GQ1LO1Q1MO6S1xO3Q1dQ13Q1;f0f6O3Q13Q10f3f=O3S1yO2O2pB0125O2S1zO2S1{Q1dQ13Q1bf3f0O3Q1vO2O2i261rpB0126g00OOS1|Q1dQ13Q1IQ1OO1f0Q1GQ1OO1O3S1}Q1fQ1;Q1;Q1dQ13Q1bf3Q1xO3Q1dQ13Q1;f0f5O3Q1uO2S1~O2pB0125O2O2S20Q1dQ13Q1bf3Q1tO3S21Q1vO2pB1000Q1dQ13Q1bf2Q1wO3Q1dQ13Q10f1f;O3Q1}O2S22O2S23Q1{pB1000Q20Q1dQ1eQ1zQ1dQ13Q1bf4Q1Ff6Q1JQ1KQ1KQ1GQ1LO1Q1MO6S24O3Q1dQ1yQ13Q1IQ1OO1f2Q1GQ1OO1O3S25O2O2f0Q13Q1IQ1OO1f3Q1GQ1OO1O3Q1cQ1IQ1OO1Q1GQ1OO1Q1IQ1OO1Q1fQ1;Q1;Q1dQ13Q1bf8Q1xO3Q1dQ13Q1;f0f:O3Q13Q10f7fAO3S26O2O2pB0125S27O2Q1dQ13Q1bf8Q1Ff:Q1JQ1KQ1KQ1GQ1LO1Q1MO6S28O3S29Q1dQ26Q1eO2O2pB1000i273evspB0127Q1fQ1;Q1;Q1dQ13Q1bf7Q1xO3Q1dQ13Q1;f0f9O3Q13Q10f6f@O3S2:O2O2pB0125O2Q1fQ1;Q27Q1dQ29Q1dQ26Q13Q1IQ1OO1Q1GQ1OO1Q1GQ1OO1O3S2;O2O2f0Q1;Q1dQ13Q1bf:Q1xO3Q1dQ13Q1;f0f<O3Q13Q10f9fCO3O2O2Q1dQ13Q1bf;Q1NO3Q1dQ13Q1;f1f=O3Q13Q10f:fDO3O2Q1dQ13Q1bf<Q1Ff>Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2<O3Q1dQ13Q10f;fEO3Q2;O2O2f0Q13Q1bf=Q1]O3Q1cQ1bQ1wQ1bQ1dQ13Q1;f5fAO3S2=Q13Q10f>fHO3S2>O2Q1dQ13Q1bf1Q1FfBQ1JQ1KQ1KQ1GQ1LO1Q1MO6S2?O3Q1dQ13Q10f?fIO3Q2;O2S2@O2pB1000i283rsppB0128Q1dQ13Q1;f4f@O3Q13Q10f=fGO3O2Q1dQ2=Q2>Q1dQ13Q1bQ24Q2?O3Q2@O2f0Q13Q1;f7fCO3Q1cQ1;fDQ1;Q13Q10fBfLO3Q1dQ13Q1bQ1NQ1FfFQ1JQ1KQ1KQ1GQ1LO1Q1MO6S2AO3Q1dQ13Q10fCfMO3Q2;O2O2pB1000pB0125Q13Q10fAfKO3Q1cQ10fLQ10Q1dQ13Q1bQ2AQ2AO3Q1dQ13Q10f0fMO3Q2;O2O2i293mo'pB0129Q1|Q13Q1bQ1FfEQ1JQ1KQ1KQ1GQ1LO1Q1MO6S2BQ2BO3Q1dQ13Q10fLfLO3S2CQ2;O2Q1AQ1bQ2BO2Q1|Q2CQ2;Q1AQ10fLO2Q1AQ1IQ1OO1Q1GQ1OO1O2S2DO4O4fBf0O6i2:1HpB012:f8f0O6pB012:f1f0O2n2001000010121000000pB012:f>f0O6pB012:f1f0O2n2101000010121000000pB012:pB0125f1f0O2n2011000010121123000pB012:f4f0O6pB012:f1f0O2n2011000010121000000pB012:Q23Q1dQ21Q1vQ1dQ25Q1fQ1;Q1;Q1dQ13Q1bf5Q1xO3Q1dQ13Q1;f0f7O3Q1jO2O2pB0125O2O2f0Q13Q1bf5Q1Ff7Q1JQ1KQ1KQ1GQ1LO1Q1MO6O3Q1cQ1bQ1Ff8Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2EQ1bQ1dQ2:Q13Q1IQ1OO1f5Q1GQ1OO1O3S2FO2Q1dQ13Q1IQ1OO1f6Q1GQ1OO1O3S2GQ1fQ1;Q1;Q1dQ13Q1bf2Q1xO3Q1dQ13Q1;f0f;O3Q13Q10f8fBO3S2HO2S2IO2pB0125O2O2pB1000pB0128Q1dQ13Q10f5f?O3Q13Q1IQ1OO1f4Q1GQ1OO1O3S2JO2Q1dQ2:Q2FQ1dQ2GQ1fQ1;Q1;Q1dQ13Q1bQ1Ff;Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2KQ1xO3Q2IO2pB0125O2O2f0Q2HQ1cQ10fCQ10Q13Q1IQ1OO1f9Q1GQ1OO1O3Q1dQ13Q1IQ1OO1f:Q1GQ1OO1O3Q1fQ1;Q1;Q1dQ13Q1bQ1Ff?Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2LQ1xO3S2MQ1dQ13Q1;f0f?O3S2NQ13Q10f2fFO3O2O2pB0125O2O2pB1000pB0129Q13Q1IQ1OO1f8Q1GQ1OO1O3Q1cQ1IQ1OO1Q1GQ1OO1Q1IQ1OO1Q1dQ1}Q1fQ1;Q1;Q1dQ2MQ1dQ2NQ13Q10fFfFO3O2O2pB0125O2O2pB0127Q1|Q2;Q1fQ1;Q1;Q1dQ13Q1bQ2<Q1xO3Q1dQ13Q1;f0f>O3Q13Q10fEfEO3O2O2pB0125S2OO2Q2Dg02N2S2PQ1;Q2Of=Q1|Q13Q1bQ1Ff=Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2QQ2QO3Q1dQ13Q1;f=f=O3S2RQ13Q10fDfDO3S2SO2Q1AQ1bQ2QO2Q1|Q2RQ2SQ1AQ1;f=O2Q1AQ10fDO2O4O4O4O4f9f0O6pB012:f9f0O6pB012:f1f0O2n2001000010121000000pB012:f6f0O6pB012:f1f0O2n2101000010121000000pB012:O4Q1sQ1wO1S2Tg02NLS2Uf4Q1JQ1KO3O6Q1RQ1dQ1}Q1fQ1;Q1;Q1dQ13Q1bf3Q1gf0O1O3Q1~O2pB0125O2O2Q1dQ13Q1bf2Q2TO3Q22O2S2VO2eQ1@f;O1f3O6Q1Rg02P4S2WQ11f;f2f1f0O5Q2VO2epB0127pB0129pB0128f5f6O<pB0120pB0124f0O1Q13Q1<Q1@f5O1Q1>O3Q2PQ1;Q1;Q1dQ13Q1<g02QSS2Xf8O1Q1CO3Q1dQ1QQ10Q1IQ1OO1Q1SQ1Tp,4segsf;f3O3f:Q1\Q1Qf2f1f0O4S2YO3Q2WQ11f;Q1sf3O1f2f1O5S2ZpB1000pB1127pB1129i2;3effpB112;Q1dQ1bQ10Q1IQ1OO1Q2WQ11f:f2f1f0O5S2[Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f4O3S2\Q1SQ1Tp,4segsf=f5O3f<Q1\Q1bf0f3f2O4S2]O3O2pB012;O2pB1000pB1127pB1129pB1128Q1dg01FJS2^Q1SQ1Tp,4segsf8f0O3f7g02RYS2_Q1QO1O3O1Q1bQ10Q1IQ1OO1Q2[Q1dQ1?Q12f2O1O2S2`pB1000pB1127pB1129pB1128S2aO2O2O2O2i2<2x8pB012<Q1EQ1|Q13Q1<Q2Xf7O1Q1BQ1;Q1EO2O3Q1dQ1QQ10Q1IQ1OO1Q1SQ1Uf9Q2YO3Q2WQ11f:Q1sf3O1f2f1O5pB1000pB1127pB1129pB112;Q1dQ1bQ10Q1IQ1OO1Q2WQ11f9f2f1f0O5S2bQ1fQ1bQ1bQ1dQ2\Q1SQ1Tp,4segsf<Q1EO3f;Q2]O3O2pB012;O2pB1000pB1127pB1129pB1128Q1dQ2^Q1SQ1Tp,4segsf7Q1EO3f6Q2_Q1QO1O3O1Q1bQ10Q1IQ1OO1Q2bQ2`pB1000pB1127pB1129pB1128O2O2O2f5Q1PQ1QO1Q1RQ1SQ1Tp,4segsf8Q1EO3S2cf7f0O3S2dQ1WQ2cf7f0O3O2Q1Xp-0Q1RQ1YQ1SQ1Tp,4segsf9Q1EO3S2ef8f1O3Q1WQ2ef8f1O3f0Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f2Q1\Q1QQ1xQ1qf0f9O2Q1GQ1OO1O4O3O2pB0125O2S2fQ2fQ1_p-0Q2fO2O9pB0121Q1`Q2cf7f0Q1aO4g02SQQ2cf7f0f1O4O2pB0122Q1PQ1QO1Q1RQ2dQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f1Q1\Q1QQ1xQ1qf0f8O2Q1GQ1OO1O4O3O2pB0125O2O2pB1122Q1|Q1QQ10Q1IQ1OO1Q1SQ1Zf:Q2YO3S2gQ2ZpB1000pB1127pB1129pB112;Q1dQ1bQ10Q1IQ1OO1Q2[Q1fQ1bQ1bQ1dQ2\Q1SQ1Tp,4segsf=Q1EO3S2hf<Q2]O3O2pB012;O2pB1000pB1127pB1129pB1128S2iQ1dQ2^Q1SQ2cf7Q2_Q1QO1O3S2jO1S2kQ2aO2S2lO2Q1QQ10Q1IQ1OO1Q2gQ1PQ1QO1Q1dQ1SQ2hf<f0O3Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f2Q1\Q1QQ1xQ1qf0f>O2Q1GQ1OO1O4S2mO3O2pB0125O2pB1000S2nQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f1Q1\Q1QQ1xQ1rQ1GQ1OO1O4S2oO3O2pB0125O2Q1SQ1Tp,4segsf>Q1EO3f=f1O3S2ppB1000Q2pQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f3Q1\Q1QQ1xQ1qf0f?O2Q1GQ1OO1O4O3O2pB0125O2pB1000f5f0O1f1n2111000010120000000pB0122Q1PQ1QO1Q2npB1122f0Q1\Q1Qf4f3f2O4f1O2Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q1\Q1Qf5f4f3O4Q2oO3O2pB0125O2Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q1\Q1Qf6f5f4O4Q2mO3O2pB0125Q2WQ11f>Q1sf6O1f5f4O5f0Q1;Q1dQ1pQ13Q1PQ1QO1Q1\Q1Qf8f7f6O4Q1\Q1QQ1xQ1qf0f@O2S2qQ1GQ1OO1O4O3O2Q1dQ1dQ1kQ1lQ1mQ1:f1O2S2rO2Q1kQ2rQ1oO2O2S2sQ13Q1PQ1QO1Q1\Q1Qf9f8f7O4Q1\Q1QQ1NQ1qf1fAO2Q1GQ1OO1O4O3Q2WQ11fBQ1sf:O1f9f8O5f0Q1dQ1kQ1lQ1mQ1:f3O2S2tO2Q1kQ2tQ1oO2O2S2uQ13Q1PQ1QO1Q1\Q1Qf<f;f:O4Q1\Q1QQ1wQ1qf4fDO2Q1GQ1OO1O4O3g02UBQ1Qf=Q1tf<Q1qf5fEO2S2vf;Q1GQ1OO1f0O8Q1dQ13Q1Qf=Q1tO3Q1dQ13Q10f<Q2vO3Q13Q1IQ1OO1f;Q1GQ1OO1O3O2O2Q1dQ13Q1Qf>Q24O3Q1dQ13Q10f=Q1qf6fFO2O3Q13Q1IQ1OO1f<Q1GQ1OO1O3O2Q2WQ11fGQ1sf?O1f>f=O5f0Q13Q1Qf@Q2EO3Q1cQ1QQ1Ff9Q1JQ1KQ1KQ1GQ1LO1Q1MO6S2wQ1QQ1dQ13Q10fAQ1qf:fJO2O3S2xQ13Q1IQ1OO1f@Q1GQ1OO1O3S2yO2Q2WQ11fKQ1sf1O1fBfAO5pB1000pB012;Q1dQ13Q10f@Q1qf9fIO2O3Q13Q1IQ1OO1f?Q1GQ1OO1O3O2Q1dQ2xQ2yQ2WQ11fKQ1sQ2KO1fBfAO5f0Q13Q10fCQ1qf<fLO2O3Q1cQ10Q1qf=fMO2Q10Q13Q1IQ1OO1fDQ1GQ1OO1O3Q2WQ11fOQ1sQ2LO1S2zf1fEO5pB1000pB0129Q13Q1IQ1OO1fCQ1GQ1OO1O3Q1cQ1IQ1OO1Q1GQ1OO1Q1IQ1OO1Q2WQ11fOQ2zQ1qf?fOO2S2{f0O5pB0127Q1cQ1<Q1>Q1<Q1dQ2;Q1fQ1;Q1;Q1dQ13Q1bQ1sQ1Ff@Q1JQ1KQ1KQ1GQ1LO1Q1MO6O1Q1gf0O1O3Q14Q1;p-0f1Q1dQ1iQ13Q10Q1qfAfQO2fQO3O2Q1dQ1pQ13Q10Q1qf@fPO2Q1qf0fPO2O3O2n10112300021012400O2pB0125O2O2pB0122Q1|Q2;Q1fQ1;Q1;Q1dQ13Q1bQ2zQ1gf0O1O3Q1dQ1pQ13Q10Q2{Q1qf0fOO2S2|O3O2O2pB0125S2}O2Q2DQ2PQ1;Q2}f>Q1cQ1bQ2<Q1bQ1dQ13Q1bf0Q1gf?O1O3Q1dQ1dQ1kQ1lQ1mQ1:f?O2S2~O2Q1kQ2~Q1oO2O2Q13Q10Q2{Q2{O3O2O2pB0126Q1|Q13Q1bQ2<Q2<O3Q1dQ1dQ1kQ1lQ1mQ1:f>O2S30O2Q1kQ30Q1oO2O2S31Q13Q10Q1qf>fNO2S32Q32O3S33O2S34Q1AQ1bQ2<O2Q1|Q31Q33f:Q1AQ10Q32O2O4O4Q1dQ13Q1bQ2<Q1gf>O1O3Q34O2eQ1sQ2<O1S35Q2Uf>Q1JQ1KO3O6O4O4Q1@fNO1fHO6Q2WQ11fNQ35Q32Q1GQ1OO1O5efDf0O6pB012:fDf0O6pB012:f1f0O2n2001000010121000000pB012:fAf0O6pB012:f1f0O2n2101000000121000000i2=3HsppB212=pB012=i2>2HtpB012>f1f0O2n2011000000121000000pB012:pB0125f1f0O2n2011000000121123000pB212=pB212:pB012=pB0127pB0129pB012;Q1|Q2iQ2lQ1bQ10Q1IQ1OO1Q2[g01<[S36Q1<Q1@f;O1Q1<Q1dQ25Q1fQ1;Q1;Q1dQ13Q1bf5Q1gf0O1O3S37Q14Q1;p-0f1Q1dQ1iQ13Q10f5f>O3O2Q1dQ1pQ13Q10f4Q1rO3O2S38n10112300021012400O2pB0125O2O2pB0122f0Q1>f5O6S39Q1dQ1eQ1fQ1;Q1;Q1dQ1hQ1dQ1pQ13Q10f3Q1qf0f<O2S3:O3O2O2pB0125O2O2S3;Q1dQ25Q1fQ1;Q1;Q1dQ37Q38O2pB0125O2S3<Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f6O3Q1SQ1Tp,4segsf?Q1EO3f>Q1\Q1bf0f5f4O4O3O2pB012;O2f0Q2JQ1cQ1IQ1OO1Q1GQ1OO1Q1IQ1OO1Q1fQ1;Q1;Q1dQ13Q1bf9Q1gf0O1O3Q1dQ1pQ13Q10f8Q1qf0fAO2O3O2O2pB0125S3=O2Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f:O3S3>Q1SQ1Tp,4segsfCQ1EO3S3?fBQ1\Q1bf0f9f2O4O3O2pB012;O2pB1000pB0127Q1fQ1;Q1;Q1dQ13Q1bf8Q1gf0O1O3Q1dQ1pQ13Q10f7Q2qO3O2O2pB0125O2S3@Q1fQ1;Q3=Q1fQ1bQ1bQ1dQ3>Q1SQ3?fBQ1\Q1bf0f9Q1GQ1OO1O4O3O2pB012;O2f0Q1;Q1dQ13Q1bf;Q1gf0O1O3Q1dQ1pQ13Q10f:Q1qf0fCO2O3O2O2S3AQ1dQ13Q1bf<Q1gf1O1O3S3BQ1dQ2sQ13Q10f;Q1qf1fDO2O3O2S3CQ1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f>O3Q1SQ1Tp,4segsfGQ1EO3fFQ1\Q1bf0f=Q1GQ1OO1O4O3O2pB012;O2f0Q13Q1bf>Q1gf3O1O3S3DQ1cQ1bQ1gf4O1Q1bQ1dQ1dQ1kQ1lQ1mQ1:f5O2S3EO2Q1kQ3EQ1oO2O2S3FQ13Q10f?Q1qf5fHO2O3S3GO2Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1f2O3Q1SQ1Tp,4segsfKQ1EO3fJQ1\Q1bf0fAQ1GQ1OO1O4O3S3HO2pB012;O2pB1000pB0128Q1dQ1dQ1kQ1lQ1mQ1:f4O2S3IO2Q1kQ3IQ1oO2O2Q13Q10f>Q1qf4fGO2O3O2S3JQ1dQ3FQ3GQ1fQ1bQ1bQ1dQ13Q1bQ1sf0O1Q1gf7O1O3Q3HO2pB012;O2f0Q1dQ1kQ1lQ1mQ1:f7O2S3KO2Q1kQ3KQ1oO2O2S3LQ13Q10fBQ1qf8fKO2O3S3MQ1cQ10Q1qf9fLO2S3NQ10Q1fQ1bQ1bQ1dQ13Q1bQ1sf0O1Q1gf;O1O3Q1SQ1Tp,4segsfOQ1EO3S3OfNQ1\Q1bf0f1Q1GQ1OO1O4O3O2pB012;O2pB0129Q2PQ1bQ1bQ1dQ13Q1bQ1sf0O1Q1gf:O1O3Q1SQ1Tp,4segsfNQ1EO3S3PfMQ1\Q1bf0Q1qf:fMO2S3QQ1GQ1OO1O4O3O2pB012;Q2wQ1|Q13Q1bQ1sQ2wO1Q1gf9O1O3Q1SQ1Tp,4segsfMQ1EO3fLQ1\Q1bQ2wQ3NQ1GQ1OO1O4O3Q1AQ1bQ1gf9O1O2Q1PQ1QO1Q1dQ1SQ3PfMf0O3Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f2Q1\Q1QQ1xQ2|Q1GQ1OO1O4O3O2pB0125O2S3RpB1000Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f1Q1\Q1QQ1xQ1qf0fNO2Q1GQ1OO1O4S3SO3O2pB0125O2Q1SQ3OfNf1O3pB1000S3TQ3RQ1SQ1Tp,4segsfPQ1EO3fOf2O3pB1000fFf0O1f0n2111000010120000000pB0122Q1PQ1QO1Q3TpB1122f0Q1\Q1bQ28Q3QQ1GQ1OO1O4S3UQ2PQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q1\Q1bQ2KQ1qf;fNO2Q1GQ1OO1O4Q3SO3O2pB0125f:Q1|Q1dQ1kQ1lQ1mQ1:f:O2S3VO2Q1kQ3VQ1oO2O2Q13Q1PQ1QO1Q3UQ1\Q1QQ28Q3QQ1GQ1OO1O4S3WO3f2Q1AQ1PQ1QO1Q3WO2O4O4O2pB212:O4O4fCf0O6pB012:pB012>f1f0O2n2001000000121000000pB012:f?f0O6pB012:f1f0O2n2001000000121000000pB012:pB0125f1f0O2n2011000000121123000pB012:f5f0O6pB012:f1f0O2n2011000000121000000i2?2HnpB212?pB012?pB0127pB0129pB0128Q1|Q2kQ2aQ2jQ1PQ1QO1Q1dQ1VQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f2Q1\Q1QQ1xQ1qf0f;O2Q1GQ1OO1O4S3XO3O2pB0125O2pB1000S3YQ1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f1Q1\Q1QQ1xQ1qf0f:O2Q1GQ1OO1O4S3ZO3O2pB0125O2Q1[pB1000Q1[Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1f3Q1\Q1QQ1xQ3:Q1GQ1OO1O4O3O2pB0125O2pB1000f2f0O1f1n2111000010120000000pB0122Q1PQ1QO1Q3YpB1122f0Q2_Q1QO1f1O2Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q2_Q1QO1Q3ZO3O2pB0125O2Q1fQ1;Q1;Q1dQ1pQ13Q1PQ1QO1Q2_Q1QO1Q3XO3O2pB0125g01>^S3[f0Q1;Q1dQ1pQ13Q1PQ1QO1Q2_Q1QO1Q2oO3O2Q1dQ2sQ13Q1PQ1QO1Q2_Q1QO1Q1\Q1QQ1NQ1qf1f>O2Q1GQ1OO1O4O3Q3[f0Q2uQ13Q1PQ1QO1Q2_Q1QO1Q1\Q1QQ1wQ1qf4fAO2Q1GQ1OO1O4O3Q36Q1PQ1QO1Q2_Q1QO1Q1PQ1QO1Q1PQ1Qp-0f0Q3[g018fi2@1mn10112200023012312@12700i2A1epB012Ag008?Q1\Q1QQ1tQ1qf5fBO2Q1GQ1OO1O4f0O6Q3[g01?;Q3[f0O2pB212:pB012=i2B2_HpB012Bf1f0O2n2011000000121000000pB012:pB0125f1f0O2n2011000000121123000pB212=pB212:pB012=Q2keQ1bQ10Q1IQ1OO1Q2[Q39Q3;Q1dQ25Q3<Q1dQ13Q1<Q1=f4O1Q1>O3Q12f4O1O2f0Q2JQ3@Q1fQ1;Q3=Q1dQ13Q1<Q1=f8O1Q1>O3Q12f8O1O2f0Q1;Q3AQ1dQ3BQ3CQ1dQ13Q1<Q1=f<O1Q1>O3Q12f<O1O2f0Q3DQ3JQ1dQ3FQ3GQ1dQ13Q1<Q1=f@O1Q1>O3Q12f@O1O2f0Q3LQ3MQ1cQ10Q3NQ10Q1dQ13Q1<Q1=f0O1Q1>O3Q12f0O1O2pB0129Q1|Q13Q1<Q1=Q3NO1Q1>O3Q12Q3NO1fIg02VdfLf9fJf1O4O4fCf0O6pB012:pB012>f1f0O2n2001000000121000000pB012:pB012:f1f0O2n2001000000121000000pB012:pB0125f1f0O2n2011000000121123000pB012:pB012:f1f0O2n2011000000121000000pB212?pB012?pB0127pB0129pB0128O4O4O4i2C5HcharpB212CO4O4pB0120i2D1bn10112200021112D01f0O1pB2120pB2122i2E2HhpB012Ei2F5HminvpB012Fi2G4HsvcpB012Gi2H2mopB012Hi2I2mspB012Io").
Qed.

Lemma exit_char : forall ms mo c x8,
  at_node segs (NExit c) ms -> ms_svc_pending ms = Some x8 ->
  forall o, syscall_spec (sys_input segs ms x8) mo o <->
    o = Ok (eff0 (Z_to_bv 64 0)) (with_halted (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) mo) [].
Proof.
  intros ms mo c x8 [Hsvc Ha0] Hx8 o.
  destruct Hsvc as [Hsvc|Hsvc]; rewrite Hsvc in Hx8; inversion Hx8; subst.
  - rewrite syscall_spec_93 by reflexivity. rewrite in_a0_si, Ha0. apply exit_outcome.
  - rewrite syscall_spec_94 by reflexivity. rewrite in_a0_si, Ha0. apply exit_outcome.
Qed.

End PerNode.

Section PerNode2.
Variable segs : list Segment.

Lemma facts_open_out : forall ms mo n x8 R ent,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
             open_out R mo (fun fd => with_fds (fd_insert (m_fds mo) fd ent) mo) o) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs <-> (evs = [] /\ open_result mo ent rsp mo')) ->
  m_halted mo = None -> minv mo ->
  match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n x8 R ent Hsvc Hchar Hn Hh Hminv Hent. exists x8. split; [exact Hsvc|].
  split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. apply Hn.
    destruct Hsp as [(e & He & Hsp) | (Hfree & Hsp)]; apply Ok_inj in Hsp as (-> & -> & ->);
      rewrite strip_with_copyins, strip_mkEffect; split; [reflexivity| |reflexivity|].
    + left. exists e. unfold efferr, eff0. auto.
    + right. unfold eff0. auto.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [(e & He & -> & ->) | (Hfree & -> & ->)]].
    + exists (with_copyins R (mkEffect (errno_ret e) [] [])). split; [reflexivity|]. apply Hchar. left. exists e. auto.
    + exists (with_copyins R (mkEffect (alloc_fd (m_fds mo)) [] [])). split; [reflexivity|]. apply Hchar. right. auto.
  - intros Hsp. apply Hchar in Hsp. destruct Hsp as [(e & _ & Hsp) | (_ & Hsp)]; discriminate Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [(e & He & -> & ->) | (Hfree & -> & ->)]].
    + auto.
    + split; [exact Hh|]. apply minv_open_insert; assumption.
Qed.

Lemma AT_FDCWD32_eq : fd32 (Z_to_bv 64 (-100)) = AT_FDCWD32.
Proof. reflexivity. Qed.

Lemma open_facts : forall ms mo path,
  at_node segs (NOpen path) ms -> minv mo -> m_halted mo = None -> nsafe (NOpen path) mo ->
  node_facts segs ms mo (NOpen path).
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p%4p%5p%6p'2g001Og021gS10g0000S11g002VS12g0039S13g003WS14Q14Q14g004<S15O1O1S16O1S17O1S18O1S19O1S1:g022]p,4segsg02XSS1;f0O1f2O3g00=`S1<g00>;S1=g009;S1>Q12Q13Q14Q14Q14Q17O1O1O1S1?O1S1@O1S1AO1S1Bg02QSS1Cf3O1g01RmS1DQ1Ag00?2S1EQ1@g007aS1FQ14Q14Q14g007<S1GQ1GQ15O1O1O1O1O1O1S1HO2S1IO2S1JO3Q1<Q1=Q1Ag005;S1Kf3g006YS1LQ13Q1GQ14Q15O1O1S1MO1S1NQ1FQ14Q1MO1O1g008?S1OO3S1PO2Q1EQ1@g010VQ14Q14Q1GQ14Q14Q1GQ15O1O1O1S1QO1O1O1O1O2S1RO3Q1<Q1=g009]S1Sg02Z3S1Tg00BJS1UQ1@Q1Kf3Q1LQ1NQ1FQ1QO1S1VQ1OO3S1WO2O2g02ZRS1XO2g00GTS1YO3Q1<g01FJS1Zg02[YS1[Q19Q1EQ18Q1YO2S1\f1O3O1Q1<Q1=Q1AQ1>Q19O1pB1000S1]g02\0S1^f3O1g02\nS1_p,4segsO1O3Q1<g02^US1`p,4segsg02`5S1af3O1Q1UQ1@Q1Kf3Q1LQ1NQ1FQ1GQ1MO1O1S1bQ1OO3S1cO2O2S1dg01A1S1eQ19f1g00NQS1fQ19Q1\g00Y=S1gQ19O1S1hO3S1iO3S1jO4g00@XS1kg00AmS1lQ1dg00?XS1mg00@8S1nQ19f1O2O1S1oO2Q1FQ14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q1?O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1pO2O2O2O2O2O2g020IS1qf3O1Q1=Q1Bg025^S1rf4O1g0153S1sQ1AO1S1tO3g02a3S1uQ1;f4O1f5O2g026US1vp,4segsf7f6Q1;f5O1O4pB1000pB1000pB1000f0Q1=Q1BQ1Cf5O1Q1JO3Q1<Q1=Q1AQ1Kf6Q1PO2Q1RO3Q1<Q1=Q1SQ1TQ1UQ1@Q1Kf6Q1WO2O2Q1XO2Q1YO3Q1<Q1ZQ1[Q19Q1\f4O3O1Q1<Q1=Q1]Q1^f6O1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1af6O1Q1UQ1@Q1Kf6Q1cO2O2S1wQ1eQ19f4Q1iO3O4Q1kQ1lQ1wQ1mQ1nQ19f4O2O1O2Q1pO2O2O2O2O2O2Q1<Q1=Q1AQ1Kf7Q1PO2Q1RO3Q1<Q1=Q1SQ1TQ1UQ1@Q1Kf7Q1WO2O2Q1XO2Q1YO3Q1<Q1ZQ1[Q19Q1\f5O3O1Q1<Q1=Q1]Q1^f7O1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1af7O1Q1UQ1@Q1Kf7Q1cO2O2S1xQ1eQ19f5Q1iO3S1yO4Q1kQ1lQ1xQ1mQ1nQ19f5O2O1O2Q1pO2O2O2O2O2Q1qf7O1Q1=Q1BQ1rf8O1Q1tO3Q1uQ1;f8O1f9O2Q1vp,4segsf;f:Q1;f9O1O4pB1000pB1000pB1000f0Q1=Q1AQ1Kf9Q1PO2Q1RO3Q1<Q1=Q1SQ1TQ1UQ1@Q1Kf:Q1WO2O2Q1XO2Q1YO3Q1<Q1ZQ1[Q19Q1\f8O3O1Q1<Q1=Q1]Q1^f:O1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1af:O1Q1UQ1@Q1Kf:Q1cO2O2S1zQ1eQ19f8Q1iO3O4Q1kQ1lQ1zQ1mQ1nQ19f8O2O1O2Q1pO2O2O2O2O2Q1<Q1=Q1SQ1TQ1UQ1@Q1Kf;Q1WO2O2Q1XO2Q1YO3Q1<Q1ZQ1[Q19Q1\f9O3O1Q1<Q1=Q1]Q1^f;O1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1af;O1Q1UQ1@Q1Kf;Q1cO2O2S1{Q1eQ19f9Q1iO3O4Q1kQ1lQ1{Q1mQ1nQ19f9O2O1O2Q1pO2O2O2O2Q1qf;O1Q1=Q1BQ1rf<O1Q1tO3Q1uQ1;f<O1f=O2Q1vp,4segsf?f>Q1;f=O1O4pB1000pB1000pB1000f0Q1=Q1SQ1TQ1UQ1@Q1Kf=Q1WO2O2Q1XO2Q1YO3Q1<Q1ZQ1[Q19Q1\f<O3O1Q1<Q1=Q1]Q1^f>O1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1af>O1Q1UQ1@Q1Kf>Q1cO2O2S1|Q1eQ19f<Q1iO3O4Q1kQ1lQ1|Q1mQ1nQ19f<O2O1O2Q1pO2O2O2O2Q1<Q1ZQ1[Q19Q1\f=O3O1Q1<Q1=Q1]Q1^f?O1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1af?O1Q1UQ1@Q1Kf?Q1cO2O2S1}Q1eQ19f=Q1iO3O4Q1kQ1lQ1}Q1mQ1nQ19f=O2O1O2Q1pO2O2O2Q1qf?O1Q1=Q1BQ1rf@O1Q1tO3Q1uQ1;f@O1fAO2Q1vp,4segsfCfBQ1;fAO1O4pB1000pB1000pB1000f0Q1ZQ1[Q19Q1\f?O3O1Q1<Q1=Q1]Q1^fBO1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1afBO1Q1UQ1@Q1KfBQ1cO2O2S1~Q1eQ19f@Q1iO3O4Q1kQ1lQ1~Q1mQ1nQ19f@O2O1O2Q1pO2O2O2Q1<Q1=Q1]Q1^fCO1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1afCO1Q1UQ1@Q1KfCQ1cO2O2S20Q1eQ19fAQ1iO3O4Q1kQ1lQ20Q1mQ1nQ19fAO2O1O2Q1pO2O2Q1qfCO1Q1=Q1BQ1rfDO1Q1tO3Q1uQ1;fDO1fEO2Q1vp,4segsfGfFQ1;fEO1O4pB1000pB1000pB1000f0Q1=Q1]Q1^fEO1Q1_p,4segsO1O3Q1<Q1`p,4segsQ1afFO1Q1UQ1@Q1KfFQ1cO2O2S21Q1eQ19fDQ1iO3O4Q1kQ1lQ21Q1mQ1nQ19fDO2O1O2Q1pO2O2Q1<Q1`p,4segsQ1afGO1Q1UQ1@Q1KfGQ1cO2O2S22Q1eQ19fEQ1iO3O4Q1kQ1lQ22Q1mQ1nQ19fEO2O1O2Q1pO2Q1qfGO1Q1=Q1BQ1rfHO1Q1tO3Q1uQ1;fHO1fIO2Q1vp,4segsfKfJQ1;fIO1O4pB1000pB1000pB1000f0Q1`p,4segsQ1afIO1Q1UQ1@Q1KfIQ1cO2O2Q1eQ19fGQ1iO3O4Q1kQ1lQ1UQ1@Q1KfJQ1cO2O2Q1mQ1nQ19fHO2O1O2Q1pO2Q1qfJO1Q1=Q1BQ1rfKO1Q1tO3Q1uQ1;fKO1fLO2Q1<Q1=g00S8S23g02bRS24fLO1g00_ES25O3Q1=Q23g02cVS26fLg02dJS27O2Q25O3Q1vp,4segsfOfNQ1;fMO1O4f0Q1=Q23Q24fNO1Q25O3Q1=Q23Q26fOQ27O2Q25O3g02eKp,4segsfRQ1UQ1@Q1KfRQ1cO2O2S28Q1eQ19fPQ1iO3S29f<f8O6g00:;S2:g02g0S2;fRO1Q28Q29O3g02?ZS2<p,4segsfSQ1IO3g02h4g02i1Q1KfTQ1WO2fFO2Q1=Q23g02j;Q1KfTQ1LQ1NQ1VQ1Og02kBS2=Q1NQ1VO2dO3S2>O2O1g00_eS2?O3g02<PS2@g02=HS2AO1g02>FS2Bg02>_S2CQ2<p,4segsfVQ1IO3S2DfUf0O3g02keS2Eg02leS2Fg02m^S2GQ2Dg00EBS2HO2S2IO1Q2GQ2Dg00DcS2JQ2HO1O2S2KQ2GQ2DQ2JQ2JQ2HO1O1S2LO2S2MQ2DfUf0O6O2g02A]S2Np-0Q2Bg02BWS2OQ2CQ2<p,4segsfWQ1IO3S2PfVf1O3Q2EQ2FQ2GQ2PQ2HO2O1Q2GQ2PQ2JQ2HO1O2S2QQ2GQ2PQ2LO2S2RQ2PfVf1O6f0Q2Eg02nSS2SQ1KfWQ1cO2S2TQ1KfWQ1WO2S2UQ2PfVf1O6S2VQ2Vg02D@S2Wp-0Q2VO2O9i205lemmapB0120g02oOQ2DfUf0g004aS2XQ1SQ1HO2O4g00RZS2YQ1AQ1KfVQ1PO2S2ZQ1AQ2BQ2EQ2Ff0O1Q2QQ2RQ2PfVf1O6Q2VO2i211bpB0121Q2YQ1AQ1KfVQ1cO2S2[Q1AQ2BQ2EQ2FQ1KfWQ1PO2O1S2\f0Q2RQ2PfVf1O6Q2VO2pB0121Q2YQ1AQ1KfVQ1WO2S2]Q1AQ2BQ2EQ2\Q2Tf0Q2PfVf1O6Q2VO2pB0121Q2YQ1AQ1RQ1AQ2BQ2EQ2Ff0O1Q2TQ2UQ2PfVf1O6Q2VO2pB0121Q2YQ1AQ2SQ1AQ2BQ2Ef0Q2TQ2UQ2PfVf1O6Q2VO2pB0121g031:S2^p-0Q2Bg031hS2_Q2EQ2SQ2[Q2]Q2DfUf0O6O4Q2FQ1RO1g032XO6Q2ZfLO6Q2Mg034Hp,4segsfVQ1IO3O6Q2Kg035jp,4segsfVQ1IO3O6Q2Ig037Lp,4segsfVQ1IO3O6O2i221opB0122Q2@Q2AO1Q2BQ2Cf2fUf0O3Q2EQ2SQ1KfVQ1LQ1NQ1bQ1OQ2=Q1NQ1bO2dO3S2`O2Q1KfVQ2>O2f2fUf0O6O2pB1122Q2XQ1]Q2;fVO1O2Q1=Q1]g038nS2af2O1Q2;fVO1O3Q2YQ1AQ2TQ1AQ2@Q2AO1Q2BQ2Cf5fXf0O3Q2EQ2Sf1Q1KfYQ1WO2f5fXf0O6O2pB1122pB0121f1g00HiS2bQ1UQ1@Q2TO2O1g039cQ2TO1O6Q2@Q2AO1Q2BQ2Cf4fWf0O3Q2EQ2SQ2bQ1UQ1@Q1KfXQ1cO2O2O1Q1KfXQ1WO2f4fWf0O6O2pB1122g03;Kg03<1S2cQ1nQ19fVO2S2dO2g00^FS2eg00DIS2fQ2cQ2dO2g03<hS2gQ2cQ2dO2O2Q2gQ2cQ1nQ19fWO2O2Q23Q2eQ2fQ2cQ1nQ19fXO2O2Q1vp,4segsf\f[Q1;fZO1O4f1Q2fQ2cQ1nQ19fYO2O2S2hQ2YQ1]Q2;f\O1Q1]Q1=g03=HS2ig03>Df0Q2bQ1UQ1@Q1Kf]Q1cO2O2S2jO1S2kQ2cO3S2lg03?@S2mO3pB0122g03@<Q2cfZQ2;f\O1Q1UQ1@Q1Kf\Q1cO2O2S2nf0fJQ1ZQ1=g00H2S2oQ2cQ2HO3O1g00b1S2pQ2fQ2cQ1nQ19f[O2S2qO2g00AQS2rQ1mQ2cO1Q1mQ2qO1S2sO2S2tg00cAS2uQ2oQ1SQ2fQ1mQ2rg00cfS2vQ2cQ1mQ2cO1Q2XQ1SQ1mQ2cO1O2S2wQ2qQ2sQ2XQ1SQ2sO2O<f1O4Q2tg00dHS2xQ1nQ19f\O2S2yO1Q2rQ1YQ1mQ2yO1S2zO2Q2xQ2cO1Q2rQ1YQ1mQ2cO1O2S2{Q1SQ1SQ1SQ1fg00dmS2|g00n7g00ncS2}Q1Sg0114S2~Q1SQ2LO2Q2}Q1SQ2~Q1SQ2JQ2HO1O2Q2~Q1SQ2HO2O3O3g011]O2Q1gQ2|O1O3Q11Q2|O1g012IS30Q1SQ30Q1Sg012gS31Q1Sf3O2f2g00eYS32Q1SO1O4f1Q32Q1SO1O4g00f7S33Q1SO1g013ES34g00g9S35Q1SO1g00gdS36g00hCS37Q37g00hcS38g00fUS39Q35Q1SO1Q36Q37Q37Q38g00iCS3:Q1Sg013iS3;Q1SQ14Q15O1O2S3<g00jQS3=Q3;Q1SQ16O2S3>O4g00k8S3?O7Q1sQ37O1Q34Q35Q1SO1Q36Q37Q37Q38Q39Q35Q1SO1Q36Q37Q37Q38Q3:Q1Sg015US3@Q1SQ3;Q1SQ15O2S3AQ3>O3g01;QS3Bg00inQ1SQ1pO2S3CO4Q3?O7Q1sQ37O1Q39Q35Q1SO1Q36Q37Q37Q38Q3:Q1SQ3@Q1SQ3AQ3<O3S3DQ3=Q3CO4Q3?O7O8O8g00kXQ35Q1SO1Q38O2S3Eg00l:f0f2Q2XQ23Q2?O2Q1=Q23g00llf0f2O2Q2?O3dg00mXQ1SQ1Yf1O3O4S3Fi234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127i284__x3pB0128Q1SQ1SQ1SQ2rf1f2O2S3GQ1kQ1lf1f3O2Q1pO2Q2rQ1lf2f3O2Q1pO2pB1000pB1000pB1126pB1127pB1128f0Q1mQ1nQ19f_O2S3HO1S3IQ1mQ2cO1Q1UQ1@Q1KfaQ1cO2O2S3Jf3fFO5i297__arithpB2129i2:5cstr0pB212:i2;4cstrpB212;i2<6Hlong0pB212<Q2rQ1lQ2jQ1mQ2cO1O2g00CQS3KO2ei2=2_HpB012=Q1]Q1SQ1:Q1:Q1<Q2:f3f2Q1eQ19f1f0O3O3Q1<Q2:f4f3f2O3Q2:f4Q1lf3Q1mQ1nQ19f2O2O1S3LO2f1O3O2pB1000S3MQ1<Q2:f3f2f1O3Q2:f3Q1lf2Q1oO2f0O3O2Q2:f4f3Q1eQ19f2f1O3O3S3NpB1000Q3NQ1<Q2:f5f4f3O3Q2:f5Q1lf4Q1mQ1nQ19f3O2O1O2f2O3O2pB1000g03B4f3f2f1f0O4f1n2001000000120000000i2>3bs2pB012>i2?3bs1pB012?i2@1apB012@i2A2mppB012AQ1]Q1SQ1:Q1:Q3MpB112>pB112?pB112@pB112Af0Q2;f]O1Q2jf[Q1if:O5Q1<Q2:Q2;f]O1Q2jf[O3Q2:Q2;f]O1Q1lQ2jQ2sO2Q1iO3O2Q1<Q2:Q2;f^O1Q1UQ1@Q1Kf^Q1cO2O2S3Of\O3Q2:Q2;f^O1Q1lQ3OQ2zO2Q1iO3Q2:Q2;f_O1Q1UQ1@Q1Kf_Q1cO2O2S3Pf]O3f0Q2:Q2;f`O1Q1UQ1@Q1Kf`Q1cO2O2S3Qf^O3Q2:Q2;faO1Q1lQ3JQ3IO2Q1iO3f1pB012=i2B3HinpB012Bf1f0O2n2011000000121000000pB212Bi2C1HpB212CO8Q2af8O1f5O6Q1=Q2ig03CZS3RQ2af8O1Q2bQ2nO1O2S3SQ2mO3eQ1=Q2iQ3RQ2af8O1Q2bQ1UQ1@Q1Kf\Q2`O2O2O1O2S3TQ2mO3g03DRS3Up,4segsf]f\Q1;f[O1Q1Ig03F5S3Vg03G0S3Wf9Q2kO2g029dS3Xg03HVS3Yg03INS3ZO1Q1gg008[S3[Q1AQ1:O2O1S3\Q1gQ3[Q1AQ1AO2O1S3]Q3]Q1gg02:bS3^O1Q1gQ3[Q1AQ2oO2O1S3_O6S3`O2f\Q1gg02;ZS3aO1fWQ2@Q2AO1Q2BQ2Cf:f]f0O3Q2EQ2SQ2bQ3OO1S3bQ1Kf^Q1WO2f:f]f0O6O2Q2Np-0Q2BQ2OQ2Cf;f^f1O3Q2EQ2SQ2bQ3PO1S3cQ1Kf_Q1WO2f;f^f1O6f0Q1=Q2@Q2AO1f1g02CHS3dQ2AQ3VQ3Wf;Q3cO2Q3`O2f^Q1gQ3aO1O4O3S3eQ3eQ2Wp-0Q3eO2O9pB0120f6f0O1g03JIQ2SQ2bQ1UQ1@Q1Kf^Q2`O2O2O1Q1Kf^Q2>O2f:f]f9f0f1O8O2Q2BQ2CQ2<p,4segsf^Q1IO3f]f0O3Q1=Q2@Q2AO1f0Q3dQ2AQ3VQ3Wf:Q3bO2Q3`O2f]Q1gQ3aO1O4O3O2epB0122g02HFS3fQ10Q11Q3aO1g00^iS3gQ23Q2gQ2cQ1nQ19f^O2S3hO2S3iQ2?Q2oQ2oQ1<Q1=Q23Q2gf1f0O2S3jQ2?O3Q2ff2f1O2S3kpB1000Q2ff1f0O2Q1=Q23Q2gf2f1O2S3lQ2?O3pB1000S3mQ3kQ1=Q23Q2gf3f2O2S3nQ2?O3pB1000g03L;f1f0O2f0n2001000000120000000i2D1mpB012Di2E1npB012EQ2oQ2oQ3mpB112DpB112Ef0Q2cQ3Hg03L^S3oQ2fQ2cQ3HO2S3pQ2rQ1mQ2cO1Q3IO2S3qQ2uQ2oQ1SQ2fQ1mQ2rQ2vQ2cQ1mQ2cO1Q2wQ3HQ3IQ2XQ1SQ3IO2S3rO<S3sQ2pQ3pQ3qQ3sf5O4Q3qQ2xQ1nQ19f`O2S3tO1S3uQ2rQ1YQ1mQ3tO1O2S3vQ2xQ2cO1Q2{Q1SQ1SQ1gQ2|O1Q11Q2|O1Q30Q1SQ31Q1Sf2O2f1Q32Q1SO1O4S3wQ33Q1SO1Q34Q35Q1SO1Q36Q37Q37Q38Q39Q35Q1SO1Q36Q37Q37Q38Q3:Q1SQ3AQ3=Q3<O4Q3?O7S3xQ1sQ37O1Q3xO8Q3EQ3FpB2123pB2124pB2125pB0126pB0127Q1SQ1SQ2rf0f1O2Q3GpB1000pB1126pB1127f0Q1mQ1nQ19fcO2O1S3yQ1mQ2cO1f3O3pB2129pB212:pB212;pB212<O4O3pB212CO4Q1=Q23Q2?Q3iO3g01<[S3zQ23Q2?Q23Q2BQ1<Q1=Q11Q3aO1f2Q1gQ3aO1O3S3{Q23p-0f0Q1<Q1=Q3ff4g03MIS3|Q3ZO1O3Q1=Q10f3faO3S3}O2S3~Q11Q19p-0f`Q1<Q1=Q3ff4Q3|g03NiS40O1O3S41Q3}O2S42Q23p-0Q26fbg03O^S43O2g03PXS44fcg03R=S45f6f5O4Q1>Q1:p-0g01U7S46g01UlS47fcO1fbO2Q44fdg01T?S48fcQ1EQ1@Q1YO2S49O2f7f6O4Q1<Q1=Q3ff6Q3|Q40O1O3Q1=Q10f5fcO3S4:O2i2F1xi2G1ln10112F00021012G00n0100000020000i2H4pathn10112H0002002112112GS4;n0100000020001O2S4<Q1<Q1=Q3ff4g02LSS4=Q3VQ3Wf>Q2bQ1UQ1@Q1KfbQ1cO2O2O1O2Q3`O2O1O3Q1<Q3}Q3{O2S4>O2O2pB0121Q2YQ3fQ4=Q3`O1S4?Q3fQ2BQ1<Q3{Q3~O2Q1<Q1=Q3ff4f0O3Q4>O2O2i2I1rpB012IS4@Q2YQ3fQ3`Q4@g00OOS4AQ1<Q1=Q11Q3aO1f1Q1gQ3aO1O3S4BQ1<Q1=Q3ff3Q3`O3S4CQ1=Q10f2f`O3S4DO2O2S4EQ1<Q1=Q3ff4Q3`O3S4FQ4>O2S4GpB1000Q1<Q4CQ1<Q4DQ4BO2O2S4HQ1<Q3{Q1<Q4FQ3}O2S4IO2S4JpB1000Q4Eg03S5S4KQ3{Q4IQ4GQ3{Q1<Q1=Q3ff5Q3`O3Q1=Q10f4fbO3S4LO2Q4KQ1=Q3ff6Q3`O3S4MQ4:Q1<Q4MQ1<Q4:Q1=Q11Q3aO1f4Q1gQ3aO1O3S4NO2O2Q4MQ1=Q10f6fdO3Q4AQ1=Q3ff8Q3`O3S4OQ1<Q1=Q10f7feO3S4PQ1=Q11Q3aO1f6Q1gQ3aO1O3S4QO2f1Q4AQ4PQ4Qf0f3O4O4i2J2H2pB012JpB012Cf0O5i2K2H1pB012Ki2L2H0pB012Lf0O5pB012CQ4HQ4KQ4FQ4>Q4JQ4FQ1<Q4LQ1=Q11Q3aO1f3Q1gQ3aO1O3S4RO2Q4KQ4:Q4NQ1<Q4NQ1<Q4MQ4:O2O2Q4:Q1=Q11Q3aO1f5Q1gQ3aO1O3S4SQ4AQ4QQ1<Q4OQ4PO2f0Q4AQ4OQ4Pf3f1O4O4pB012JpB012Cf0O5pB012KpB012Lf0O5pB012CO4Q2BQ1<Q4BQ1<Q1=Q3ff3Q3|Q3ZO1O3Q4DO2O2Q4HO2eQ4?g02NLS4TQ3YQ3ZO1Q3\Q3]O3O6Q4=Q3VQ3Wf=Q2bQ3JO1O2S4UQ3`O2O1g03SRS4VQ4UQ3`O2O6Q2gQ2cQ3HO2S4Wf0O6pB212CQ2Bg02P4S4XQ1;f^O1f_f2f1f0O5S4YQ1<Q1=Q3ff2Q4=Q3VQ3Wf<Q2bQ3QO1O2Q3`O2O1O3Q1<Q1=Q10f1f_O3S4ZQ1=Q11Q3aO1f0Q1gQ3aO1O3S4[O2O2O2ei2M3evspB012Mi2N3mo'pB012Ni2O3rsppB012Of@fAO=i2P2HcpB212Pi2Q5HlongpB012Qf0O1Q1ZQ2hO1Q2YQ1]Q2;f\O1Q1]Q1=Q2iQ2lg03U>S4\f[O1O3pB0122g03V:fZQ2cQ2;f\O1Q2nQ3og00HQS4]Q1nQ19fZO2S4^Q2cO2Q1kQ1mQ4^O1S4_Q1mQ2cO1O2Q2uQ2oQ1SQ4]Q1mQ1kg03WjS4`Q4^Q4_Q2XQ1SQ4_O2S4aQ2cQ1mQ2cO1Q2wO<Q2pQ1ZQ2fQ2cQ4^O2S4bO1Q1ZQ2rQ1mQ2cO1Q4_O2S4cO1S4dg03XLS4eQ4bQ4cQ2uQ2oQ1SQ2fQ1mQ2rQ2vQ2cQ1mQ2cO1Q2wQ4^Q4_Q4aO<O3f0O4Q4dQ2xQ2qO1Q2rQ1YQ2sO2Q2xQ2cO1Q2{Q1SQ1SQ1gQ2|O1Q11Q2|O1Q3wQ33Q1SO1Q34Q35Q1SO1Q36Q37Q37Q38g01GDQ35Q1SO1Q36Q37Q37Q38Q39Q35Q1SO1Q36Q37Q37Q38Q3:Q1SQ3<Q3=Q3AO4Q3?O7O6Q1sQ37O1Q39Q35Q1SO1Q36Q37Q37Q38Q3:Q1SQ3AQ3BQ3<O4Q3?O7O8Q3EQ3FpB2123pB2124pB2125pB0126pB0127S4fQ1SQ1SQ2rf1f0O2g01>^S4gpB1000Q1kf1f2O2pB1000pB1126pB1127S4hf0Q1mQ2cO1Q1mQ3hO1f3O3pB2129pB212:pB212;i2R7Hshort0pB212RO4fJQ2xQ4^O1Q2rQ1YQ4_O2Q1SQ1SQ1gQ2|O1Q11Q2|O1Q3wQ33Q1SO1Q34Q35Q1SO1Q36Q37Q37Q38Q39Q35Q1SO1Q36Q37Q37Q38Q3:Q1SQ3DQ3BQ3CO4Q3?O7S4iQ1sQ37O1Q4iO8Q3EQ3FpB2123pB2124pB2125pB0126pB0127Q1SQ1SQ1kQ1lf0f1O2Q1pO2Q1kQ1lf1f2O2Q1pO2pB1000pB1126pB1127f0Q2zQ3OfCO3pB2129pB212;Q1kQ1lQ2nQ4_O2Q3KO2ef9O8Q2af8O1f5O6Q1=Q2iQ3SQ4\fZO1O3eQ1=Q2iQ3TQ4\fZO1O3Q3fQ10Q11Q3aO1Q3gQ23Q3iQ25Q2oQ2oQ1<Q1=Q23Q3jQ25O3Q4]f1f2O2S4jpB1000Q4]f0f1O2Q1=Q23Q3lQ25O3pB1000S4kQ4jQ1=Q23Q3nQ25O3pB1000g03Y5f1f0O2f0n2001000000120000000i2S1ypB012SpB012FQ2oQ2oQ4kpB112SpB112Ff0Q2cQ3HQ3oQ4]Q3HQ2cO2Q1kQ3IQ1mQ2cO1O2Q2uQ2oQ1SQ4]Q1mQ1kQ4`Q3HQ3IQ3rQ2cQ1mQ2cO1Q2wO<Q2pQ1ZQ3pO1Q1ZQ3qO1S4lQ4eQ3pQ3qQ3sO3f5O4Q4lQ3uQ3vQ2xQ2cO1Q2{Q4fQ4hf0Q1mQ2cO1Q3yf3O3pB2129pB212:pB212;pB212RO4O3pB212CO4Q1=Q23Q25Q3iO3Q3zQ23Q25Q23Q2BQ4<Q1<Q3{Q4;O2O2pB0121Q2^p-0Q2BQ2_Q1<Q4BQ11Q19p-0f_Q1<Q1=Q3ff3Q3|Q40O1O3S4mQ4DO2Q23p-0Q26faQ43O2Q44fbQ45f5f4O4Q1>Q1:p-0Q46Q47fbO1faO2Q44fcQ48fbQ49O2f6f5O4Q1<Q1=Q3ff5Q3|Q40O1O3Q4LO2n10112F00021012G00n0100000020000n10112H0002002112112GO2O4Q4Wf0O6pB212CQ2BQ4YQ1<Q4[Q11Q19p-0f^Q1<Q1=Q3ff2Q3|Q40O1O3S4nQ4ZO2Q23p-0Q26f`Q43O2Q44faQ45f4f3O4Q1>Q1:p-0Q46Q47faO1f`O2Q44fbQ48faQ49O2f5f4O4Q42n10112F00021012G00n0100000020000n10112H0002002112112GO2O2S4oepB012MpB012NpB012OQ3fQ10Q11Q3aO1Q4opB112MpB112NpB112OQ11Q19Q1ZQ1[Q19Q1\f0O3O1Q1`p,4segsQ1af`O1Q3QQ1jO4Q1kQ1lQ3JQ3LO2Q1pO2Q1=Q23Q24f3O1Q25O3Q1=Q23Q26f4Q27O2Q25O3Q2:Q2;fdO1Q1UQ1@Q1KfdQ1cO2O2S4pQ1yO3Q1ZQ2fQ2cQ1nQ19f6O2O2O1Q1=Q2iQ3RQ2afBO1Q2bQ1UQ1@Q1KffQ1cO2O2O1O2Q4\f7O1O3Q3fQ10Q11Q3aO1Q2BQ4XQ1;f;O1fif2f1f0O5Q1<Q4[Q11Q19p-0f;Q1<Q4nQ1=Q10f1fiO3S4qO2S4rQ23p-0Q26f=Q43O2Q44fkQ45f4f3O4Q1>Q1:p-0Q46Q47fkO1f=O2Q44flQ48f>Q49O2f5f4O4Q1<Q41Q1=Q10f3fkO3S4sO2n10112F00021012G00n0100000020000n10112H0002002112112GO2O2pB112MpB112NpB112OQ1vp,4segsfhfgQ1;f9O1O4i2T5HcasepB112TpB112Pi2U6HshortpB112UpB112Bi2V3HddpB112Vi2W3HslpB112Wi2X3HlopB112Xi2Y2HppB112Yi2Z3HnzpB112Zf\Q1ZQ1[Q19Q1\Q1hO3O1Q1`p,4segsQ1af_O1Q3PQ1eQ19Q1hQ1iO3S4tO4Q1kQ1lQ3QQ1mQ1nQ19Q1hO2S4uO1O2Q1pO2Q1=Q23Q24Q1hO1Q25O3Q1=Q23Q26Q1hQ27O2Q25O3Q2:Q2;fcO1Q1UQ1@Q1KfcQ1cO2O2S4vQ4tO3Q1ZQ2fQ2cQ4uO2O1Q1=Q2iQ3RQ2afAO1Q2bQ1UQ1@Q1KfeQ1cO2O2O1O2Q4\Q1hO1O3Q3fQ10Q11Q3aO1Q2BQ4XQ1;Q1hO1S4wfhf2f1f0O5Q1<Q4[Q1<Q4nQ1=Q10f1fhO3O2O2O2pB112MpB112NpB112OQ3Up,4segsfgffQ4wQ1IQ3VQ3WfCQ2bQ1UQ1@Q1KfgQ1cO2O2S4xO1O2Q3XQ3YQ40O1Q3\Q3]Q3]Q1gQ3^O1Q3_O6S4yO2ffQ1gQ3aO1faQ2@Q2AO1Q2BQ2CfDfgf0O3Q2EQ2SQ2bQ1UQ1@Q1KfhQ1cO2O2O1S4zQ1KfhQ1WO2fDfgf0O6O2Q2Np-0Q2BQ2OQ2CfEfhf1O3Q2EQ2SQ2bQ1UQ1@Q1KfiQ1cO2O2O1S4{Q1KfiQ1WO2fEfhf1O6f0Q1=Q2@Q2AO1f1Q3dQ2AQ3VQ3WfEQ4{O2Q4yO2fhQ1gQ3aO1O4O3S4|Q4|Q2Wp-0Q4|O2O9pB0120f@f0O1g03YXQ2SQ4zQ1KfhQ2>O2fDfgfCf0f2O8O2Q2BQ2CQ2<p,4segsfhQ1IO3fgf0O3Q1=Q2@Q2AO1f0Q3dQ2AQ3VQ3WfDQ4zO2Q4yO2fgQ1gQ3aO1O4O3O2epB0122Q3fQ10Q11Q3aO1Q2BQ4XQ4wfif2f1f0O5Q1<Q4[Q4rO2S4}O2Q2Np-0Q2BQ2OQ4XQ4wfjf3f2f1O5Q1<Q4BQ1<Q4mQ1=Q10f2fjO3S4~O2O2S50f0Q1<Q1=Q3ff3Q4=Q3VQ3WfGQ2bQ1UQ1@Q1KfkQ1cO2O2O1O2Q4yO2O1O3Q1<Q4~Q4BO2S51O2S52Q52Q2Wp-0Q52O2O9pB0120f3f2f1f0O3S53Q2YQ3fQ4=Q4yO1S54Q3fQ2BQ50Q1<Q1=Q3ff3f0O3S55Q51O2O2pB012IS56Q2YQ3fQ4yQ56Q4AQ1<Q4[Q1<Q1=Q3ff2Q4yO3S57Q4qO2O2S58Q1<Q1=Q3ff3Q4yO3S59Q51O2S5:pB1000Q1<Q57Q1<Q4qQ4[O2O2S5;Q1<Q4BQ1<Q59Q4~O2S5<O2S5=pB1000Q58Q4KQ4BQ5<Q5:Q4BQ1<Q1=Q3ff4Q4yO3S5>Q4sO2Q4KQ1=Q3ff5Q4yO3S5?Q1=Q10f4flO3S5@Q1<Q5?Q1<Q5@Q4RO2O2Q5?Q1=Q10f5fmO3Q4AQ1=Q3ff7Q4yO3S5AQ1<Q1=Q10f6fnO3S5BQ4SO2f1Q4AQ5BQ4Sf0f3O4O4pB012JpB012Cf0O5pB012KpB012Lf0O5pB012CQ5;Q4KQ59Q51Q5=Q59Q1<Q4sQ3{O2Q4KQ5@Q4RQ1<Q4RQ1<Q5?Q5@O2O2Q5@Q4NQ4AQ4SQ1<Q5AQ5BO2f0Q4AQ5AQ5Bf3f1O4O4pB012JpB012Cf0O5pB012KpB012Lf0O5pB012CO4Q2BQ4}Q5;O2eQ54Q4TQ3YQ40O1Q3\Q3]O3S5CO6Q4=Q3VQ3WfFQ2bQ1UQ1@Q1KfjQ1cO2O2O1O2S5DQ4yO2O1Q4VQ5DQ4yO2O6O2pB012MpB012NpB012OfJfKO=pB012TpB012PpB012UpB012BpB012VpB012WpB012XpB012YpB012ZQ19Q1:Q1ZQ1[Q19Q1\Q1fQ19f1f0O3O3O1Q1`p,4segsQ1afcO1Q4vQ1eQ19Q1fQ19f2f1O3Q1iO3O4Q1kQ1lQ4pQ1mQ1nQ19Q1fQ19f3f2O3O2O1O2Q1pO2Q1=Q23Q24Q1fQ19f4f3O3O1Q25O3Q1=Q23Q26Q1fQ19f5f4O3Q27O2Q25O3Q2:Q2;fgO1Q4xQ1eQ19Q1fQ19f6f5O3Q1iO3O3Q1ZQ2fQ2cQ1nQ19Q1fQ19f7f6O3O2O2O1Q1=Q2iQ3RQ2afEO1Q4{O2Q4\Q1fQ19f8f7O3O1O3Q3fQ10Q11Q3aO1Q2BQ4XQ1;Q1fQ19f<f;O3S5EO1flf2f1f0O5Q1<Q4[Q23p-0Q26Q5EQ43O2S5FQ44flQ45f2f1O4Q1>Q1:p-0Q46Q47flO1Q5EO2Q44fmQ48Q1fQ19f=f<O3S5GQ49O2f3f2O4Q1<Q4nQ1=Q10f1flO3O2n10112F00021012G00n0100000020001O2O2pB112MpB112NpB112OQ1=Q1:Q1fQ19f:f9O3Q1hO3S5HQ3zQ1:Q1fQ19f;f:O3S5IQ1:Q11Q19p-0f0Q4gg018fS5Jn10112G00020020000000i2[1epB012[Q1OQ1hf0O6Q4gg01?;Q4gf0O2S5KpB212LpB012CQ1ZQ5HO1S5LeQ5LQ26Q5IQ43O2Q23Q2XQ23f0O2Q1=Q23Q5Ff0O3Q23Q1=Q23Q26Q1fQ19f>f=O3Q43O2f0O3Q3fQ10Q11Q3aO1Q2BQ4XQ1;Q1fQ19fBfAO3S5MO1frf2f1f0O5Q1<Q4[Q23p-0f4Q44frQ45f2f1O4Q1>Q1:p-0Q46Q47frO1Q5MO2S5NQ44fsQ48Q1fQ19fCfBO3S5OQ49O2f3f2O4Q1<Q4nQ1=Q10f1frO3O2n10112F00021012G00n0100000020001O2O2pB112MpB112NpB112OQ1vp,4segsfqfpQ1;Q1fQ19f@f?O3S5PO1O4pB112Ti2\4HdotpB112\f1Q1=Q23Q26Q5GQ43O2S5QQ2?O3Q3fQ10Q11Q3aO1Q2BQ4XQ1;Q1fQ19fAf@O3S5RO1S5Sfqf2f1f0O5S5TQ1<Q4[Q44fqQ45f2f1O4O2O2pB112MpB112NpB112Og01SOS5UQ5UQ1<Q1=Q23Q26f1f0O2Q2?O3Q1=Q5Uf2f1O3pB1000S5VQ1=Q5Uf1f0O3Q1=Q23Q26f2f1O2Q2?O3S5WpB1000Q5WQ1=Q5Uf3f2O3pB1000g03[Hf1f0O2f1n2001000000120000000i2]1qpB012]i2^1ppB012^Q5UQ5UQ5VpB112]pB112^f0Q5PQ43f2O3Q1=Q5UQ5PQ43O3g03\?S5XfrfqQ5SQ1IQ3WfNQ2bQ1UQ1@Q1KfrQ1cO2O2O1O2Q45flQ2@Q2AO1Q2BQ2CfOfrf0O3Q2EQ2SQ2bQ1UQ1@Q1KfsQ1cO2O2O1S5YQ1KfsQ1WO2S5ZfOfrf0O6O2Q2Np-0Q2BQ2OQ2CfPfsf1O3Q2EQ2SQ2bQ1UQ1@Q1KftQ1cO2O2O1S5[Q1KftQ1WO2fPfsf1O6f0g03^0S5\Q3WfPQ5[O2fsQ1Ag03_TS5]g03`KS5^g01nVS5_ftO1f0Q45O3ftO2i2_2fdpB012_f1O4S5`Q5`Q2Wp-0Q5`O2O9pB0120fKf0O1g03aCQ2SQ5YQ5ZfOfrfNQ2XQ1AQ2SO2S5afef0Q2YQ2iQ4\Q5MO1Q2iQ1=Q2if0Q4\Q43O1O3i2`1cpB012`Q2YQ5UQ43Q5UQ1=Q2iQ4\f0O1Q4\Q43O1O3pB012^Q2XQ2iQ4\Q43O1O2Q5Mf1O6Q3RQ2afOO1Q5YO2f9O6O:O2Q2BQ2CQ2<p,4segsfsQ1IO3frf0O3Q5\Q3WfOQ5YO2frQ1AQ5]Q5^Q5_fsO1f0Q45O3fsO2pB012_f0O4O2epB0122Q3fQ10Q11Q3aO1Q2BQ4XQ1;Q1fQ19fDfCO3S5bO1S5cftf2f1f0O5Q1<Q4[Q44ftQ45f2f1O4O2S5dO2Q2Np-0Q2BQ2OQ4XQ1;Q1fQ19fEfDO3S5eO1S5ffuf3f2f1O5Q1<Q4BQ44fuQ45f3f2O4O2S5gf0Q5gQ5gQ2Wp-0Q5gO2O9pB0120f5f2f1f0O3Q2^p-0Q2BQ2_Q5dO4O2pB012MpB012NpB012OfUfVQ1OO<pB212\pB212CpB012TpB012\Q1=Q23Q5QQ25O3Q3fQ10Q11Q3aO1Q2BQ5TQ1<Q4[Q1>Q1:p-0Q46Q47fqO1Q5RO2S5hQ44frQ48Q5MQ49O2f3f2O4Q1<Q4nQ1=Q10f1fqO3O2n10112F00021012G00O2O2pB112MpB112NpB112OQ2YQ23Q25Q23Q1=Q23g03c1S5if0Q26Q5PQ27O2O2Q25O3pB0121Q2YQ23Q25Q23Q1=Q23Q5iQ25f0O2Q25O3pB0121Q2XQ23Q25O2Q26Q1fQ19f?f>O3S5jQ27O2f9O6Q26Q5jQ43O2f1O6Q1=Q23g03cNQ5jO1Q25O3S5keQ5kQ46Q47fpO1Q5PO2Q1>Q1:O1S5lQ2XQ5lf0O2Q1=Q5lQ5hf0O3Q1>Q1:Q1=Q5lQ46Q47fsO1Q5OO2f0O3Q3fQ10Q11Q3aO1Q2BQ4XQ1;Q1fQ19fGfFO3S5mO1fwf2f1f0O5S5nQ1<Q4[Q1>Q1:p-0f4Q44fxQ48Q1fQ19fHfGO3S5oQ49O2S5pf3f2O4Q1<Q4nQ1=Q10f1fwO3S5qO2S5rn10112F00021012G00O2O2pB112MpB112NpB112OQ1vp,4segsfvfuQ5fO4pB112Ti2a3HfspB112af1Q1:Q1=Q5lQ46Q47ftO1Q5bO2Q1DQ1:f0O2O3Q3fQ10Q11Q3aO1Q2BQ4XQ1;Q5oO1S5sfxf2f1f0O5Q1<Q4[Q44fxQ5pf2f1O4O2O2pB112MpB112NpB112OQ5XfwfvQ1;Q1fQ19fFfEO3S5tO1S5uQ1IQ3WfSQ2bQ1UQ1@Q1KfwQ1cO2O2O1S5vO2S5wQ48Q5tQ49O2fqQ2@Q2AO1Q2BQ2CfTfwf0O3Q2EQ2SQ2bQ1UQ1@Q1KfxQ1cO2O2O1S5xQ1KfxQ1WO2S5yfTfwf0O6O2Q2Np-0Q2BQ2OQ2CfUfxf1O3Q2EQ2SQ2bQ1UQ1@Q1KfyQ1cO2O2O1S5zQ1KfyQ1WO2fUfxf1O6f0Q5\Q3WfUQ5zO2S5{fxQ1AQ5]Q5^Q5_fyO1f0Q48Q1fQ19fIfHO3S5|Q49O2S5}O3fyO2pB012_f1O4S5~Q5~Q2Wp-0Q5~O2O9pB0120fPf0O1g03dQQ2SQ5xQ5yfTfwfSQ5afjQ5mf3f0f>f<fBf7f2O@O2Q2BQ2CQ2<p,4segsfxQ1IO3fwf0O3Q5\Q3WfTQ5xO2S60fwQ1AQ5]Q5^Q5_fxO1f0Q5pO3fxO2pB012_f0O4O2epB0122Q3fQ10Q11Q3aO1Q2BQ4XQ1;Q5|O1fyf2f1f0O5Q1<Q4[Q44fyQ5}f2f1O4O2S61O2Q2Np-0Q2BQ2OQ4XQ1;Q1fQ19fJfIO3S62O1fzf3f2f1O5Q1<Q4BQ44fzQ48Q62Q49O2f3f2O4O2S63f0Q63Q63Q2Wp-0Q63O2O9pB0120Q53Q2^p-0Q2BQ2_Q61O4O2pB012MpB012NpB012OfZf[Q1=Q5lQ46Q47fvO1Q5tO2Q1sQ1:O1S64O3S65g03f@Q5lQ64Q46Q47fwO1Q5mO2S66Q1DQ1:f3O2S67Q3gQ5lQ66Q64f0O4f2O6Q1=Q5lQ64Q67O3Q3zQ5lQ64Q5lQ1>Q1:p-0f0Q4gQ5Jn10112200021000000pB012[Q1OQ1DQ1:f4O2f0O6Q4gQ5KpB212Li2b3HeqpB212bpB012CQ1ZQ65O1S68eQ68eO<pB012TpB012ai2c1dpB012cf0O1Q1=Q5lQ5NQ64O3Q3fQ10Q11Q3aO1Q2BQ4XQ5ufvf2f1f0O5Q1<Q4[Q1<Q4nQ1=Q10f1fvO3O2O2O2pB112MpB112NpB112OQ3Up,4segsfuftQ5cQ1IQ3VQ3WfQQ2bQ1UQ1@Q1KfuQ1cO2O2O1O2Q4yO2ftQ1gQ3aO1foQ2@Q2AO1Q2BQ2CfRfuf0O3Q2EQ2SQ2bQ1UQ1@Q1KfvQ1cO2O2O1S69Q1KfvQ1WO2S6:fRfuf0O6O2Q2Np-0Q2BQ2OQ2CfSfvf1O3Q2EQ2SQ5vQ1KfwQ1WO2fSfvf1O6f0Q1=Q2@Q2AO1f1Q3dQ2AQ3VQ5wQ4yO2fvQ1gQ3aO1O4O3S6;Q6;Q2Wp-0Q6;O2O9pB0120fNf0O1g03f^Q2SQ69Q6:fRfufQQ5afhQ5ef0f<f:f@f5f2O?O2Q2BQ2CQ2<p,4segsfvQ1IO3fuf0O3Q1=Q2@Q2AO1f0Q3dQ2AQ3VQ3WfRQ69O2Q4yO2fuQ1gQ3aO1O4O3O2epB0122Q3fQ10Q11Q3aO1Q2BQ5nQ1<Q4[Q5rO2S6<O2Q2Np-0Q2BQ2OQ4XQ5sfxf3f2f1O5Q1<Q4BQ1<Q4mQ1=Q10f2fxO3S6=O2O2S6>f0Q1<Q1=Q3ff3Q4=Q3VQ5{Q4yO2O1O3Q1<Q6=Q4BO2S6?O2S6@Q6@Q2Wp-0Q6@O2O9pB0120Q53Q2YQ3fQ54Q3fQ2BQ6>Q1<Q55Q6?O2O2pB012IS6AQ2YQ3fQ4yQ6AQ4AQ1<Q4[Q1<Q57Q5qO2O2S6BQ1<Q59Q6?O2S6CpB1000Q1<Q57Q1<Q5qQ4[O2O2S6DQ1<Q4BQ1<Q59Q6=O2S6EO2S6FpB1000Q6BQ4KQ4BQ6EQ6CQ4BQ1<Q5>Q1=Q10f3fyO3S6GO2Q4KQ5?Q1=Q10f4fzO3S6HQ1<Q5?Q1<Q6HQ4RO2O2Q5?Q1=Q10f5f{O3Q4AQ5AQ1<Q1=Q10f6f|O3S6IQ4SO2f1Q4AQ6IQ4Sf0f3O4O4pB012JpB012Cf0O5pB012KpB012Lf0O5pB012CQ6DQ4KQ59Q6?Q6FQ59Q1<Q6GQ3{O2Q4KQ6HQ4RQ1<Q4RQ1<Q5?Q6HO2O2Q6HQ4NQ4AQ4SQ1<Q5AQ6IO2f0Q4AQ5AQ6If3f1O4O4pB012JpB012Cf0O5pB012KpB012Lf0O5pB012CO4Q2BQ6<Q6DO2eQ54Q5CO6Q4=Q3VQ60Q4yO2O1Q4VQ60Q4yO2O6O2pB012MpB012NpB012OfXfYO=pB012TpB012an10112201021112G01f0f3O2pB212apB2122i2d3HndpB212dpB012TpB012\n0112101020101f0f3O2pB212\pB2121i2e3HnepB212epB012TpB012PpB012UpB012BpB012VpB012WpB012XpB012YpB012Zi2f5path'pB012fpB012`f1f0O2n10112G0102012112112GfLfDfCf=f<f;f2f1f0O9pB212TpB212PpB012Uf0O1n10212112I00021112G1112EpB2121pB212Ii2g3HsppB212gi2h4HmempB212hpB212gi2i3HmfpB212ii2j1ipB212jpB212BpB012VpB012Wf1f0O2n2001000000121000000pB012Ci2k2HhpB012ki2l5HminvpB012lpB012XpB012Yf1f0O2n2111000000121000000pB012Ci2m4HrompB012mf1f0O2n2011000000121000000pB012CpB012Zf1f0O2n2011000000121000000pB012Ci2n3HflpB012nf1f0O2n2011000000121000000pB012Ci2o3Ha0pB012of1f0O2n2111000000121000000pB012Ci2p4HsvcpB012pf1f0O2n2111000000121000000pB012CpB012Hi2q2mopB012qi2r2mspB012ro").
Qed.

Lemma wr_at_read_bytes_map : forall ms a n (len : word),
  wr_at segs (ms_mem ms) a n -> bv_unsigned len <= n ->
  exists w, read_bytes_map (ms_writable_byte segs ms) (Z_to_bv 64 a) len = Some w.
Proof.
  intros ms a n len W Hlen. rewrite read_bytes_map_eq. unfold ms_writable_byte.
  pose proof (bv_unsigned_in_range 64 len).
  destruct (read_bytes_aux_wr_at segs (ms_mem ms) a n (word_to_nat len) W ltac:(unfold word_to_nat; lia)) as [w Hw].
  exists w. exact Hw.
Qed.

Lemma access_okb_wr : forall buf count,
  0 <= buf -> 0 < count -> buf + count <= TASK_SIZE ->
  access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true.
Proof.
  intros buf count Hb Hc Hbc. unfold TASK_SIZE in *. apply access_okb_of_le; rewrite ?unsigned_lit; unfold TASK_SIZE; lia.
Qed.

Lemma read_facts : forall ms mo fd buf count,
  at_node segs (NRead fd buf count) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NRead fd buf count).
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p%4p%5p%6p'2p'3g001Og021gS10g009]S11Q11Q11g022]p,4segsg03hOS12f2f1f0O3f4O3g00=`S13g00>;S14g009;S15g002VS16g0039S17g003WS18Q18Q18Q18Q18Q18g004<S19O1O1O1S1:O1O1S1;O1S1<O1S1=O1S1>O1S1?g02QSS1@f5O1g01RmS1AQ1>g00?2S1BQ1=g007aS1Cg007<S1DQ1DQ1DQ1DQ1DQ19O1O1O1O1O1S1EO1S1FO2S1GO2S1HO3Q13Q13g00AQS1IQ1CQ1DQ19O1O1S1Jf3O2g00@XS1Kf3g00A4S1LQ1CQ18Q19O1O1S1MQ1CQ1;O1S1NO2S1OO2O2Q13Q14Q1>g005;S1Pf5g006YS1QQ17Q1DQ18Q19O1O1S1RO1S1SQ1CQ18Q1RO1O1g008?S1TO3S1UO2Q1BQ1=f3O2O3Q13Q14Q1>Q1Pf5Q1QQ1SQ1CQ1DQ1RO1O1Q1TO3S1VO2Q1BQ1=f2O2O3Q13Q14Q1>Q1Pf5Q1QQ1SQ1CQ18Q18Q1DQ19O1O1S1WO1O1Q1TO3S1XO2Q1BQ1=f1O2O3Q13Q13Q1Kg00GTS1Yf1O2S1ZQ1If1Q1CQ18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1EO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1[O2S1\O2Q13Q1Ig00AmS1]f2f1O2Q1CQ18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q1<O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1^O2g03ioS1_p,4segsg02`5S1`f5O1f2f1O4O2O2O2O2O2O2g020IS1af5O1Q14Q1?g025^S1bf6O1g0153S1cQ1>O1S1dO3g026US1ep,4segsf8f7Q12f6f5f4O3O4pB1000pB1000f0Q14Q1?Q1@f7O1Q1HO3Q13Q13Q1IQ1Jf6O2Q1Kf6Q1OO2O2Q13Q14Q1>Q1Pf8Q1UO2Q1BQ1=f6O2S1fO3Q13Q14Q1>Q1Pf8Q1VO2Q1BQ1=f5O2S1gO3Q13Q14Q1>Q1Pf8Q1XO2Q1BQ1=f4O2O3Q13Q13Q1KQ1Yf4O2Q1If4Q1[O2O2Q13Q1IQ1]f5f4O2Q1^O2Q1_p,4segsQ1`f8O1f5f4O4O2O2O2O2O2O2Q13Q13Q1IQ1Jf7O2Q1Kf7Q1OO2O2Q13Q14Q1>Q1Pf9Q1UO2Q1BQ1=f7O2O3Q13Q14Q1>Q1Pf9Q1VO2Q1fO3Q13Q14Q1>Q1Pf9Q1XO2Q1gO3Q13Q13Q1KQ1Yf5O2Q1If5Q1[O2O2Q13Q1IQ1]f6f5O2Q1^O2Q1_p,4segsQ1`f9O1f6f5O4O2O2O2O2O2Q1af9O1Q14Q1?Q1bf:O1Q1dO3Q1ep,4segsf<f;Q12f:f9f8O3O4pB1000pB1000f0Q13Q1IQ1Jf9O2Q1Kf9Q1OO2O2Q13Q14Q1>Q1Pf<Q1UO2Q1BQ1=f:O2S1hO3Q13Q14Q1>Q1Pf<Q1VO2Q1BQ1=f9O2S1iO3Q13Q14Q1>Q1Pf<Q1XO2Q1BQ1=f8O2O3Q13Q13Q1KQ1Yf8O2Q1If8Q1[O2O2Q13Q1IQ1]f9f8O2Q1^O2Q1_p,4segsQ1`f<O1f9f8O4O2O2O2O2O2Q13Q14Q1>Q1Pf=Q1UO2Q1BQ1=f;O2O3Q13Q14Q1>Q1Pf=Q1VO2Q1hO3Q13Q14Q1>Q1Pf=Q1XO2Q1iO3Q13Q13Q1KQ1Yf9O2Q1If9Q1[O2O2Q13Q1IQ1]f:f9O2Q1^O2Q1_p,4segsQ1`f=O1f:f9O4O2O2O2O2Q1af=O1Q14Q1?Q1bf>O1Q1dO3Q1ep,4segsf@f?Q12f>f=f<O3O4pB1000pB1000f0Q14Q1>Q1Pf?Q1UO2Q1BQ1=f=O2S1jO3Q13Q14Q1>Q1Pf@Q1VO2Q1jO3Q13Q14Q1>Q1Pf@Q1XO2Q1BQ1=f<O2O3Q13Q13Q1KQ1Yf<O2Q1If<Q1[O2O2Q13Q1IQ1]f=f<O2Q1^O2Q1_p,4segsQ1`f@O1f=f<O4O2O2O2O2Q13Q14Q1>Q1PfAQ1VO2Q1BQ1=f>O2O3Q13Q14Q1>Q1PfAQ1XO2Q1jO3Q13Q13Q1KQ1Yf=O2Q1If=Q1[O2O2Q13Q1IQ1]f>f=O2Q1^O2Q1_p,4segsQ1`fAO1f>f=O4O2O2O2Q1afAO1Q14Q1?Q1bfBO1Q1dO3Q1ep,4segsfDfCQ12fBfAf@O3O4pB1000pB1000f0Q14Q1>Q1PfCQ1VO2Q1BQ1=f@O2S1kO3Q13Q14Q1>Q1PfDQ1XO2Q1kO3Q13Q13Q1KQ1Yf@O2Q1If@Q1[O2O2Q13Q1IQ1]fAf@O2Q1^O2Q1_p,4segsQ1`fDO1fAf@O4O2O2O2Q13Q14Q1>Q1PfEQ1XO2Q1BQ1=fAO2O3Q13Q13Q1KQ1YfAO2Q1IfAQ1[O2O2Q13Q1IQ1]fBfAO2Q1^O2Q1_p,4segsQ1`fEO1fBfAO4O2O2Q1afEO1Q14Q1?Q1bfFO1Q1dO3Q1ep,4segsfHfGQ12fFfEfDO3O4pB1000pB1000f0Q14Q1>Q1PfGQ1XO2Q1BQ1=fCO2O3Q13Q13Q1KQ1YfDO2Q1IfDQ1[O2O2Q13Q1IQ1]fEfDO2Q1^O2Q1_p,4segsQ1`fHO1fEfDO4O2O2Q13Q13Q1KQ1YfEO2Q1IfEQ1[O2O2Q13Q1IQ1]fFfEO2Q1^O2Q1_p,4segsQ1`fIO1fFfEO4O2Q1afIO1Q14Q1?Q1bfJO1Q1dO3Q1ep,4segsfLfKQ12fJfIfHO3O4pB1000pB1000f0Q13Q1KQ1YfGO2Q1IfGQ1[O2O2Q13Q1IQ1]fIfHO2Q1^O2Q1_p,4segsQ1`fLO1fIfHO4O2Q13Q1IQ1]fJfIO2Q1^O2Q1_p,4segsQ1`fMO1fJfIO4Q1afMO1Q14Q1?Q1bfNO1Q1dO3Q1ep,4segsfPfOQ12fNfMfLO3O4pB1000pB1000f0Q1IQ1]fLfKO2Q1^O2Q1_p,4segsQ1`fPO1fMfLO4Q1afPO1Q14Q1?Q1bfQO1Q1dO3f2Q1_p,4segsQ1`fSO1fPfOO4Q13Q1IQ1YfQO2Q13Q1IQ1]fQfPO2Q1LQ1MQ1CQ1<O1S1lO2S1mO2Q11Q13Q1IQ1Yf0O2S1nQ1Kf0fQO2O2g01FJS1oQ14Q15Q16Q17Q1:O1O1S1pO1S1qg03kLS1rp,4segsQ1`fVO1g00HiS1sQ1]fSf1O2O1O3Q1cQ1pO1S1tO3O1pB1000i201ipB1120O2Q1ep,4segsfUfTQ12fSfRfQO3O4f0Q1IQ1YfSO2Q13Q1IQ1]fTfSO2Q1mO2Q11Q13Q1nQ1Kf0fTO2O2Q1oQ14Q1qQ1rp,4segsQ1`fYO1Q1sQ1]fVf1O2O1O3Q1tO3O1pB1000pB1120O2Q13Q1IQ1]fUfTO2Q1mO2Q11Q13Q1nQ1Kf0fUO2O2Q1oQ14Q1qQ1rp,4segsQ1`fZO1Q1sQ1]fWf1O2O1O3Q1tO3O1pB1000pB1120Q1ep,4segsfYfXQ12fWfVfUO3O4f0Q1IQ1]fWfVO2Q1mO2Q11Q13Q1nQ1Kf0fXO2O2Q1oQ14Q1qQ1rp,4segsQ1`f]O1Q1sQ1]fZf1O2O1O3Q1tO3O1pB1000pB1120g02?ZS1up,4segsf\Q1GO3g02h4g02<PS1vg02=HS1wO1g02>FS1xg02>_S1yQ1up,4segsf^Q1GO3S1zf]f0O3g03lIS1{g02leS1|g02m^S1}Q1zg00EBS1~O2S20O1Q1}Q1zg00DcS21Q1~O1O2S22Q1}Q1zQ21Q21Q1~O1O1S23O2S24Q1zf]f0O6O2g02A]S25p-0Q1xg02BWS26Q1yQ1up,4segsf_Q1GO3S27f^f1O3Q1{Q1|Q1}Q27Q1~O2O1Q1}Q27Q21Q1~O1O2S28Q1}Q27Q23O2S29Q27f^f1O6f0Q1{Q1BQ1=f]O2S2:Q1BQ1=f\O2S2;Q1BQ1=f[O2S2<Q27f^f1O6S2=Q2=g02D@S2>p-0Q2=O2O9i215lemmapB0121g03mLQ1zf]f0g004aS2?Q11Q1FO2O4g00RZS2@Q1>Q1Pf^Q1UO2S2AQ1>Q1xQ1{Q1|f0O1Q28Q29Q27f^f1O6Q2=O2i221bpB0122Q2@Q1>Q1Pf^Q1VO2S2BQ1>Q1xQ1{Q1|Q1Pf_Q1UO2O1S2Cf0Q29Q27f^f1O6Q2=O2pB0122Q2@Q1>Q1Pf^Q1XO2S2DQ1>Q1xQ1{Q2CQ1Pf_Q1VO2S2Ef0Q27f^f1O6Q2=O2pB0122Q2@Q1>Q2;Q1>Q1xQ1{Q1|f0O1Q2EQ1Pf_Q1XO2S2FQ27f^f1O6Q2=O2pB0122Q2@Q1>Q2<Q1>Q1xQ1{Q1|Q2:O1S2Gf0Q2FQ27f^f1O6Q2=O2pB0122Q2@Q1>Q1BQ1=fZO2S2HQ1>Q1xQ1{Q2GQ2;f0Q27f^f1O6Q2=O2pB0122Q2@Q1>Q2;Q1>Q1xQ1{f0Q2;Q2<Q27f^f1O6Q2=O2pB0122g031:p-0Q1xg031hQ1{Q2;Q2<Q2HQ1zf]f0O6O4Q1|Q2;O1g03o7Q2;Q2@Q11f\Q11Q1Kf0Q1OO2S2Ii231zpB0123g018>S2JQ1MQ1NO2S2KQ1KQ1YQ1MO2S2LQ1IQ1YQ1NO2Q1KQ1YQ1OO2pB1000S2MpB1000S2NQ1IQ1YQ1MO2S2Og018fS2Pg019BS2QQ1MQ1Nf1O3pB0000i242HapB0124S2RQ2OQ2PQ1IQ1YQ1OO2pB1000pB1124S2SQ2JQ1MQ1lO2S2TQ2LQ1IQ1YQ1lO2Q1KQ1YQ1mO2pB1000S2UpB1000S2VQ2OQ2PQ2QQ1MQ1lf1O3pB0000pB0124S2WQ2OQ2PQ1IQ1YQ1mO2pB1000pB1124S2Xf1Q2?g019fg01:LQ1YQ1MO2O2Q2LeS2YO1S2ZQ2Uf4Q2YO1S2[Q2Mp-0Q11g00Y=S2\g00dmS2]O1g0000S2^Q2]O1g012gS2_Q11f1O2S2`g00f7S2aQ11O1g013ES2bg00g9S2cQ11O1g00gdS2dg00hCS2eQ2eg00hcS2fg01:mS2gQ2cQ11O1Q2dQ2eQ2eQ2fg01>:S2hQ2cQ11O1Q2dQ2eQ2eQ2ff3O6S2ig00fUS2jQ2cQ11O1Q2dQ2eQ2eQ2fg00iCS2kQ11g013iS2lQ11Q19O2S2mg01;QS2ng01<8S2oQ11g00inS2pQ11Q1MO2S2qQ17Q1;O1O3O4g00k8S2rO7S2sO7Q1cQ2eO1Q2sO8g00kXQ2cQ11O1Q2fO2S2tg00l:f0f2Q2?g00S8S2ug00_eS2vO2Q14Q2ug00llf0f2O2Q2vO3dg00mXQ11Q1Yf1O3O4S2wi254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128i294__p1pB0129p-0Q11Q13f1Q2IO2Q1Kf1Q1OO2pB1000pB1128pB1129f0Q1IQ1JfcO2S2xfcfYO3i2:7__arithpB212:i2;6__sat6pB212;i2<6__sat4pB212<i2=6__sat3pB212=pB212<i2>6__sat5pB212>pB212;g00BJS2yQ1=Q2;O2g01BKS2zf\Q2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2MQ11Q2\Q2]O1Q2^Q2]O1Q2`Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2pQ11Q1JO2S2{g00jQS2|Q2mO4Q2rO7S2}Q2sO7Q1cQ2eO1Q2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2pQ11Q1YO2S2~Q2|Q2mO4Q2rO7S30Q2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2mQ2nQ2oQ11Q2qQ1=O3O4Q2rO7O7S31O8Q2tQ2wpB2125pB2126pB2127pB0128S32Q11Q13Q1IQ1Jf0O2Q2IO2Q13Q1IQ1Yf1O2S33Q1Kf1Q1mO2O2S34pB1000pB1128S35f0fcfYO2pB212:pB212;pB212<pB212=pB212<pB212>pB212;O2O6O2O6Q2DfFO6Q2BfJO6Q2AfNO6Q24g034Hp,4segsf^Q1GO3O6Q22g035jp,4segsf^Q1GO3O6Q20g037Lp,4segsf^Q1GO3O6O2i2?1opB012?Q1vQ1wO1Q1xQ1yf1f]f0O3Q1{Q2;Q2<Q2Hf1f]f0O6O2pB112?g0403f[fZQ2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2MQ11Q2\Q2]O1Q2^Q2]O1Q2`Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ30Q1cQ2eO1Q30O8Q2tQ2wpB2125pB2126pB2127pB0128Q11Q1nQ33pB1000pB1128f0fbf>O2pB212:pB212;pB212<pB212=pB212<pB212>pB212;Q1IQ1Yf[O2eQ2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2Mp-0Q11Q2\Q2]O1Q2^Q2]O1Q2`Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2~Q2nQ2mO4Q2rO7S36Q2iO7Q1cQ2eO1Q36O8Q2tQ2wpB2125pB2126pB2127pB0128pB0129p-0Q11Q13Q1KQ1Yf0O2S37f1O2Q1ZpB1000pB1128pB1129f0Q1IfaQ1[O2fafIO3pB212:pB212;pB212<pB212=pB212<pB212>pB212;Q1KQ1YfZO2eQ2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2MQ11Q11Q2\Q2]O1Q2^Q2]O1g012IS38Q11Q2_Q11f2O2S39f1g00eYS3:Q11O1O4S3;Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11g015UQ11Q2mQ2lQ11Q18Q19O1O2S3<O3Q2|Q2pQ11Q1^O2O4Q2rO7S3=Q1cQ2eO1Q3=O8Q2tQ2wpB2125pB2126pB2127pB0128i2@4__x2pB012@Q11Q11Q1IQ1]f0f1O2Q1^O2Q1IQ1]f1f2O2Q1^O2pB1000pB1128pB112@f0fafbfEO3pB212:pB212;pB212<pB212=pB212<pB212>pB212;Q1IQ1]f[fZO2g00CQO2eO5Q14Q2ug00TSQ2<Q2yQ1=Q2HO2O2Q2vO3g01R5S3>g01nVS3?f^O1Q2:O2Q15g01PES3@O1Q2?Q15Q3@O1f0O2Q14Q15Q3@O1Q3>Q3?f_O1Q1BQ1=f^O2O2f0O3Q15Q3@Q14Q15Q3@O1Q3>Q3?faO1Q1BQ1=f`O2S3AO2f0O3Q1ep,4segsfcfbQ12faf`f_O3O4i2A3HlkpB112Af1Q3@Q14Q15Q3@O1Q3>Q3?fbO1Q1BQ1=faO2S3BO2Q1AQ3@f0O2S3CO3g041cfcQ1BQ1=fbO2S3Df1fBf0O5g043JS3Eg02IdS3FQ1>Q1>Q13Q14Q3@f2g01Q=S3Gf0O1O3Q1KQ2yQ1=Q1BQ1=fcO2S3HO2Q1JO2O2i2B1cpB012BO2Q3EQ14Q3@f1g03R=S3IO3Q3Fg01SOS3JQ3JQ3FQ1>Q1>Q3FQ2^Q1pO1S3KQ3KQ13Q14Q3@f4g01T?S3Lf2f1O2S3MO3Q14Q15Q3KO1S3Ng01U7S3Og01UlS3PffO1f2O2Q1AQ3Kf0O2S3QO3O2i2C1dpB012CO2i2D3offpB012DO2i2E1ppB012EO2O2O2Q3EQ3FQ1>Q1>Q13Q14Q3@f3Q3Gf0O1O3Q1KQ2yQ1=Q1BQ1=fdO2O2Q1JO2O2pB012BO2Q3EQ14Q3@f2Q3IO3Q3FQ3JQ3JQ3FQ1>Q1>Q3FQ3KQ3KQ13Q14Q3@f5Q3MO3Q14Q3NQ3OQ3PfgO1f2O2Q3QO3O2pB012CO2pB012DO2pB012EO2O2Q1ep,4segsfffeQ12fdfcfbO3O4f0Q3FQ1>Q1>Q13Q14Q3@f4Q3Gf0O1O3Q1KQ2yQ1=Q1BQ1=feO2O2Q1JO2O2pB012BO2Q3FQ1>Q1>Q13Q14Q3@f5Q3Gf0O1O3Q1KQ2yQ1=Q1BQ1=ffO2S3RO2Q1JO2O2pB012BQ1ep,4segsfhfgQ12fffefdO3O4S3Sf0Q1>Q13Q14Q3@f7Q3Gf0O1O3Q1KQ2yQ1=Q1BQ1=fhO2S3TO2Q1JO2O2Q13Q14Q3@f8Q3Gf1O1O3Q1KQ2yQ1=Q1BQ1=fiO2S3UO2Q1JO2Q1ep,4segsflfkQ12fjfifhO3O4f0Q14Q3@f:Q3Gf3O1O3Q2@Q3@Q3Gf4O1Q3@Q14Q15Q3@O1Q3>Q3?fnO1Q1BQ1=fmO2S3VO2Q3CO3Q1KQ2yQ1=Q1BQ1=fnO2S3WO2S3XQ1JO2Q1ep,4segsfqfpQ12fofnfmO3O4pB1000pB112Ai2F1epB012FQ14Q15Q3@O1Q3>Q3?fmO1Q1BQ1=flO2O2Q1AQ3@Q3Gf4O1O2O3Q1KQ2yQ1=Q3VO2Q1JO2g01?;Q1ep,4segsfpfoQ12fnfmflO3O4g01<[S3YQ11Q3XQ11Q1Kf0Q1JO2S3ZpB0123f0fnQ2zfnQ2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2MQ32Q35f0fufkO2pB212:pB212;pB212<pB212=pB212<pB212>pB212;O2O6Q1KfnQ1JO2Q2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2Mp-0p-0Q11Q2\Q2]O1Q2^Q2]O1Q2`Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2mQ2nQ2{O4Q2rO7Q1cQ2eO1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2}Q2iO7Q1cQ2eO1Q2hQ2cQ11O1Q2dQ2eQ2eQ2ff4O6S3[O8O8Q2tQ2wpB2125pB2126pB2127pB0128pB0129i2G4__p2pB012Gp-0p-0Q11Q3ZQ13Q1IQ1Jf1O2f2O2f4pB1000pB1000pB1128pB1129pB112Gf0g01>^S3\Q1KfvQ1OO2fvf7flO5pB212:pB212;pB212<pB212=pB212<pB212>pB212;i2H2HkpB212HO2pB012HpB012Af;f0f:O7i2I1HpB012If1f0O2n2001000000121000000pB012IpB012Bf1f0O2i2J1xn201100000012112J000pB012If0O1Q3EQ14Q3@f3Q3IO3Q3FQ3JQ3JQ3FQ1>Q1>Q3FQ3KQ3KQ13Q14Q3@f6Q3MO3Q14Q3NQ3OQ3PfhO1f2O2Q3QO3O2pB012CO2pB012DO2pB012EO2O2Q3EQ14Q3@f4Q3IO3Q3FQ3JQ3JQ3FQ1>Q1>Q3FQ3KQ3KQ13Q14Q3@f7Q3MO3Q14Q3NQ3OQ3PfiO1f2O2Q3QO3O2pB012CO2pB012DO2pB012EO2Q3Sf0Q14Q3@f5Q3IO3Q2@Q3@Q3IQ3@Q14Q15Q3@O1Q3>Q3?fiO1Q3TO2Q3CO3Q1ep,4segsfkfjQ12fifhfgO3O4pB112ApB012FQ14Q15Q3@O1Q3>Q3?fhO1Q1BQ1=fgO2S3]O2Q1AQ3@Q3IO2S3^O3g03DRS3_p,4segsfjfiQ12fhfgffO3S3`Q1Gg029dS3ag03HVS3bg043dS3cO1Q2\g008[S3dQ1>Q3KO2O1S3eQ2\Q3dQ1>Q1>O2O1S3fQ3fQ2\g02:bS3gO1Q2\Q3dQ1>g00H2S3hO2O1S3iO6S3jfiQ2\g02;ZS3kO1fbQ1vQ1wO1Q1xQ1yf>fjf0O3Q1{Q3UQ3TQ3]f>fjf0O6O2Q25p-0Q1xQ26Q1yf?fkf1O3Q1{Q1BQ1=fjO2Q3UQ3Tf?fkf1O6f0Q14Q1vQ1wO1f1g02CHS3lQ1wQ3jfkQ2\Q3kO1O4O3S3mQ3mQ2>p-0Q3mO2O9pB0121f=f0O1g044YQ3UQ3TQ3]f>fjf0f1f<O8O2Q1xQ1yQ1up,4segsfkQ1GO3fjf0O3Q14Q1vQ1wO1f0Q3lQ1wQ3jfjQ2\Q3kO1O4O3O2epB012?g02HFS3nQ10Q2^Q3kO1Q2@Q15Q3@O1Q3^Q15Q3@O1Q1xQ13Q14Q2^Q3kO1f1Q2\Q3kO1O3S3oQ15Q3@p-0f0Q3@p-0f0Q3\Q15Q3Kp-0Q3OQ3PfpO1f1O2Q13Q14Q3nf7Q3ag046ES3pQ1pg047=S3qf0f1Q3WO3S3rO2S3sg0482S3tQ1BQ1=foO2Q3rO2Q3fQ3fQ2\Q3gO1Q3iO6O3Q14Q10f6g03_TS3ug03`KS3vQ3?fqO1Q1BQ1=fpO2Q3Lf2g0497S3wQ1=f1Q3sO3O2O3fqO2O3O2Q3\i2K4datan10112J00021112K00Q3\Q3\Q3\Q13Q14Q3nf4g03MIS3xQ3cO1O3S3yQ14Q10f3fnO3S3zO2Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\i2L1fi2M4chani2N6offseti2O2ski2P2idi2Q6writeri2R2rdi2S2wri2T4sidei2U2sti2V3ctxi2W6familyi2X2afn0112L000>1012M2112E12D2012E12N2012E12N2012E12N001012O2012P12Q2012R12S003012P12T12U1012V1012W2012P12XQ13Q14Q3nf3Q3xg049\S3{O1O3S3|Q14Q10f2fmO3S3}O2n10112J00021112L00O2Q13Q14Q3nf3g02LSS3~Q3jO1S40O3Q13Q3}Q3oO2S41O2O2pB012?Q2@Q3nQ3jQ3nQ1xQ13Q3oQ13Q14Q3nf3Q3xQ3cO1O3Q3}O2O2Q13Q14Q3nf3f0O3S42Q41O2O2i2Y1rpB012Yg03S5S43Q1IQ1JfkO2S44Q1KfkQ1OO2Q1xQ13Q14Q2^Q3kO1f0Q2\Q3kO1O3S45Q13Q14Q3nf2Q3jO3S46Q14Q10f1flO3S47O2O2Q13Q46Q13Q47Q45O2S48O2S49O2Q44Q1KflQ1OO2Q43Q1KQ1YfkO2S4:Q1IfkQ1[O2Q1xQ13Q14Q2^Q3kO1f2Q2\Q3kO1O3S4;Q13Q14Q3nf4Q3jO3S4<Q3zO2O2Q13Q4<Q13Q3zQ4;O2O2O2Q4:Q1IflQ1[O2g00OOS4=Q13Q14Q2^Q3kO1f4Q2\Q3kO1O3S4>Q13Q14Q3nf6Q3jO3S4?Q14Q10f5fpO3S4@O2O2S4AQ13Q14Q3nf7Q3jO3S4BQ13Q14Q10f6fqO3S4CQ14Q2^Q3kO1f5Q2\Q3kO1O3S4DO2S4EO2S4FpB1000Q13Q4?Q13Q4@Q4>O2O2S4GQ13Q4DQ13Q4BQ4CO2S4HO2S4IpB1000Q4AQ43Q4DQ4HQ4FQ4DQ13Q14Q3nf8Q3jO3Q14Q10f7frO3S4JO2Q43Q14Q3nf9Q3jO3S4KQ14Q10f8fsO3S4LQ13Q4KQ13Q4LQ14Q2^Q3kO1f7Q2\Q3kO1O3S4MO2O2Q4KQ14Q10f9ftO3Q4=Q14Q3nf;Q3jO3S4NQ13Q14Q10f:fuO3S4OQ14Q2^Q3kO1f9Q2\Q3kO1O3S4PO2f1Q4=Q4OQ4Pf0f3O4O4i2Z2H6pB012Zi2[2H3pB012[f0O5i2\2H5pB012\i2]2H4pB012]f0O5pB012[Q4GQ43Q4BQ4EQ4IQ4BQ13Q4JQ14Q2^Q3kO1f6Q2\Q3kO1O3S4QO2Q43Q4LQ4MQ13Q4MQ13Q4KQ4LO2O2Q4LQ14Q2^Q3kO1f8Q2\Q3kO1O3S4RQ4=Q4PQ13Q4NQ4OO2f0Q4=Q4NQ4Of3f1O4O4pB012ZpB012[f0O5pB012\pB012]f0O5pB012[O4i2^2H2pB012^i2_2H1pB012_fSO5i2`2H0pB012`pB012IfaO5Q1xQ13Q45Q13Q14Q3nf2Q3xQ3cO1O3Q47O2O2Q49O2eQ40g02NLS4SQ3bQ3cO1Q3eQ3fO3O6Q3>Q3?flO1Q1BQ1=fkO2O2f3O6Q1xg02P4S4TQ12fkfjfiO3flf2f1f0O5Q13Q14Q3nf2Q40O3Q48O2O2ei2a3evspB012ai2b3mo'pB012bi2c3rsppB012cfGfHO=pB012Af6f0f5O7pB012If0O1Q3FQ3JQ3JQ3FQ1>Q1>Q3FQ3KQ3KQ13Q14Q3@f8Q3MO3Q14Q3NQ3OQ3PfjO1f2O2Q3QO3O2pB012CO2pB012DO2pB012EO2Q3FQ3JQ3JQ3FQ1>Q1>Q3FQ3KQ3KQ13Q14Q3@f9Q3MO3Q14Q3NQ3OQ3PfkO1f2O2Q3QO3O2pB012CO2pB012DO2pB012EQ1ep,4segsfjfiQ3`O4f0Q3JQ3FQ1>Q1>Q3FQ3KQ3KQ13Q14Q3@f;Q3MO3Q14Q3NQ3OQ3PfmO1f2O2Q3QO3O2pB012CO2pB012DO2Q3FQ1>Q1>Q3FQ3KQ3KQ13Q14Q3@f<Q3Lf3f1O2O3Q14Q3NQ3OQ3PfnO1f3O2Q3QO3O2pB012CO2pB012DQ1ep,4segsfnfmQ12flfkfjO3O4f0Q1>Q3FQ3KQ3KQ13Q14Q3@f>Q3Lf5f1O2O3Q14Q3NQ3OQ3PfpO1f5O2Q3QO3O2pB012CO2Q3FQ3KQ3KQ13Q14Q3@f?Q3Lf6f2O2O3Q14Q3NQ3OQ3PfqO1f6O2Q3QO3O2pB012CQ1ep,4segsfrfqQ12fpfofnO3O4f0Q3KQ13Q14Q3@fAQ3Lf8f4O2O3Q14Q3NQ3OQ3PfsO1f8O2Q3QO3O2Q13Q14Q3@fBQ3Lf9f5O2O3Q14Q3NQ3OQ3PftO1f9O2Q1AQ3Kf1O2O3Q1ep,4segsfvfuQ12ftfsfrO3O4f0Q14Q3@fDQ3Lf;f7O2O3Q2@Q3@Q3Lf<f8O2S4UQ3@Q14Q15Q3@O1Q3>Q3?fxO1Q1BQ1=fwO2S4VO2Q3CO3Q14Q3NQ3OQ3PfyO1f>O2Q1AQ3Kf6O2O3Q1ep,4segsf{fzQ12fyfxfwO3O4pB1000pB112ApB012FQ14Q15Q3@O1Q3>Q3?fwO1Q1BQ1=fvO2S4WO2Q1AQ3@Q4UO2O3Q14Q3NQ3OQ3PfxO1f=O2Q1AQ3Kf5O2S4XO3Q3qf6f:Q4WO3Q3KQ2@Q11Q2yQ1=Q4VO2S4YQ11Q14Q1>Q1BQ1=f0O2Q1BQ1=fxO2S4ZO3pB0123g04:PQ4VO1g04<>S4[Q4VO1S4\g04=;Q4VQ2@Q11fwQ11Q1If0Q1[O2S4]pB0123Q2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2Mp-0Q11Q2\Q2]O1Q2^Q2]O1Q2`Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2iQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2mQ2|Q2pQ11Q1[O2S4^O4Q2rO7S4_O7Q1cQ2eO1Q4_O8Q2tQ2wpB2125pB2126pB2127pB0128pB0129p-0Q11Q13f1Q4]O2Q1\pB1000pB1128pB1129f0Q1KQ1Yf~O2f~ffO3pB212:pB212;pB212<pB212=pB212<pB212>pB212;Q4YQ2zfwQ2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2MQ11Q2\Q2]O1Q2^Q2]O1Q2`Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ36Q4_O7Q1cQ2eO1Q31O8Q2tQ2wpB2125pB2126pB2127pB0128S4`Q11Q13Q37Q4]O2Q34pB1000pB1128S4af0f~ffO2pB212:pB212;pB212<pB212=pB212<pB212>pB212;O2O6Q1IQ4Yg00FYO2eO2O6Q14Q1>Q1BQ1=Q4\O2Q4VO3Q2@Q3Kg04>>Q1pg00[kS4bQ4ZO1S4cg04>]S4dQ1pQ4bf<O1f8O3S4eO3S4fQ3KQ1Ig00?XS4gg00@8S4hQ1pf0O2O1fyO2i2d1lpB012dQ2@Q3hg04?;S4iQ4cQ4hQ1pQ4eO2O2S4jQ3hQ1IQ4gf0O1fyO2i2e1npB012eQ2@Q11fxQ11Q1IQ4gQ4ig04?RS4kf0O1Q4hQ1pQ4dQ1pQ4kQ2yQ1=f=O2O1f9O3O2O2O1fyO2pB0123g03L^Q1IQ4gQ4iQ4kfxO1Q4hQ1pQ4dQ1pQ4kQ2yQ1=f<O2O1f8O3O2S4lO2S4mO1S4nfxO2Q1Ig00X@S4og04@2S4pQ1YfxO2S4qQ4gQ4lO1S4rO2S4sfxO2g00cAQ11Q11Q1IQ11f0pB012JQ1IQ11Q11g01=7Q1If1f0O2O1i2f1ypB012fpB012JQ4nQ4sg01=US4tQ3hQ11Q11Q11Q4gQ4gQ11f0pB012JQ11f0pB012JQ3hQ2?Q11Q4gf0O1O2pB012JQ4mQ4sg04@OQ3hQ3hQ3hQ11Q11Q11g04A5Q4gQ4gQ4gQ4og04AUQ4kfxO1Q4qQ4tQ11Q3hQ11Q11Q4kQ11f0pB012JQ4gQ11Q4pQ1Yf0O2pB012Jg04B8fxfxQ2?Q11fxO2S4uO<Q4lQ4rQ2?Q11Q4rO2OBO<fxfxQ4uO<g00dHS4vQ4lO1Q1IQ1YQ4rO2g04BeQ1YfyO2Q3EQ13Q1KQ1YfyO2Q14Q11Q4pQ1YfyO2S4wfyO3O2Q13Q1IfyQ1YO2Q14Q11Q4wQ1YO3O2O2Q4pQ1YfzO2Q11g04CGf0Q4gQ4hQ1pQ4dQ1pQ4kQ2yQ1=f?O2O1f;O3O2O1S4xO2Q3EQ13Q1Kf0Q4xO2Q14Q11Q4of0Q4xO2S4yf0O3O2Q13Q1IQ4xf0O2Q14Q11Q4yQ4xO3O2O2Q4of1Q4gQ4hQ1pQ4dQ1pQ4kQ2yQ1=f@O2O1f<O3O2O1O2Q11Q2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2Mp-0p-0p-0p-0Q11Q11Q11Q11g00NQS4zQ2]g00n7S4{g00ncS4|Q11g0114S4}Q11Q21Q21Q23O1S4~O1O2Q4|Q11Q4}Q11Q4~O2Q4|Q11Q4}Q11Q23O2S50Q4}Q11Q1~O2S51O3O3S52O3g011]S53O2Q4zQ2]Q4{Q52Q53O2Q2\Q2]O1O3O3Q2^Q2]O1Q38Q11Q38Q11Q3:Q11O1f2Q2_Q11f4O2O4f1Q38Q11Q2_Q11f3O2f4Q3:Q11O1O4O4Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fg04CiS54Q2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2hQ2cQ11O1Q2dQ2eQ2eQ2ff6O6Q2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2mg014LS55Q2lQ11Q1WO2S56O4Q2rO7O7Q2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2lQ11Q1RO2S57Q2|Q56O4Q2rO7Q2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2mQ55Q57O4Q2rO7O7O7Q1cQ2eO1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ54Q2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2hQ2cQ11O1Q2dQ2eQ2eQ2ff7O6Q2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q56Q55Q3<O4Q2rO7O7Q2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q3<Q2|Q2~O4Q2rO7Q2hQ2cQ11O1Q2dQ2eQ2eQ2ff8O6O7O7Q1cQ2eO1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2~Q2nQ3<O4Q2rO7Q2hQ2cQ11O1Q2dQ2eQ2eQ2ff9O6O7Q1cQ2eO1Q2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2mQ2|Q3<O4Q2rO7S58O8O8O8Q2tQ2wpB2125pB2126pB2127pB0128pB012@i2g4__x3pB012gi2h4__x4pB012hpB0129pB012Gi2i4__p3pB012ii2j4__p4pB012jp-0p-0p-0p-0Q11Q11Q11Q11Q3EQ13f4Q14Q11f0f3O3O2Q13Q1If2f3O2Q14Q11f0f2O3O2O2Q3EQ13f6Q14Q11f4f2O3O2Q13Q1If2Q1YO2f7O2O2Q13Q1KQ1Yf3O2f9O2Q1If3f4O2pB1000pB1000pB1000pB1128pB112@pB112gpB112hpB1129pB112GpB112ipB112jf0Q1Ip+01EQ1[O2S59Q14Q11f9Q1YO3Q1KQ1Yp+01EO2Q1Kf9Q4gQ4hQ1pQ4dQ1pQ4kQ2yQ1=fHO2O1fDO3O2O1S5:O2f9Q5:p+01Ef7f8f:flO;pB212:i2k6__sat8pB212kpB212;pB212>pB212;i2l6__sat7pB212lpB212ki2m2z4pB212mpB212]i2n2z3pB212npB212[i2o4cstrpB212oO4Q2yQ1=Q4ZO2Q2zfxQ2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2MQ4`Q4af0p+01@fgO2pB212:pB212;pB212<pB212=pB212<pB212>pB212;O2O6Q1IQ4gQ4jO1fxO2eQ4hQ1pQ4fO2g04DMQ1pQ4cQ4eO3O6Q3qf8f<Q4ZO3g04Dof8f<Q4ZO3O6Q1IQ4gQ4hQ1pf1O2O1fxO2g04Enf}fzfyQ3pQ1pf2O2S5;f\Q2@Q11Q4gQ4hQ1pf2O2S5<O1S5=Q11Q1If0fzO2pB0123Q4vQ5<O1S5>Q1IQ1YQ5=O2S5?Q2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2MQ11Q11Q2\Q2]O1Q2^Q2]O1Q3;Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ58Q1cQ2eO1Q58O8Q2tQ2wpB2125pB2126pB2127pB0128pB012@Q11Q11Q1If0f1O2Q1If1f2O2S5@pB1000pB1128pB112@f0p+01BQ4gQ4hQ1pf:O2O1S5Af8O3pB212:pB212;pB212<pB212=pB212<pB212>pB212;pB212oQ2yQ1=Q1BQ1=Q5=O2O2Q2zQ5=Q5>Q5?Q2KQ2NQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2Mp-0Q11Q11Q4zQ2]Q4{Q4|Q11Q50Q4|Q11Q4}Q11Q21Q1~O1O2Q51O3O3Q53O2Q2\Q2]O1O3Q2^Q2]O1Q38Q11Q3:Q11O1f1Q39O4Q2aQ11O1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ30Q1cQ2eO1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q2mQ2|Q2lQ11Q1DQ19O1O2S5BO4Q2rO7Q1cQ2eO1Q2bQ2cQ11O1Q2dQ2eQ2eQ2fQ2gQ2cQ11O1Q2dQ2eQ2eQ2fQ3[Q2jQ2cQ11O1Q2dQ2eQ2eQ2fQ2kQ11Q5BQ2|Q4^O4Q2rO7O7Q1cQ2eO1Q31O8O8O8Q2tQ2wpB2125pB2126pB2127pB0128pB012@pB0129p-0Q11Q11Q1nQ5@Q13f4Q1If3Q1[O2O2Q13Q1IQ1Yf3O2Q1Kf3Q1mO2O2pB1000pB1000pB1000pB1128pB112@pB1129f0Q1KQ1Yp+01BO2p+01BQ5Af7f8fiO6pB212:pB212;pB212<pB212=pB212<pB212>pB212;pB212oO2O6Q1IQ2yQ1=Q5;O2fyO2eO6Q3FQ3KQ3KQ14Q3Ng04GeS5Cg04HbS5Dp,4segsf~O2Q1BQ1=f{O2Q3pQ1pf3O2O3Q3QO3i2p1wpB012pO2Q3FQ3KQ3KQ14Q3NQ5CQ5Dp,4segsp+01@O2Q1BQ1=f|O2Q3pQ1pf4O2O3Q3QO3pB012pQ1ep,4segsp+01@f~Q12f}f|f{O3O4f0Q3KQ14Q3NQ5CQ5Dp,4segsp+01BO2Q1BQ1=f~O2Q3pQ1pf6O2O3Q3QO3Q3_p,4segsp+01Cp+01BQ12p+01Ap+01@f~O3Q1GQ3aQ3pQ1pf7O2S5EQ3tQ1BQ1=p+01@O2S5Ff7O2Q3fQ3fQ2\Q3gO1Q3iO6Q3uQ3vQ3?p+01BO1Q1BQ1=p+01AO2S5GQ3LfFQ3wQ1=fBQ5EO3S5HO2O3p+01BO2Q2\Q3kO1fzQ1vQ1wO1Q1xQ1yfVp+01Cf0O3Q1{Q1BQ1=p+01BO2S5IQ5GQ5FfVp+01Cf0O6O2Q25p-0Q1xQ26Q1yfWp+01Df1O3Q1{Q1BQ1=p+01CO2S5JQ5IQ5GfWp+01Df1O6f0Q14Q1vQ1wO1f1Q3lQ1wQ3aQ3pQ1pf9O2S5KQ3tQ5If9O2Q3fQ3fQ2\Q3gO1Q3iO6Q3uQ3vQ3?p+01DO1Q5JQ3LfHQ3wQ1=fDQ5KO3O2O3p+01DO2Q2\Q3kO1O4O3S5LQ5LQ2>p-0Q5LO2O9pB0121fUf0O1g04IjQ5IQ5GQ5FfVp+01Cf0fGfCf?f2f:fTf9O=Q3qf?fCQ1BQ1=Q4[Q5FO1O2O3Q3KQ14Q3NQ5Cg04KWS5MfWO1Q5IQ3pQ1pf0O2S5NO3Q1AQ3Kf3O2O3Q1xQ1{Q1BQ1=p+01DO2S5OQ5JQ5IfXp+01Ef2O6Q14Q1vQ1wO1f2Q3lQ1wQ3aQ3pQ1pf1O2S5PQ3tQ5Jf1O2Q3fQ3fQ2\Q3gO1Q3iO6Q3uQ3vQ3?p+01EO1Q5OQ3LfIQ3wQ1=fEQ5PO3O2O3p+01EO2Q2\Q3kO1O4O3O2pB1000i2q2bspB212qQ3YQ1>Q1BQ1=Q4[Q5GO1O2Q1>Q3qfAfEf0O3Q3KQ14Q3NQ5CQ5MfYO1Q5OQ5NO3Q4XO3Q1xQ1{Q1BQ1=p+01FO2S5QQ1BQ1=p+01EO2S5RQ5OfZp+01Gf4O6Q14Q1vQ1wO1f4Q3lQ1wQ3aQ5PQ3tQ5Rf1O2Q3fQ3fQ2\Q3gO1Q3iO6Q3uQ3vQ3?p+01GO1Q5QQ3LfKQ3wQ1=fGQ5PO3O2O3p+01GO2Q2\Q3kO1O4O3O2pB1000pB212qpB0122f0Q5Gf8O6Q3qf@fDQ5GO3Q3KQ14Q3NQ5CQ5MfXO1Q5JQ5NO3Q1AQ3Kf4O2O3Q1xQ1{Q5RQ5OQ5JfYp+01Ff3O6Q14Q1vQ1wO1f3Q3lQ1wQ3aQ5PQ3tQ5Of1O2Q3fQ3fQ2\Q3gO1Q3iO6Q3uQ3vQ3?p+01FO1Q5RQ3LfJQ3wQ1=fFQ5PO3O2O3p+01FO2Q2\Q3kO1O4O3O2pB1000pB212qf0Q2@Q1>Q1qpB1000S5SQ5Dp,4segsp+01FO2Q5SQ14Q3NQ5Cf0Q5OQ3pQ1pQ3qfBfFQ5JO3S5TO2S5UO3Q4XO3pB012?f3Q5MQ1up,4segsp+01FQ1GO3O1g04LMp,4segsp+01FQ1GO3O6O1i2r1RpB212rpB212rO2Q1xQ1yQ1up,4segsp+01DQ1GO3p+01Cf0O3Q14Q1vQ1wO1f0Q3lQ1wQ3aQ3pQ1pf8O2S5VQ3tQ5Gf8O2Q3fQ3fQ2\Q3gO1Q3iO6Q3uQ3vQ3?p+01CO1Q5IQ3LfGQ3wQ1=fCQ5VO3O2O3p+01CO2Q2\Q3kO1O4O3O2epB012?Q3nQ10Q2^Q3kO1Q2@Q15Q3@O1Q1AQ3@Q3LfIfEO2O2Q15Q3@O1Q1xQ13Q3oQ15Q3@p-0f0Q3@p-0f0Q3\Q15Q3Kp-0Q3OQ3Pp+01IO1f1O2Q13Q14Q3nf7Q3aQ3pQ1pQ3qf0f1Q1BQ1=p+01GO2S5WO3S5XO2S5YQ3tQ1BQ1=p+01HO2S5ZQ5XO2Q3fQ3fQ2\Q3gO1Q3iO6O3Q14Q10f6Q3uQ3vQ3?p+01JO1Q1BQ1=p+01IO2S5[Q3Lf2Q3wQ1=f1Q5YO3O2O3p+01JO2O3O2Q3\n10112J00021112K00Q3\Q3\Q3\Q13Q3yQ14Q10f3p+01GO3O2Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\n0112L000>1012M2112E12D2012E12N2012E12N2012E12N001012O2012P12Q2012R12S003012P12T12U1012V1012W2012P12XQ13Q3|Q14Q10f2p+01FO3O2n10112J00021112L00O2Q13Q14Q3nf3Q3~Q3aQ3pQ1pf;O2S5\Q3tQ5Of;O2Q3fQ3fQ2\Q3gO1Q3iO6O1O3Q13Q14Q10f2Q3uQ3vQ3?p+01FO1Q5RQ3LfJQ3wQ1=fFQ5\O3O2O3p+01FO2O3Q3oO2S5]O2S5^O2pB012?Q2@Q3NQ1AQ3KfAO2Q3NQ1xQ13Q3oQ15Q3Kp-0f0Q13Q14Q3nf4Q3aQ3pQ1pQ3qf0fGQ5OO3S5_O2S5`Q3tQ5RQ5_O2Q3fQ3fQ2\Q3gO1Q3iO6O3Q14Q10f3Q3uQ3vQ3?p+01GO1Q5QQ3LfKQ3wQ1=fGQ5`O3O2O3p+01GO2O3O2Q3\n10112J00021112K00O2Q5^O2pB012?Q2@Q3nQ3aQ3pQ1pf:O2S5aQ3tQ5Jf:O2S5bQ3fQ3fQ2\Q3gO1Q3iO6S5cQ3nQ1xQ13Q3oQ13Q14Q3nf3Q3aQ5UQ3tQ5OQ5TO2Q3fQ3fQ2\Q3gO1Q3iO6O3Q14Q10f2Q3uQ3vQ3?p+01FO1Q5RQ3LfJQ3wQ1=fFQ5UO3O2O3p+01FO2O3O2O2Q13Q42Q5]O2O2pB012YQ43Q1IQ1Jp+01DO2S5dQ1Kp+01DQ1OO2Q1xQ13Q45Q13Q14Q3nf2Q5cO3S5eQ14Q10f1Q3uQ3vQ3?p+01EO1Q5OQ3LfIQ3wQ1=fEQ5aO3O2O3p+01EO2O3S5fO2O2Q13Q5eQ13Q5fQ45O2S5gO2S5hO2Q5dQ1Kp+01EQ1OO2Q43Q1KQ1Yp+01DO2S5iQ1Ip+01DQ1[O2Q1xQ13Q4;Q13Q14Q3nf4Q3aQ3pQ1pf<O2S5jQ3tQ5Rf<O2Q3fQ3fQ2\Q3gO1Q3iO6O3S5kQ14Q10f3Q3uQ3vQ3?p+01GO1Q5QQ3LfKQ3wQ1=fGQ5jO3O2O3p+01GO2O3S5lO2O2Q13Q5kQ13Q5lQ4;O2O2O2Q5iQ59Q4=Q13Q4>Q13Q14Q3nf6Q3aQ3pQ1pf>O2S5mQ3tQ5Wf>O2Q3fQ3fQ2\Q3gO1Q3iO6O3S5nQ14Q10f5Q3uQ3vQ3?p+01IO1Q5ZQ3LfMQ3wQ1=fIQ5mO3O2O3p+01IO2O3S5oO2O2S5pQ13Q14Q3nf7Q3aQ3pQ1pf?O2S5qQ3tQ5Zf?O2Q3fQ3fQ2\Q3gO1Q3iO6O3S5rQ13Q14Q10f6Q3uQ3vQ3?p+01JO1Q5[Q3LfNQ3wQ1=fJQ5qO3O2O3p+01JO2O3S5sQ4DO2S5tO2S5upB1000Q13Q5nQ13Q5oQ4>O2O2S5vQ13Q4DQ13Q5rQ5sO2S5wO2S5xpB1000Q5pQ43Q4DQ5wQ5uQ4DQ13Q14Q3nf8Q3aQ3pQ1pf@O2S5yQ3tQ5[f@O2Q3fQ3fQ2\Q3gO1Q3iO6O3Q14Q10f7Q3uQ3vQ3?p+01KO1Q1BQ1=p+01JO2S5zQ3LfOQ3wQ1=fKQ5yO3O2O3p+01KO2O3S5{O2Q43Q14Q3nf9Q3aQ3pQ1pfAO2S5|Q3tQ5zfAO2Q3fQ3fQ2\Q3gO1Q3iO6O3S5}Q14Q10f8Q3uQ3vQ3?p+01LO1Q1BQ1=p+01KO2Q3LfPQ3wQ1=fLQ5|O3O2O3p+01LO2O3S5~Q13Q5}Q13Q5~Q4MO2O2Q5}Q14Q10f9Q3uQ3vQ3?p+01MO1Q1BQ1=p+01LO2S60Q3LfQQ3wQ1=fMQ3pQ1pfBO2O3O2O3p+01MO2O3Q4=Q14Q3nf;Q3aQ3pQ1pfCO2S61Q3tQ60fCO2Q3fQ3fQ2\Q3gO1Q3iO6O3S62Q13Q14Q10f:Q3uQ3vQ3?p+01NO1Q1BQ1=p+01MO2Q3LfRQ3wQ1=fNQ61O3O2O3p+01NO2O3S63Q4PO2f1Q4=Q63Q4Pf0f3O4O4pB012ZpB012[f0O5pB012\pB012]f0O5pB012[Q5vQ43Q5rQ5tQ5xQ5rQ13Q5{Q4QO2Q43Q5~Q4MQ13Q4MQ13Q5}Q5~O2O2Q5~Q4RQ4=Q4PQ13Q62Q63O2f0Q4=Q62Q63f3f1O4O4pB012ZpB012[f0O5pB012\pB012]f0O5pB012[O4pB012^pB012_fkO5pB012`pB012IfyO5Q1xQ13Q45Q13Q14Q3nf2Q3aQ3pQ1pQ3qfAfEQ5IO3S64O2S65Q3tQ5JQ64O2Q3fQ3fQ2\Q3gO1Q3iO6O3Q14Q10f1Q3uQ3vQ3?p+01EO1Q5OQ3LfIQ3wQ1=fEQ65O3O2O3p+01EO2O3O2O2Q5hO2eQ3~Q5cO1S66Q4SQ5aQ5bQ3fO3O6Q3OQ3Pp+01EO1fIO2f;O6Q3>Q3?p+01EO1Q5OO2f<O6Q1xQ4TQ12p+01Dp+01Cp+01BO3p+01Ef2f1f0O5Q13Q14Q3nf2Q66O3Q5gO2O2epB012apB012bpB012cf_g04N1p+01BQ5GfFfBQ5Hf`f9O7O=i2s2HwpB012spB012pf1f0O2n201100000012112J000pB212Fi2t4HlenpB212ti2u3HclpB212upB212qi2v3HfspB012vpB012AfEf0fDO7pB012If1f0O2n2001000000121000000pB012IpB012Cf1f0O2n200100000012112J000pB012IpB012Df1f0O2n201100000012112J000pB012IpB012Ef1f0O2n201100000012112J000pB012If0O1n201100000021100011000pB012If0O1n211100000021100011000pB212?pB012ApB012Ff0O1Q14Q15Q3@O1Q3>Q3?f`O1Q1BQ1=f_O2S67O2Q1cQ3@O1O3Q3_p,4segsfbfaQ12f`f_f^O3Q1GQ3aQ3bQ3{O1Q3eQ3fQ3fQ2\Q3gO1Q3iO6S68faQ2\Q3kO1fZQ1vQ1wO1Q1xQ1yf6fbf0O3Q1{Q3BQ3AQ67f6fbf0O6O2Q25p-0Q1xQ26Q1yf7fcf1O3Q1{Q3DQ3BQ3Af7fcf1O6f0Q14Q1vQ1wO1f1Q3lQ1wQ68fcQ2\Q3kO1O4O3S69Q69Q2>p-0Q69O2O9pB0121f5f0O1g04O[Q3BQ3AQ67f6fbf0f1O7O2Q1xQ1yQ1up,4segsfcQ1GO3fbf0O3Q14Q1vQ1wO1f0Q3lQ1wQ68fbQ2\Q3kO1O4O3O2epB012?Q3nQ10Q2^Q3kO1Q2@Q15Q3@O1Q1cQ3@O1Q15Q3@O1Q1xQ13Q3oQ15Q3@p-0f0Q3@p-0f0Q3\Q15Q3Kp-0Q3OQ3PfhO1f1O2Q13Q14Q3nf7Q3aQ3pQ1pQ3qf0f1Q3RO3S6:O2S6;Q3tQ3]Q6:O2Q3fQ3fQ2\Q3gO1Q3iO6O3Q14Q10f6Q3uQ3vQ3?fiO1Q3TQ3Lf2Q3wQ1=f1Q6;O3O2O3fiO2O3O2Q3\n10112J00021112K00Q3\Q3\Q3\Q13Q3yQ14Q10f3ffO3S6<O2Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\n0112L000>1012M2112E12D2012E12N2012E12N2012E12N001012O2012P12Q2012R12S003012P12T12U1012V1012W2012P12XQ13Q3|Q14Q10f2feO3S6=O2S6>n10112J00021112L00O2Q13Q14Q3nf3Q3~Q68O1S6?O3Q13Q6=Q3oO2S6@O2O2pB012?Q2@Q3nQ68Q3nQ1xQ13Q3oQ6>O2Q13Q42Q6@O2O2pB012YQ43Q2xQ1KfcQ1OO2Q1xQ13Q45Q13Q14Q3nf2Q68O3S6AQ14Q10f1fdO3S6BO2O2Q13Q6AQ13Q6BQ45O2S6CO2S6DO2Q2xQ1KfdQ1OO2Q43Q1KQ1YfcO2S6EQ1IfcQ1[O2Q1xQ13Q4;Q13Q14Q3nf4Q68O3S6FQ6<O2O2Q13Q6FQ13Q6<Q4;O2O2O2Q6EQ1IfdQ1[O2Q4=Q13Q4>Q13Q14Q3nf6Q68O3S6GQ14Q10f5fhO3S6HO2O2S6IQ13Q14Q3nf7Q68O3S6JQ13Q14Q10f6fiO3S6KQ4DO2S6LO2S6MpB1000Q13Q6GQ13Q6HQ4>O2O2S6NQ13Q4DQ13Q6JQ6KO2S6OO2S6PpB1000Q6IQ43Q4DQ6OQ6MQ4DQ13Q14Q3nf8Q68O3Q14Q10f7fjO3S6QO2Q43Q14Q3nf9Q68O3S6RQ14Q10f8fkO3S6SQ13Q6RQ13Q6SQ4MO2O2Q6RQ14Q10f9flO3Q4=Q14Q3nf;Q68O3S6TQ13Q14Q10f:fmO3S6UQ4PO2f1Q4=Q6UQ4Pf0f3O4O4pB012ZpB012[f0O5pB012\pB012]f0O5pB012[Q6NQ43Q6JQ6LQ6PQ6JQ13Q6QQ4QO2Q43Q6SQ4MQ13Q4MQ13Q6RQ6SO2O2Q6SQ4RQ4=Q4PQ13Q6TQ6UO2f0Q4=Q6TQ6Uf3f1O4O4pB012ZpB012[f0O5pB012\pB012]f0O5pB012[O4pB012^pB012_fKO5pB012`pB012IfYO5Q1xQ13Q45Q13Q14Q3nf2Q3xQ3{O1O3Q6BO2O2Q6DO2eQ6?Q4SQ3bQ3{O1Q3eQ3fO3O6Q3>Q3?fdO1Q3HO2f3O6Q1xQ4TQ12fcfbfaO3fdf2f1f0O5Q13Q14Q3nf2Q6?O3Q6CO2O2epB012apB012bpB012cf?f@O=pB012An10112?00021112L01f0O1pB212ApB212?i2w4HaccpB212wi2x3HsppB212xpB2120i2y2_HpB012yi2z3Hc0pB012zf1f0O2n2001000000121000000pB012Ii2{3Hb0pB012{f1f0O2n2011000000121000000pB212Ii2|2HhpB012|i2}5HminvpB012}i2~1WpB012~i304HbufpB0130f1f0O2n2101000000121000000pB012Ii314HcntpB0131f1f0O2n2111000000121000000pB012Ii323Ha2pB0132f1f0O2n2011000000121000000pB012Ii333Ha1pB0133f1f0O2n2011000000121000000pB012Ii343Ha0pB0134f1f0O2n2011000000121000000pB012Ii353HfdpB0135f1f0O2n2011000000121000000pB012Ii364HsvcpB0136f1f0O2n2111000000121000000pB012Ii375countpB0137i383bufpB0138i392fdpB0139i3:2mopB013:i3;2mspB013;o").
Qed.

End PerNode2.

Section PerNode3.
Variable segs : list Segment.

Lemma iovs_ok_of_at : forall ms iovs bufs,
  ms_rom ms = seg_rom segs ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs ->
  Z.of_nat (length (concat bufs)) < 2^63 ->
  Forall2 (iov_ok (ms_read_byte ms)) iovs bufs /\
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs.
Proof.
  intros ms iovs bufs Hrom H. induction H as [|iov bs iovs bufs (Hl & Htop & Hb) _ IH]; intros Hlen; [split; constructor|].
  cbn [concat] in Hlen. rewrite length_app in Hlen.
  destruct IH as [IH1 IH2]; [lia|]. split; constructor.
  - split; [exact Hl|]. split; [lia|]. eapply bytes_at_in; eassumption.
  - exact IH1.
  - split; [exact Hl|]. split; [lia| unfold TASK_SIZE; exact Htop].
  - exact IH2.
Qed.

Lemma writev_facts : forall ms mo fd bufs,
  at_node segs (NWritev fd bufs) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NWritev fd bufs).
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p'2g001Og021gS10g009]S11g0000S12Q12g002VS13g0039S14g003WS15Q15Q15g004<S16O1O1S17O1S18O1O1S19O1S1:O1g022]p,4segsg04QGS1;f1f0O2f3O3g00=`S1<g00>;S1=g009;S1>Q13Q14Q15Q15Q15Q18O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg02QSS1Ef4O1g01RmS1FQ1Cg00?2S1GQ1Bg007aS1HQ15g007<S1IQ1?O1O1O1S1JO2S1KO2S1LO3Q1<g043JS1MQ1=Q11f2Q1HQ16O1O3Q1=Q11f2Q1HQ15Q16O1O1S1NO3O2Q1<Q1=Q1Cg005;S1Of4g006YS1PQ14Q1IQ15Q16O1O1S1QO1S1RQ1HQ15Q1QO1O1g008?S1SO3S1TO2Q1GQ1Bf2O2O3Q1<Q1=Q1CQ1Of4Q1PQ1RQ1HQ15Q15Q1IQ16O1O1S1UO1O1Q1SO3S1VO2Q1GQ1Bg00?XS1Wg00@8S1XQ1:f1O2S1YO1S1ZO2O3Q1<Q1<g00DIS1[g00DcS1\g00EBS1]O1Q1YO2Q1[Q1YQ1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1]O1O1S1^O1S1_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1`O2O2Q1<g00AQS1aQ1WQ1XQ19g00F>S1bQ19f1O2O2O1g00FYS1cO2Q1<Q1=Q1CQ1>Q19O1pB1000S1dg02\0S1ef4O1g02\nS1fp,4segsO1O3Q1<Q1ag00AmS1gg00BJS1hQ1BQ1Of4Q1PQ1RQ1HQ1IQ1QO1O1S1iQ1SO3S1jO2O2g00EaS1kQ1HQ1?O1S1lQ1ZO2O2Q1HQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1AO1O1O1O1S1mO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1nO2g02IdS1oQ12g008[S1pQ1CQ1CO2S1qO1S1rQ1rQ1<g02^US1sp,4segsg02`5S1tf5O1Q1hQ1BQ1Of5Q1jO2O2g00;]S1uf0O1O4g00=BS1vQ1qQ1:Q1qQ1:Q1<Q1=Q1Cg00>UQ1CQ1Cf1O3Q1GQ1BQ1WQ1XQ19f0O2O1S1wO2O3S1xQ1<Q1aQ1gQ1hQ1Bg00C4Q1CQ1Cf1O3O2S1yQ1wO2S1zQ1nO2S1{Q1sp,4segsQ1tf7O1Q1yf0O4O2O2i202bspB0120i213iovpB0121f0f2O5O2i224iovspB0122O2O2O2O2O2O2O2O2g020IS1|f4O1Q1=Q1Dg025^S1}f5O1g0153S1~Q1CO1S20O3g026US21p,4segsf7f6Q1;f5f4O2O4pB1000pB1000f0Q1=Q1DQ1Ef6O1Q1LO3Q1<Q1MQ1=Q11f5Q1HQ16O1O3Q1=Q11f5Q1NO3O2Q1<Q1=Q1CQ1Of7Q1TO2Q1GQ1Bf5O2O3Q1<Q1=Q1CQ1Of7Q1VO2Q1GQ1BQ1WQ1XQ1:f4O2S22O1S23O2O3Q1<Q1<Q1[Q1\Q1]O1Q22O2Q1[Q22Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f4O2O2O1Q1cO2Q1<Q1=Q1dQ1ef7O1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1Of7Q1jO2O2Q1kQ1lQ23O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf8O1Q1hQ1BQ1Of8Q1jO2O2S24Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf:O1Q1yf0O4O2O2pB0120pB0121f0f5O5O2pB0122O2O2O2O2O2O2O2O2Q1<Q1MQ1=Q11f6Q1HQ16O1O3Q1=Q11f6Q1NO3O2Q1<Q1=Q1CQ1Of8Q1TO2Q1GQ1Bf6O2O3Q1<Q1=Q1CQ1Of8Q1VO2Q1GQ1BQ1WQ1XQ1:f5O2S25O1S26O2O3Q1<Q1<Q1[Q1\Q1]O1Q25O2Q1[Q25Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f5O2O2O1Q1cO2Q1<Q1=Q1dQ1ef8O1Q1fp,4segsO1O3Q1<Q1aQ1gQ24Q1kQ1lQ26O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf9O1Q1hQ1BQ1Of9Q1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf;O1Q1yf0O4O2O2pB0120pB0121f0f6O5O2pB0122O2O2O2O2O2O2O2Q1|f8O1Q1=Q1DQ1}f9O1Q20O3Q21p,4segsf;f:Q1;f9f8O2O4pB1000pB1000f0Q1MQ1=Q11f8Q1HQ16O1O3Q1=Q11f8Q1NO3O2Q1<Q1=Q1CQ1Of;Q1TO2Q1GQ1Bf9O2O3Q1<Q1=Q1CQ1Of;Q1VO2Q1GQ1BQ1WQ1XQ1:f8O2S27O1S28O2O3Q1<Q1<Q1[Q1\Q1]O1Q27O2Q1[Q27Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f8O2O2O1Q1cO2Q1<Q1=Q1dQ1ef;O1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1Of;Q1jO2O2Q1kQ1lQ28O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf<O1Q1hQ1BQ1Of<Q1jO2O2S29Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf>O1Q1yf0O4O2O2pB0120pB0121f0f9O5O2pB0122O2O2O2O2O2O2O2Q1<Q1=Q1CQ1Of<Q1TO2Q1GQ1Bf:O2O3Q1<Q1=Q1CQ1Of<Q1VO2Q1GQ1BQ1WQ1XQ1:f9O2S2:O1S2;O2O3Q1<Q1<Q1[Q1\Q1]O1Q2:O2Q1[Q2:Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f9O2O2O1Q1cO2Q1<Q1=Q1dQ1ef<O1Q1fp,4segsO1O3Q1<Q1aQ1gQ29Q1kQ1lQ2;O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf=O1Q1hQ1BQ1Of=Q1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf?O1Q1yf0O4O2O2pB0120pB0121f0f:O5O2pB0122O2O2O2O2O2O2Q1|f<O1Q1=Q1DQ1}f=O1Q20O3Q21p,4segsf?f>Q1;f=f<O2O4pB1000pB1000f0Q1=Q1CQ1Of>Q1TO2Q1GQ1Bf<O2O3Q1<Q1=Q1CQ1Of?Q1VO2Q1GQ1BQ1WQ1XQ1:f<O2S2<O1S2=O2O3Q1<Q1<Q1[Q1\Q1]O1Q2<O2Q1[Q2<Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f<O2O2O1Q1cO2Q1<Q1=Q1dQ1ef?O1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1Of?Q1jO2O2Q1kQ1lQ2=O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tf@O1Q1hQ1BQ1Of@Q1jO2O2S2>Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfBO1Q1yf0O4O2O2pB0120pB0121f0f=O5O2pB0122O2O2O2O2O2O2Q1<Q1=Q1CQ1Of@Q1VO2Q1GQ1BQ1WQ1XQ1:f=O2S2?O1S2@O2O3Q1<Q1<Q1[Q1\Q1]O1Q2?O2Q1[Q2?Q1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f=O2O2O1Q1cO2Q1<Q1=Q1dQ1ef@O1Q1fp,4segsO1O3Q1<Q1aQ1gQ2>Q1kQ1lQ2@O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfAO1Q1hQ1BQ1OfAQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfCO1Q1yf0O4O2O2pB0120pB0121f0f>O5O2pB0122O2O2O2O2O2Q1|f@O1Q1=Q1DQ1}fAO1Q20O3Q21p,4segsfCfBQ1;fAf@O2O4pB1000pB1000f0Q1=Q1CQ1OfBQ1VO2Q1GQ1BQ1WQ1XQ1:f?O2O1O2O3Q1<Q1<Q1[Q1\Q1]O1Q1XQ1:f@O2S2AO2Q1[Q2AQ1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19f@O2O2O1Q1cO2Q1<Q1=Q1dQ1efCO1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1OfCQ1jO2O2Q1kQ1lQ1WQ2AO1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfDO1Q1hQ1BQ1OfDQ1jO2O2S2BQ1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfFO1Q1yf0O4O2O2pB0120pB0121f0fAO5O2pB0122O2O2O2O2O2Q1<Q1<Q1[Q1\Q1]O1Q1XQ1:fAO2S2CO2Q1[Q2CQ1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19fAO2O2O1Q1cO2Q1<Q1=Q1dQ1efDO1Q1fp,4segsO1O3Q1<Q1aQ1gQ2BQ1kQ1lQ1WQ2CO1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfEO1Q1hQ1BQ1OfEQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfGO1Q1yf0O4O2O2pB0120pB0121f0fBO5O2pB0122O2O2O2O2Q1|fDO1Q1=Q1DQ1}fEO1Q20O3Q21p,4segsfGfFQ1;fEfDO2O4pB1000pB1000f0Q1<Q1[Q1\Q1]O1Q1XQ1:fCO2S2DO2Q1[Q2DQ1`O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19fDO2O2O1Q1cO2Q1<Q1=Q1dQ1efGO1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1OfGQ1jO2O2Q1kQ1lQ1WQ1XQ1:fDO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfHO1Q1hQ1BQ1OfHQ1jO2O2S2EQ1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfJO1Q1yf0O4O2O2pB0120pB0121f0fEO5O2pB0122O2O2O2O2Q1<Q1aQ1WQ1XQ19Q1bQ19fEO2O2O1Q1cO2Q1<Q1=Q1dQ1efHO1Q1fp,4segsO1O3Q1<Q1aQ1gQ2EQ1kQ1lQ1WQ1XQ1:fEO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfIO1Q1hQ1BQ1OfIQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfKO1Q1yf0O4O2O2pB0120pB0121f0fFO5O2pB0122O2O2O2Q1|fHO1Q1=Q1DQ1}fIO1Q20O3Q21p,4segsfKfJQ1;fIfHO2O4pB1000pB1000f0Q1aQ1WQ1XQ19Q1bQ19fGO2O2O1Q1cO2Q1<Q1=Q1dQ1efKO1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1OfKQ1jO2O2Q1kQ1lQ1WQ1XQ1:fHO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfLO1Q1hQ1BQ1OfLQ1jO2O2S2FQ1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfNO1Q1yf0O4O2O2pB0120pB0121f0fIO5O2pB0122O2O2O2Q1<Q1=Q1dQ1efLO1Q1fp,4segsO1O3Q1<Q1aQ1gQ2FQ1kQ1lQ1WQ1XQ1:fIO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfMO1Q1hQ1BQ1OfMQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfOO1Q1yf0O4O2O2pB0120pB0121f0fJO5O2pB0122O2O2Q1|fLO1Q1=Q1DQ1}fMO1Q20O3Q21p,4segsfOfNQ1;fMfLO2O4pB1000pB1000f0Q1=Q1dQ1efNO1Q1fp,4segsO1O3Q1<Q1aQ1gQ1hQ1BQ1OfOQ1jO2O2Q1kQ1lQ1WQ1XQ1:fLO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfPO1Q1hQ1BQ1OfPQ1jO2O2S2GQ1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfRO1Q1yf0O4O2O2pB0120pB0121f0fMO5O2pB0122O2O2Q1<Q1aQ1gQ2GQ1kQ1lQ1WQ1XQ1:fMO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfQO1Q1hQ1BQ1OfQQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfSO1Q1yf0O4O2O2pB0120pB0121f0fNO5O2pB0122O2Q1|fPO1Q1=Q1DQ1}fQO1Q20O3Q21p,4segsfSfRQ1;fQfPO2O4pB1000pB1000f0Q1aQ1gQ1hQ1BQ1OfRQ1jO2O2Q1kQ1lQ1WQ1XQ1:fOO2O1O2O2Q1nO2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfTO1Q1hQ1BQ1OfTQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfVO1Q1yf0O4O2O2pB0120pB0121f0fQO5O2pB0122O2Q1oQ1rQ1rQ1<Q1sp,4segsQ1tfUO1Q1hQ1BQ1OfUQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfWO1Q1yf0O4O2O2pB0120pB0121f0fRO5O2pB0122Q1|fTO1Q1=Q1DQ1}fUO1Q20O3Q21p,4segsfWfVQ1;fUfTO2O4pB1000pB1000f0Q1rQ1<Q1sp,4segsQ1tfWO1Q1hQ1BQ1OfWQ1jO2O2Q1uf0O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfYO1Q1yf0O4O2O2pB0120pB0121f0fTO5O2Q1<Q1sp,4segsQ1tfXO1Q1hQ1BQ1OfXQ1jO2O2Q1uf1O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfZO1Q1yf0O4O2O2pB0120pB0121f1fUO5Q1|fXO1Q1=Q1DQ1}fYO1Q20O3Q21p,4segsf[fZQ1;fYfXO2O4pB1000pB1000f0Q1sp,4segsQ1tfZO1Q1hQ1BQ1OfZQ1jO2O2Q1uf3O1O4Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tf]O1Q1yf0O4O2O2pB0120pB0121f4fXO5Q1|f[O1Q1=Q1DQ1}f\O1Q20O3g04Rgf^f7f[f?f2g00b1S2HQ1<Q1[Q1\Q1]O1Q1XQ1:f[O2S2IO2S2JQ1[Q2IQ1`O2S2KO2Q1<Q1aQ1HQ16O1Q1WQ2IO1S2LO2S2MQ1aQ2LQ1HQ1mO1S2NO2S2OO2S2Pg00bXS2QQ2JQ2KQ2MQ2Og00cAS2Rg00H2S2SQ11Q1[Q1WQ1ag00cfS2TQ1\Q1]O1Q1HQ16O1g004aS2UQ11Q1HQ16O1O2S2VQ2IQ2LQ2UQ11Q2LO2S2WO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ2IQ2LQ2WQ1`Q2NQ2UQ11Q2NO2S2XO<O6fGO4Q2Pg00dHS2YQ1XQ19Q1bQ19f\O2O2S2ZO1Q1ag00GTS2[Q1WQ2ZO1O2Q2YQ1XQ1:f]O2S2\O1Q1aQ2[Q1WQ2\O1O2g018>S2]Q1NQ1HQ1IQ1IQ1IQ1IQ1IQ16O1O1O1O1O1S2^O1S2_O2g00@XS2`Q2[Q1NO2S2aQ1aQ2[Q2_O2Q2`Q2[g00A4S2bQ1NQ2_O2S2cO2pB1000S2dpB1000Q1aQ2[Q1NO2S2eg018fS2fg019BS2gQ1NQ2_f1O3pB0000i232HapB0123Q2eQ2fQ1aQ2[Q2cO2pB1000pB1123f1Q2Ug019fg01:LQ2[Q1NO2O2Q2aeO1S2hQ2dQ11g00Y=S2ig00dmS2jO1Q12Q2jO1g012gS2kQ11f1O2S2lg00f7S2mQ11O1g013ES2ng00g9S2oQ11O1g00gdS2pg00hCS2qQ2qg00hcS2rg00fUS2sQ2oQ11O1Q2pQ2qQ2qQ2rg00iCS2tQ11g013iS2uQ11Q16O2S2vg00jQS2wg00inS2xQ11Q1HQ15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ2^O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2yO2O4g00k8S2zO7S2{Q1~Q2qO1Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vg01;QS2|g01<8S2}Q11Q2xQ11Q1NO2S2~Q14Q2^O1O3O4Q2zO7O8g00kXQ2oQ11O1Q2rO2S30g00l:f0f2Q2Ug00S8S31g00_eS32O2Q1=Q31g00llf0f2O2Q32O3dg00mXQ11Q2[f1O3O4S33i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127Q11Q1af0Q2yO2S34Q2`f1Q2cO2pB1000pB1127f0Q1WQ1XQ19Q1bQ19fbO2O2O1fJO2i287__arithpB2128i296__sat4pB2129i2:6__sat3pB212:pB2129i2;5cstr0pB212;i2<4cstrpB212<i2=5Hcnt0pB212=O6Q1<Q1vQ1qQ1:g04TWS35g02g0S36f^O1O1f7f[O5Q1vQ1qQ1:Q1qQ1:Q1<Q1xQ1<Q2`Q1wQ2cO2Q1aQ1zg00CQS37O2O2O2pB0120pB0121S38f7f[O5O2Q1<Q1vQ1qQ1:Q35Q36f_O1O1f8f\O5Q1vQ1qQ1:Q38f8f\O5Q21p,4segsf`f_Q1;f^f]O2O4f0Q1vQ1qQ1:Q35Q36faO1O1f:f^O5Q1vQ1qQ1:Q38f;f_O5g04V7Q1qQ1:Q1qQ1:Q1<Q1xQ1<Q1{Q1sp,4segsQ1tfeO1Q1yf0O4O2O2pB0120pB0121f<f`f7O6Q1=Q2SQ1XQ1qf<O2Q1XQ1:f`O2O3g04VZfcfbf7fYO4Q1<Q1=Q1>g01PES39O1g01R5S3:g01nVS3;fcO1Q1GQ1BfbO2S3<O2Q1FQ39g01Q=S3=Q3<O1O2O3Q1=Q31g04X<S3>Q3<O1g00_ES3?O3O2Q1<Q1=Q1>Q39O1Q3:Q3;fdO1Q1GQ1BfcO2S3@O2Q1FQ39Q3=Q3@O1O2O3Q1=Q31Q3>Q3@O1Q3?O3Q21p,4segsfffeQ1;fdfcO2O4f0Q1=Q1>Q39O1Q3:Q3;ffO1Q1GQ1BfeO2S3AO2Q1FQ39Q3=Q3AO1O2O3Q1=Q31Q3>Q1GQ1BffO2O1Q3?O3g02?ZS3Bp,4segsfiQ1KO3g02h4Q1bQ19fgO2Q1:g02<PS3Cg02=HS3DO1g02>FS3Eg02>_S3FQ3Bp,4segsflQ1KO3S3Gfkf0O3g04Y6S3Hg02leS3Ig02m^S3JQ3GQ1]O2S3KO1Q3JQ3GQ1\Q1]O1O2S3LQ3JQ3GQ1^O2S3MQ3Gfkf0O6O2g02A]S3Np-0Q3Eg02BWS3OQ3FQ3Bp,4segsfmQ1KO3S3Pflf1O3Q3HQ3IQ3JQ3PQ1]O2O1Q3JQ3PQ1\Q1]O1O2S3QQ3JQ3PQ1^O2S3RQ3Pflf1O6f0Q3HQ1GQ1BfkO2S3SQ1OfmQ1jO2S3TQ1GQ1BQ1WQ1XQ1qfFO2O1O2S3UQ3Pflf1O6S3VQ3Vg02D@S3Wp-0Q3VO2O9i2>5lemmapB012>g04Z;Q3Gfkf0Q2UQ11Q1JO2O4g00RZS3XQ1CQ1OflQ1TO2S3YQ1CQ3EQ3HQ3If0O1Q3QQ3RQ3Pflf1O6Q3VO2i2?1bpB012?Q3XQ1CQ1OflQ1jO2S3ZQ1CQ3EQ3HQ3IQ1OfmQ1TO2O1S3[f0Q3RQ3Pflf1O6Q3VO2pB012?Q3XQ1CQ1OflQ1VO2S3\Q1CQ3EQ3HQ3[Q3Tf0Q3Pflf1O6Q3VO2pB012?Q3XQ1CQ1GQ1BfjO2S3]Q1CQ3EQ3HQ3If0O1Q3TQ1OfmQ1VO2Q3Pflf1O6Q3VO2pB012?Q3XQ1CQ1GQ1BQ1WQ1XQ1:fiO2S3^O1S3_O2S3`Q1CQ3EQ3HQ3IQ3SO1S3aQ3Tf0Q3Pflf1O6Q3VO2pB012?Q3XQ2SQ3^Q2SQ3EQ3HQ3aQ3TQ1GQ1BQ1WQ1XQ1:fjO2S3bO1S3cO2S3dQ3Pflf1O6Q3HQ3SQ3TQ1GQ1BQ1Wf0O1O2S3eQ3Pflf1O6O2i2@1npB012@Q3XQ1CQ3]Q1CQ3EQ3Hf0Q3TQ3dQ3Pflf1O6Q3HQ3SQ3TQ3dQ3Pflf1O6O2pB012?g031:p-0Q3Eg031hQ3HQ3]Q3ZQ3`Q3Gfkf0O6O4Q3IQ3]O1g03o7Q3]Q3XQ11fjQ11Q2`f0Q2bQ1NQ1HQ1@O1S3fO2S3gO2i2A1zpB012AQ2HQ1=Q2SQ1XQ1qfEO2S3hQ3^O3Q1=Q11Q1WQ3hO1S3iQ3_O3S3jQ2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q2SQ2Sg04[fQ1=Q11Q1Wf1O1Q1Wf0O1O3Q1=Q2Sf1f0O3g04\Cf1f0O2O3i2B1ypB012Bi2C1xpB012CS3kQ3hQ3iQ2UQ11Q3iO2Q3^Q3_Q2UQ11Q3_O2O<f8O4S3lQ3jQ2HQ1<Q1[Q1\Q1]O1Q3bO2S3mQ1[Q3bQ1`O2S3nO2Q1<Q1aQ1HQ16O1Q3cO2S3oQ1aQ3cQ2NO2S3pO2S3qQ2QQ3mQ3nQ3oQ3pQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ3bQ3cQ2UQ11Q3cO2S3rO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ3bQ3cQ3rQ1`Q2NQ2XO<O6fVO4S3sQ3qQ2YQ1XQ19Q1bQ19fkO2O2S3tO1S3uQ1aQ2[Q1WQ3tO1S3vO2S3wQ2YQ1XQ1:flO2S3xO1S3yQ1aQ2[Q1WQ3xO1S3zO2S3{Q2YQ1XQ1qfIO2S3|O1S3}Q1aQ2[Q1WQ3|O1S3~O2S40Q2]Q1NQ3fO2S41Q2aQ1aQ2[Q3fO2Q2`Q2[Q3gO2pB1000S42pB1000S43Q2eQ2fQ2gQ1NQ3ff1O3pB0000pB0123S44Q2eQ2fQ1aQ2[Q3gO2pB1000pB1123S45Q2hQ42Q11Q2iQ2jO1Q12Q2jO1Q2lQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rg04CiQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vg014LS46Q2xQ11Q1HQ16O1O2S47O4Q2zO7Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ46Q2~O4Q2zO7O7S48Q1~Q2qO1Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ2|Q2}Q11Q2~Q14Q1@O1O3O4Q2zO7S49O8Q30Q33pB2124pB2125pB2126pB0127Q11Q1MQ1=Q11f0Q1HQ16O1O3Q1=Q11f0Q1NO3O2S4:Q2`f1Q3gO2pB1000pB1127f0fsfjO2S4;pB2128pB2129pB212:pB2129i2D5cstr1pB212DpB212;pB212<pB212=i2E5Hleq0pB212EQ1hQ1BQ3]O2g01BKS4<fjQ3lQ3jQ3sQ3qQ3uQ3wQ3yQ3{Q3}Q40Q2]Q1NQ1HQ1AO1S4=O2S4>Q2aQ1aQ2[Q4=O2Q2`Q2[Q2bQ1NQ4=O2S4?O2pB1000S4@pB1000S4AQ2eQ2fQ2gQ1NQ4=f1O3pB0000pB0123S4BQ2eQ2fQ1aQ2[Q4?O2pB1000pB1123S4CQ2hQ4@Q11g00NQS4DQ2jg00n7S4Eg00ncS4FQ11g00oLQ11g0105Q11g010VQ16O1O2g0114S4GQ11Q1\Q1]O1O2S4HO3Q4GQ11Q1]O2S4IO3S4Jg011]S4KO2S4LQ4DQ2jQ4LQ2iQ2jO1O3O3Q12Q2jO1Q2lQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ48Q1~Q2qO1g01:mS4MQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2xQ11Q2[O2S4NQ2wQ2vO4Q2zO7S4OQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ2|Q2}Q11Q2~Q1BO3O4Q2zO7O7S4PO8Q30Q33pB2124pB2125pB2126pB0127Q11Q4:Q1<Q1aQ2[f1O2Q2`f1Q4?O2O2pB1000pB1127Q4;pB2128pB2129pB212:pB2129pB212DpB212;pB212<pB212=pB212EO2O6O2O6Q3hf8O6Q3\fYO6Q3Yf]O6Q3Mg034Hp,4segsflQ1KO3O6Q3Lg035jp,4segsflQ1KO3O6Q3Kg037Lp,4segsflQ1KO3O6O2i2F1opB012FQ3CQ3DO1Q3EQ3Ff2fkf0O3Q3HQ3]Q1OflQ1PQ1RQ1iQ1Sg02kBQ1RQ1iO2dO3S4QO2Q1GQ1BQ3iO2S4Rf2fkf0O6O2pB112FQ3XQ11Q3iQ11Q1=Q1CQ1GQ1Bg04\fS4Sf0Q3gO2O2Q3UO3pB012AQ3XQ11Q3iQ11Q1=Q1CQ1GQ1Bf0O2Q3UO3pB012AQ2UQ1CQ4RO2Q4SQ3iQ3gO2g04]FQ3iQ3gQ3lQ3jQ3sQ3qQ3uQ3wQ3yQ3{Q3}Q40Q41Q43Q44Q45Q2hQ42p-0Q11Q11Q4DQ2jQ4EQ4FQ11Q4GQ11Q1^O2S4TQ4FQ11Q4HQ4IO3S4UO3Q4KO2Q2iQ2jO1O3S4VQ12Q2jO1g012IS4WQ11Q4WQ11Q2kQ11f2O2f2g00eYS4XQ11O1O4f1Q4XQ11O1O4S4YQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4OQ1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4MQ2oQ11O1Q2pQ2qQ2qQ2rg01>:S4ZQ2oQ11O1Q2pQ2qQ2qQ2rf4O6Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2uQ11Q17O2S4[Q2wQ2xQ11Q2NO2S4\O4Q2zO7S4]O7S4^Q1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ46Q4[O4Q2zO7S4_Q1~Q2qO1Q4MQ2oQ11O1Q2pQ2qQ2qQ2rQ4OQ49O7O8O8O8Q30Q33pB2124pB2125pB2126pB0127i2G4__x2pB012Gi2H4__p1pB012Hp-0Q11Q11Q1aQ2[f0O2S4`Q1<f3Q1af2Q2NO2S4aO2S4bQ1=Q11f2f3O3S4cQ1<Q1aQ2[f3O2S4dQ2`f3Q3gO2O2pB1000pB1000pB1000pB1127pB112GpB112Hf0Q1aQ1HQ16O1Q1WQ1XQ1:frO2O1S4eO2Q4eQ1WQ1XQ1qfNO2O1f4f7f8O6S4fpB2128pB2129pB212:pB2129pB212DpB212;pB212<pB212=pB212EO3O6Q1hQ1BQ4RO2Q4<Q3iQ3lQ3jQ3sQ3qQ3uQ3wQ3yQ3{Q3}Q40Q4>Q4AQ4BQ4CQ2hQ4@p-0Q11Q11Q4VQ12Q2jO1Q4YQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4OQ1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4^Q1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4_Q1~Q2qO1Q4PO8O8O8Q30Q33pB2124pB2125pB2126pB0127pB012GpB012Hp-0Q11Q11Q4`Q4bQ4cQ1<Q4dQ2`f3Q4?O2O2pB1000pB1000pB1000pB1127pB112GpB112HQ4fpB2128pB2129pB212:pB2129pB212DpB212;pB212<pB212=pB212EO2O6Q1=Q1Cg04]iS4gQ4RO1Q4RO3S4heQ4hQ3XQ1CQ3UQ1CQ1=g00JaS4ig00K\S4jg038nS4kf4O1Q1OfnQ1jO2S4lf0O3g00LXS4mfGO1O3pB012?Q3XQ1dQ36fmO1Q1dQ1=Q4iQ4jf0Q4lQ1GQ1BQ1WQ1XQ1qfGO2S4nO1S4oO2S4pO3Q4mfGO1O3pB012Fg01<[S4qQ1Cg00HiQ1hQ1BQ3TO2S4rO1Q1CQ1=Q4iQ4jQ36fnO1f0Q4pO3Q4mfGO1O3pB012?g02eKp,4segsfmQ4rQ1ufFO1fNfBO6g00:;Q36fmO1Q4rQ1ufFO1O3g04^kfGfkQ36fnO1Q1hQ1BQ4lO2S4sf0f;g03L^S4tQ1<Q1[Q1\Q1]O1Q4nO2S4uQ1[Q4nQ1`O2S4vO2Q1<Q1aQ1HQ16O1Q4oO2S4wQ1aQ4oQ2NO2S4xO2Q2QQ4uQ4vQ4wQ4xQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ4nQ4oQ2UQ11Q4oO2S4yO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ4nQ4oQ4yQ1`Q2NQ2XO<O6Q2HQ1=Q2SQ4nQ1XQ1:fkO2S4zO3Q1=Q11Q4oQ1WQ4zO1S4{O3S4|Q2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q3kQ4nQ4oQ4yQ4zQ4{Q2UQ11Q4{O2O<f:O4S4}Q4|Q2HQ1<Q1[Q1\Q1]O1Q3xO2S4~Q1[Q3xQ1`O2S50O2Q1<Q1aQ1HQ16O1Q3zO2S51Q1aQ3zQ2NO2S52O2S53Q2QQ4~Q50Q51Q52Q2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ3xQ3zQ2UQ11Q3zO2S54O<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ3xQ3zQ54Q1`Q2NQ2XO<O6fXO4S55Q53Q2YQ1XQ19Q1bQ19fmO2S56O2S57O1S58Q1aQ2[Q1WQ57O1O2S59Q2YQ1XQ1:fnO2S5:O1S5;Q1aQ2[Q1WQ5:O1O2S5<Q2YQ1XQ1qfKO2S5=O1S5>Q1aQ2[Q1WQ5=O1O2S5?Q11Q11Q4DQ2jQ4EQ4FQ11Q4GQ11Q1_O2Q4JO3Q4KO2Q4VO3Q12Q2jO1Q4YQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4MQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q47Q2wQ4[O4Q2zO7Q4]O7Q1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4_Q1~Q2qO1Q4MQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q47Q2wQ2vO4Q2zO7Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2vQ2wQ4\O4Q2zO7O7O8O8Q30Q33pB2124pB2125pB2126pB0127pB012GQ11Q11Q1<Q1aQ1HQ16O1f1O2Q1af1Q2NO2O2Q1=Q11f1f2O3S5@Q1<Q1aQ1HQ16O1f2O2Q4aO2pB1000pB1000pB1127pB112Gf0Q1WQ1XQ1:fqO2O1S5AQ1WQ1XQ1qfMO2O1S5Bf4f5O4pB2128pB212DpB212;pB212<pB212=pB212EO4Q4}Q4|Q55Q53Q58Q59Q5;Q5<Q5>Q5?Q11Q11Q11Q4DQ2jQ4EQ4FQ11g01I4Q11g01I]Q11Q1lO2Q4TO3Q4UO3Q4KO2Q2iQ2jO1O3Q12Q2jO1Q4WQ11Q4WQ11Q2kQ11f3O2f2Q4XQ11O1O4f1Q4XQ11O1O4Q2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q2uQ11Q15Q16O1O2S5CQ46Q4[O4Q2zO7Q1~Q2qO1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11g015US5DQ11Q2vg0168S5EQ11Q2xQ11Q1lO2S5FQ4[O3O3Q2wQ2xQ11Q1nO2S5GO4Q2zO7Q1~Q2qO1Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q5DQ11Q2vQ5EQ11Q5FQ5CO3O3Q2wQ5GO4Q2zO7O8O8Q30Q33pB2124pB2125pB2126pB0127pB012Gi2I4__x3pB012IQ11Q11Q11Q5@Q1aQ1gf1Q1kQ1lf3O2S5HO2Q1nO2Q1aQ1gf2Q5HO2Q1nO2pB1000pB1000pB1127pB112GpB112If0Q5AQ5BQ1hQ1BQ1OftQ1jO2O2f5fQO5pB2128pB212DpB212;pB212<pB212=pB212EQ1aQ1gQ4sQ1kQ1lQ4oO2O2Q37O2eQ4}Q4|Q55Q53Q58Q59Q5;Q5<Q5>Q5?Q11Q2iQ2jO1Q12Q2jO1Q2lQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ2{Q1~Q2qO1Q2{O8Q30Q33pB2124pB2125pB2126pB0127S5IQ11Q34Q1af1Q2yO2pB1000pB1127S5Jf0Q1WQ1XQ19Q1bQ19fqO2O2O1fYO2pB2128pB212DpB212;pB212<pB212=pB212EQ1aQ3vQ1cO2eO9i2J3HinpB212JQ3Tg039cQ3TO1O6Q4kQ3PO1g04`[S5Kp,4segsfmQ1KO3O6Q4gQ3UO1S5Lf0O6Q1=Q4iQ4jQ4kf3O1Q1OfmQ4QO2Q5LO3Q4mfFO1O3g04b>Q36fnO1fGfkf<O4Q1=Q11g04ceS5MfGO1Q1WQ1XQ19f3O2O1O3Q3XQ1dQ36foO1Q1dQ1=Q1>Q1:O1S5Ng04d^S5Of0fIO2Q1FQ1:Q56O2O3pB012Fg04eZQ36foO1fHflf=O4Q4kQ3Bp,4segsfoQ1KO3O1Q5Kp,4segsfoQ1KO3O6Q1=Q5NQ5OQ4kf5O1fHO2Q1FQ1:f4O2O3g04gDQ4kf6O1Q1OfpQ4QO2Q4gQ1GQ1BQ3~O2O1O3Q12Q1pQ1CQ2SO2S5PO1f6Q1:Q2UQ1:f0O2Q1=Q1:f7f0O3Q12Q19Q1=Q1:f9f0O3Q1=Q11Q5MfNO1Q1WQ1XQ19f1O2S5QO1O3Q1=Q5NQ5OQ4kf<O1fOO2Q1FQ1:f2O2O3Q21p,4segsfwfvQ1;fuftO2O4i2K2HgpB112Ki2L6HtotalpB112Li2M3EbspB112Mf1Q1=Q1:f8Q2iQ19O1S5RO3Q1=Q11Q5MfMO1Q1WQ1XQ19Q5RO2S5SO1S5TO3Q1=Q5NQ5OQ4kf;O1fNO2Q1FQ1:Q5RO2O3g03DRp,4segsfvfuQ1;ftfsO2Q1Kg03F5S5Uf5g029dS5VQ1GQ1BQ2[O2S5WQ2iQ1pQ1CQ1:O2O1S5XQ2iQ1qO1S5YQ5YQ2ig02:bS5ZO1Q2iQ5PO1S5[O6S5\O2fuQ2ig02;ZS5]O1foQ3CQ3DO1Q3EQ3Ff=fvf0O3Q3HQ1GQ1BfuO2S5^Q1OfwQ4QO2Q1GQ1BQ1WQ1XQ1qfPO2O1O2S5_f=fvf0O6O2Q3Np-0Q3EQ3OQ3Ff>fwf1O3Q3HQ1GQ1BfvO2Q1OfxQ1jO2Q1GQ1BQ1WQ1XQ1qfQO2O1O2f>fwf1O6f0Q1=Q3CQ3DO1f1g02CHS5`Q3DQ5Uf7Q5\O2fwQ2iQ5]O1O4O3S5aQ5aQ3Wp-0Q5aO2O9pB012>f;f0O1g04hIQ5^Q1OfwQ1jO2Q5_f=fvf0Q5^fPf?f>f9Q3XQ11Q5TQ11Q1=Q11f0Q2[O3pB012AQ2UQ11Q2[O2S5bQ5MfPO1f2O6O<O2Q3EQ3FQ3Bp,4segsfwQ1KO3fvf0O3Q1=Q3CQ3DO1f0Q5`Q3DQ5Uf6Q5\O2fvQ2iQ5]O1O4O3O2epB012Fg02HFS5cQ10Q12Q5]O1Q3XQ1:Q5RQ1:Q3EQ1<Q1=Q10f2fyO3S5dQ1MQ1<Q1=Q1:f0Q5RO3S5eQ1<Q1=Q5cf3g02J>S5fQ5WO1S5gO3Q1=Q12Q5]O1f1Q2iQ5]O1O3S5hO2S5iO2Q1oQ2SQ2SQ1<Q1<Q1[Q1\Q1]O1f0O2S5jQ1[f0Q5QO2O2S5kQ1<Q1=Q5cf4Q5fQ3eO1S5lO3S5mQ1=Q12Q5]O1f2g04j=S5nQ19Q5]g04jYS5oQ1GQ1BfyO2O1S5pg04>>S5qQ19f0f1O3S5rO4O3O2O2i2N1kpB012NO2O2O2Q1<Q1=Q5cf3g02LSS5sQ5Uf9Q5\O2O1O3Q1<Q5dQ5hO2S5tO2O2pB0120Q3XQ5cQ5sQ5\O1S5uQ5cQ3EQ1<Q5dQ1MQ1<Q1=Q1:Q5RQ5RO3S5vQ5iO2Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q5SO2O2S5wQ1<Q5mQ1=Q12Q5]O1f2Q5nQ19Q5]Q5pQ5qQ19f0Q5RO3S5xO4O3S5yO2O2pB012NO2O2O2Q1<Q1=Q5cf3f0O3Q5tO2O2i2O1rpB012OS5zQ3XQ5cQ5\Q5zg00OOS5{Q1<Q1=Q10f1fxO3S5|Q1MQ1<Q5vQ1<Q1=Q5cf2Q5\O3S5}Q1=Q12Q5]O1f0Q2iQ5]O1O3S5~O2O2Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf3Q5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q5[O6S60O3Q1=Q12Q5]O1f1Q5nQ19Q5]Q5oQ1GQ1BfxO2O1S61Q5xO4O3S62O2O2pB012NO2O2O2S63Q1<Q1=Q5cf3Q5\O3S64Q5tO2pB1000Q1<Q5}Q1<Q5|Q5~O2S65O2S66Q1<Q5dQ1MQ1<Q5vQ1<Q64Q5hO2O2Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf4Q60O3Q5yO2O2pB012NO2O2S67O2pB1000Q63Q1<Q5dQ67Q1<Q1=Q5cf4Q5\O3S68Q1<Q1=Q10f3fzO3S69Q1=Q12Q5]O1f2Q2iQ5]O1O3S6:O2O2f0Q1=Q10f4f{O3Q3XQ10f|Q10Q1MQ1<Q5vQ1<Q1=Q5cf7Q5\O3Q1=Q12Q5]O1f5Q2iQ5]O1O3S6;O2O2S6<Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf8Q60O3Q1=Q12Q5]O1f6Q5nQ19Q5]Q5oQ1GQ1Bf}O2S6=O1S6>Q5xO4O3O2O2pB012NO2S6?O2Q1<Q1=Q5cf8Q5\O3S6@Q1<Q1=Q10f1f~O3Q1=Q12Q5]O1f6Q2iQ5]O1O3S6AO2O2pB1000i2P3mo'pB012PQ1MQ1<Q5vQ1<Q1=Q5cf6Q5\O3Q1=Q12Q5]O1f4Q2iQ5]O1O3S6BO2O2Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf7Q60O3Q1=Q12Q5]O1f5Q5nQ19Q5]Q5oQ1GQ1Bf|O2S6CO1Q5xO4O3O2O2pB012NO2O2Q1MQ6<Q6?Q1<Q6@Q1<Q1=Q10f~f~O3Q6AO2O2f0Q1<Q5vQ1<Q6@Q6AO2O2Q1<Q5vQ1<Q1=Q5cf9Q5\O3Q1=Q12Q5]O1f7Q2iQ5]O1O3S6DO2Q1<Q1=Q5cf:Q5\O3Q1<Q1=Q10p+01Ap+01AO3Q1=Q12Q5]O1f8Q2iQ5]O1O3S6EO2O2S6Ff0Q5vQ1<Q1=Q5cf<Q5\O3Q1=Q12Q5]O1f:Q2iQ5]O1O3S6GO2Q1<Q1=Q5cf=Q5\O3Q1=Q12Q5]O1f;Q2iQ5]O1O3Q1<Q1=Q5cf>Q5\O3Q1<Q1=Q10p+01Ep+01EO3Q1=Q12Q5]O1f<Q2iQ5]O1O3O2O2S6Hf0Q1=Q5cf?Q5\O3Q3XQ5cQ5\Q5cQ1=Q12Q5]O1f?Q2iQ5]O1O3Q1<Q1=Q5cf1Q5\O3S6IQ1<Q1=Q10p+01Ip+01IO3S6JQ1=Q12Q5]O1f@Q2iQ5]O1O3O2O2pB1000i2Q3rsppB012QQ1=Q12Q5]O1f>Q2iQ5]O1O3Q3XQ12Q5]O1Q2iQ5]O1Q12Q5]O1Q1<Q1=Q5cQ5\Q5\O3S6KQ1<Q6JQ5~O2O2i2R3evspB012RQ5{Q6KQ1<Q1=Q10p+01Hp+01HO3S6LQ1=Q12Q5]O1Q2iQ5]O1Q2iQ5]O1O3S6MO2Q2UQ5cQ5\O2S6NQ5{Q6LQ6MQ2UQ10p+01HO2Q2UQ12Q5]O1Q2iQ5]O1O2S6OO4O4f?f0O6i2S1HpB012Sf@f0O6pB012Sf1f0O2n2101000010121000000pB012Si2T2_HpB012Tf1f0O2n2011000010121000000pB012Sf0O1Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf9Q60O3Q1=Q12Q5]O1f7Q5nQ19Q5]Q5oQ1GQ1Bf~O2O1S6PQ5xO4O3S6QO2O2pB012NO2Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf:Q60O3Q1=Q12Q5]O1f8Q5nQ19Q5]Q5oQ1GQ1Bp+01@O2O1S6RQ5xO4O3O2O2pB012NQ6Ff0Q2SQ1<Q5wQ1<Q1=Q5cf<Q60O3Q1=Q12Q5]O1f:Q5nQ19Q5]Q5oQ1GQ1Bp+01BO2O1S6SQ5xO4S6TO3O2O2Q1<Q1<Q1[Q1\Q1]O1f1O2S6UQ1[f1Q5SO2O2Q1<Q1=Q5cf=Q5VQ1GQ1BQ1Wf1O1O2S6VQ5XQ5YQ5YQ2iQ5ZO1Q5[O6O3Q1=Q12Q5]O1f;Q5nQ19Q5]Q5oQ1GQ1Bp+01CO2O1S6WQ5qQ19f1Q5RO3O4O3O2Q6Hf0Q1<Q1[Q1\Q1]O1f3O2S6XQ1[f3Q5SO2O2Q1<Q1=Q5cf@Q5VQ1GQ1BQ1Wf4O1O2S6YQ5XQ5YQ5YQ2iQ5ZO1Q5[O6O3Q1=Q12Q5]O1f>Q5nQ19Q5]Q5oQ1GQ1Bp+01FO2O1S6ZQ5qQ19f4Q5RO3O4O3O2Q2HQ1<Q1[Q1\Q1]O1f5O2S6[Q1[f5Q1]O2S6\O2Q1<Q1aQ1HQ16O1Q1Wf5O1O2S6]Q1aQ1Wf5O1Q2[O2S6^O2S6_Q2QQ6[Q6\Q6]Q6^Q2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2Vf5Q1Wf5O1Q2UQ11Q1Wf5O1O2S6`O<Q2RQ2SQ11Q1[Q1WQ1aQ2Tf5Q1Wf5O1Q6`Q1]Q2[Q5bO<O6f1O4Q6_Q2HQ1=Q2SQ1XQ1qfbO2S6aQ1XQ1:p+01GO2S6bO3Q1=Q11Q1WQ6aO1S6cQ1WQ6bO1S6dO3S6eQ2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q3kQ6aQ6cQ2UQ11Q6cO2Q6bQ6dQ2UQ11Q6dO2O<fUO4Q6eQ2HQ1<Q1[Q1\Q1]O1Q1XQ1:p+01HO2S6fO2S6gQ1[Q6fQ1`O2S6hO2Q1<Q1aQ1HQ16O1Q1WQ6fO1S6iO2S6jQ1aQ6iQ2NO2S6kO2S6lQ2QQ6gQ6hQ6jQ6kQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ6fQ6iQ2UQ11Q6iO2S6mO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ6fQ6iQ6mQ1`Q2NQ2XO<O6fsO4Q6lQ2YQ1XQ19Q1bQ19p+01IO2S6nO2S6oO1Q1aQ2[Q1WQ6oO1O2Q2Yf9O1Q1aQ2[Q1Wf9O1O2Q2YQ5SO1Q1aQ2[Q5TO2Q2YQ1XQ1:p+01LO2S6pO1Q1aQ2[Q1WQ6pO1O2Q2YQ1XQ1qfhO2S6qO1Q1aQ2[Q1WQ6qO1O2p-0Q11Q2iQ2jO1Q12Q2jO1Q4WQ11Q4WQ11Q4XQ11O1f1Q2lO4f1Q4XQ11O1O4Q2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4MQ2oQ11O1Q2pQ2qQ2qQ2rQ2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q47Q2wQ2uQ11Q1UO2S6rO4Q2zO7Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q6rQ2wQ4NO4Q2zO7O7Q1~Q2qO1Q4ZQ2oQ11O1Q2pQ2qQ2qQ2rf3O6O8Q30Q33pB2124pB2125pB2126pB0127pB012Hp-0Q11Q1<Q1aQ1HQ16O1f0O2Q1af0Q2[O2O2f2pB1000pB1127pB112Hf0Q1<Q1=Q5cfJQ5\O3Q1<Q1=Q10p+01Qp+01QO3Q1=Q12Q5]O1fHQ2iQ5]O1O3O2O2Q1Wf>O1f8O3pB2128i2U5cstr3pB212Ui2V5cstr2pB212VpB212DpB212;pB212<pB212=pB212Ei2W3Hk0pB212WpB012Ti2X2HkpB012Xf1f0O2n2011000010121000000pB012SpB012Nf1f0O2n201100001012112C000pB012Sf0O1n211100001021100011000pB012Sf5f0O6pB012Sf1f0O2n2011000010121000000pB012SQ66Q1<Q64Q5tQ1<Q69Q1MQ1<Q5vQ1<Q68Q6:O2O2Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf5Q60O3Q1=Q12Q5]O1f3Q5nQ19Q5]Q5oQ1GQ1BfzO2O1Q5xO4O3O2O2pB012NO2O2O2f0Q1=Q5cf5Q5\O3Q3XQ5cQ5\Q5cQ1<Q1=Q10f6f}O3S6sQ6;O2Q1<Q1=Q10f7f~O3S6tQ1MQ1<Q5vQ1<Q6IQ6AO2O2Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf2Q60O3Q6QO2O2pB012NO2O2O2pB1000pB012QQ1<Q1=Q10f5f|O3Q6BO2Q1<Q6sQ6;Q1<Q6tQ1MQ1<Q5vQ1<Q6KQ6AO2O2Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cQ5\Q60O3S6uQ6QO2O2pB012NO2O2O2f0Q1=Q10f8p+01@O3Q3XQ10p+01AQ10Q1=Q12Q5]O1f9Q2iQ5]O1O3Q1<Q1=Q10f1p+01CO3Q1MQ1<Q5vQ1<Q6KQ6GO2O2Q1oQ2SQ2SQ1<Q5wQ1<Q6uQ1=Q12Q5]O1f;Q5nQ19Q5]Q6WQ5xO4S6vO3O2O2pB012NO2O2O2pB1000pB012PQ6EQ3XQ12Q5]O1Q2iQ5]O1Q12Q5]O1Q1<Q1=Q10p+01Cp+01CO3Q1MQ1<Q5vQ1<Q6KQ5~O2O2Q1oQ2SQ2SQ1<Q5wQ1<Q6uQ1=Q12Q5]O1f1Q6vO3O2O2pB012NO2O2O2pB012RQ5{Q1=Q10p+01Bp+01BO3Q1MQ1<Q5vQ1<Q6KQ6MO2S6wO2S6xQ1oQ2SQ2SQ1<Q5wQ1<Q6uQ1=Q12Q5]O1Q2iQ5]O1Q6TO3O2O2pB012NO2S6yO2Q2UQ10p+01BO2g04kOQ6xQ6yQ5{Q5vQ6wQ2UQ1:Q5RO2Q5{Q6KQ6MQ6NQ6OO4O4O3O4f9f0O6pB012Sf9f0O6pB012Sf1f0O2n2001000010121000000pB012Sf6f0O6pB012Sf1f0O2n2101000010121000000pB012SO4Q3EQ1<Q5|Q1MQ1<Q5vQ1<Q1=Q5cf2Q5gO3Q5~O2S6zO2Q1oQ2SQ2SQ1<Q5wQ1<Q1=Q5cf3Q5lO3S6{Q62O2O2pB012NO2O2O2Q66O2eQ5ug02NLQ5WQ5XQ5YO3O6Q5sQ5Uf8Q5\O2O1S6|g03SRf8Q5\O2O6f>f5O6Q3EQ1<Q5|Q1MQ1<Q1=Q1:Q1bQ19fvO2Q5RO3Q6zO2Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19Q1bQ19fwO2S6}O2O2O2Q1<Q6{Q1=Q12Q5]O1f1Q5nQ19Q5]Q61Q5qQ19f0Q6}O3O4O3O2O2pB012NO2O2O2Q1<Q1=Q5cf2Q6|O3Q65O2S6~O2eQ3Eg02P4S70Q1;fwfvO2fxf2f1f0O5Q6~O2epB012RpB012PpB012QfHfIO=pB012KpB012LpB012MQ19Q1:Q1=Q1:f<Q4DQ19f1f0O3O3Q1=Q11Q5MfQO1Q1WQ1XQ19Q4DQ19f2f1O3O2O1O3Q1=Q5NQ5OQ4kf?O1fRO2Q1FQ1:Q4DQ19f3f2O3O2O3Q3XQ1:Q4DQ19f4f3O3Q1:Q1=Q5NQ5OQ4kfAO1fTO2Q1FQ1:f0O2O3i2Y1lpB012Yf0f?f2O6Q1=Q5NQ5OQ4kf@O1fSO2Q1FQ1:f?O2O3Q3XQ1:Q4DQ19f5f4O3Q1:Q1=Q11Q5MfUO1Q1wO3pB012Yf2f@f3O6Q1=Q11Q5MfTO1Q1WQ1XQ19f@O2O1O3Q3XQ1:Q4DQ19f6f5O3S71Q1:Q1aQ1HQ16O1Q1wO2pB0120Q4tQ1aQ1HQ16O1Q1WQ1\Q1XQ19f5O2S72O1S73O1S74O2Q1aQ1HQ16O1Q1gQ1WQ72O1S75Q1HQ16O1O2S76O2Q2RQ11Q11Q1aQ11f0pB012CQ1aQ11Q11g01=7Q1af1f0O2O1pB012BpB012CQ1HQ16O1Q1HQ16O1Q2VQ74Q76g01=US77Q2SQ11Q11Q11Q1WQ1WQ11f0pB012CQ11f0pB012CQ2SQ2UQ11Q1Wf0O1O2pB012CQ73Q76Q77Q2SQ2SQ11Q11Q1\Q1WQ1WQ11Q1gf0Q1HQ16O1O2pB012Cg01EfQ72Q75Q2UQ11Q75O2O<O<O<Q2HQ1=Q2SQ1XQ1qfUO2S78Q1XQ1:fyO2S79O3Q1=Q11Q1WQ78O1S7:Q1WQ79O1S7;O3S7<Q2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q3kQ78Q7:Q2UQ11Q7:O2Q79Q7;Q2UQ11Q7;O2O<fHO4Q7<Q2HQ1<Q1[Q1\Q1]O1Q1XQ1:fzO2S7=O2S7>Q1[Q7=Q1`O2S7?O2Q1<Q1aQ1HQ16O1Q1WQ7=O1S7@O2S7AQ1aQ7@Q2NO2S7BO2S7CQ2QQ7>Q7?Q7AQ7BQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ7=Q7@Q2UQ11Q7@O2S7DO<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ7=Q7@Q7DQ1`Q2NQ2XO<O6ffO4Q7CQ2YQ1XQ19Q1bQ19f{O2O2S7EO1Q1aQ2[Q1WQ7EO1O2Q2YQ1XQ19fDO2S7FO1Q1aQ2[Q1WQ7FO1O2Q2YQ1XQ1:f}O2S7GO1Q1aQ2[Q1WQ7GO1O2Q2YQ1XQ1qfZO2S7HO1Q1aQ2[Q1WQ7HO1O2Q2YQ1XQ19f;O2S7IO1Q1aQ2[Q1WQ7IO1O2Q11Q2iQ2jO1Q12Q2jO1Q2lQ2mQ11O1Q2nQ2oQ11O1Q2pQ2qQ2qQ2rQ4OQ1~Q2qO1Q2sQ2oQ11O1Q2pQ2qQ2qQ2rQ2tQ11Q47Q2wQ5DQ11Q2vQ47O3O4Q2zO7O8Q30Q33pB2124pB2125pB2126pB0127Q11Q4`Q1aQ1HQ16O1Q1gf1Q1HQ16O1O2O2pB1000pB1127f0Q1WQ1XQ19f=O2O1f1O2pB2128pB212UpB212VpB212DpB212;pB212<pB212=pB212EO4Q1aQ1HQ16O1Q1WQ1XQ19Q71O2O1O2efAf4O6Q1aQ1HQ16O1Q1WQ1XQ19fAO2O1O2Q3CQ3DO1Q3EQ3FfDf}f0O3S7JQ3HQ6CQ1Of~Q4QO2Q1GQ1BQ1WQ1XQ1qfWO2S7KO1S7LO2S7MfDf}f0O6O2Q3Np-0Q3EQ3OQ3FfEf~f1O3Q3HQ6=Q1Op+01@Q1jO2Q1GQ1BQ1WQ1XQ1qfXO2O1O2fEf~f1O6f0Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19fEO2O2O2Q1=Q3CQ3DO1f2Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1g01A1S7NQ5Pf?g04kiS7OfYf0O2O3O6p+01@Q5nQ19Q5]Q6PQ5qQ19f0fEO3O4O4O3O2pB012NO2S7PQ7PQ3Wp-0Q7PO2O9pB012>fBf0O1g04lkQ6CQ1Of~Q1jO2Q7MfDf}f0Q6CfWfCfFfEg04nZf}fQO2f@Q3XQ11Q1WQ1XQ19fCO2O1S7QQ11Q1af0Q1cO2pB012AQ2HQ1=Q2SQ7KQ1XQ1:f{O2S7RO3Q1=Q11Q7LQ1WQ7RO1S7SO3S7TQ2RQ2SQ11Q1=Q2SO1Q1WQ1=Q11O1Q3kQ7KQ7LQ2UQ11Q7LO2Q7RQ7SQ2UQ11Q7SO2O<fJO4Q7TQ2HQ1<Q1[Q1\Q1]O1Q1XQ1:f|O2S7UO2S7VQ1[Q7UQ1`O2S7WO2Q1<Q1aQ1HQ16O1Q1WQ7UO1S7XO2S7YQ1aQ7XQ2NO2S7ZO2S7[Q2QQ7VQ7WQ7YQ7ZQ2RQ2SQ11Q1[Q1WQ1aQ2TQ1\Q1]O1Q1HQ16O1Q2VQ7UQ7XQ2UQ11Q7XO2S7\O<Q2RQ2SQ11Q1[Q1WQ1aQ2TQ7UQ7XQ7\Q1`Q2NQ2XO<O6fhO4Q7[Q2YQ1XQ19Q1bQ19f}O2O2S7]O1Q1aQ2[Q1WQ7]O1O2Q2YQ1XQ1:f~O2S7^O1Q1aQ2[Q1WQ7^O1O2Q2YQ1XQ1qf[O2S7_O1Q1aQ2[Q1WQ7_O1O2Q5IQ5Jf0Q1WQ1XQ19Q1bQ19p+01BO2O2O1fiO2pB2128pB212DpB212;pB212<pB212=pB212EQ1aQ7QQ1cO2eQ5MfWO1f2O6f3f1O@O2pB012FQ3CQ3DO1Q3EQ7JQ1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q7FO2O2Q1=Q3CQ3DO1f1Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5Pf>Q7OfXf0O2O3O6f~Q5nQ19Q5]Q6>Q5qQ19f0fDO3O4O4O3O2pB012NO2O2pB112Fg02N2S7`Q1CQ1CQ1<Q1=Q1DQ1Ep+01@O1Q1FQ1Cf0O2O3Q1<Q3DQ10Q12Q5]O1Q3FQ3Bp,4segsp+01Cf3O3p+01BQ5`Q3Df2f1f0O4S7aO3Q70Q1;p+01Bp+01AO2p+01CQ5sf3O1f2f1O5pB1000pB112RpB112Pi2Z3effpB112ZQ1<Q5cQ10Q12Q5]O1Q70Q1;p+01Ap+01@O2S7bp+01Bf2f1f0O5S7cQ1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1f4O3S7dQ3FQ3Bp,4segsp+01Ef5O3p+01DQ5`Q5cf0f3f2O4S7eO3O2pB012ZO2pB1000pB112RpB112PpB112QQ1<g01FJS7fQ3FQ3Bp,4segsp+01@f0O3f~g02RYS7gQ3DO1O3O1Q5cQ10Q12Q5]O1Q7cQ1<Q1=Q1DQ1}f2O1Q20O3Q1|f2O1O2S7hpB1000pB112RpB112PpB112QO2O2O2O2i2[2x8pB012[Q1KQ5{Q1=Q1DQ1Ef~O1Q1LO3Q1<Q3DQ10Q12Q5]O1Q3FQ3Bp,4segsp+01BQ1KO3p+01AQ7aO3S7iQ70Q7bp+01BQ5sf3O1f2f1O5pB1000pB112RpB112PpB112ZS7jQ1<Q5cQ10Q12Q5]O1Q70Q1;p+01@f~O2p+01Af2f1f0O5S7kQ1oQ5cQ5cQ1<Q7dQ3FQ3Bp,4segsp+01DQ1KO3p+01CQ7eO3O2pB012ZO2pB1000pB112RpB112PpB112QS7lQ1<Q7fQ3FQ3Bp,4segsf~Q1KO3f}Q7gQ3DO1O3S7mO1S7nQ5cQ10Q12Q5]O1Q7kQ7hpB1000pB112RpB112PpB112QS7oO2S7pO2S7qO2fwQ5{Q7jQ7qQ3DQ10Q12Q5]O1Q7iQ3CQ3DO1Q1<Q3FfIp+01Cf0O3Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19fJO2S7rO2O2S7sQ1=Q3CQ3DO1f2Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfDQ7Of^f0O2O3O6p+01EQ5nQ19Q5]Q5oQ1GQ1Bp+01DO2O1S7tQ5qQ19f0fJO3O4O4S7uO3O2pB012NO2pB1000S7vQ1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19fIO2O2O2S7wQ1=Q3CQ3DO1f1Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfCQ7Of]f0O2O3O6p+01DQ5nQ19Q5]Q6WQ5qQ19f0fIO3O4O4S7xO3O2pB012NO2Q3FfJp+01Df1O3S7ypB1000Q7yQ1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19fKO2O2O2Q1=Q3CQ3DO1f3Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfEQ7Of_f0O2O3O6p+01FQ5nQ19Q5]Q5oQ1GQ1Bp+01EO2O1Q5qQ19f0fKO3O4O4O3O2pB012NO2pB1000f5f0O1f1n2111000010120000000pB012FQ3CQ3DO1Q7vpB112Ff0Q5`Q3Df4f3f2O4f1O2Q1oQ2SQ2SQ1<Q7wQ1=Q3CQ3DO1Q5`Q3Df5f4f3O4Q7xO3O2pB012NO2Q1oQ2SQ2SQ1<Q7sQ1=Q3CQ3DO1Q5`Q3Df6f5f4O4Q7uO3O2pB012NQ70Q1;p+01Dp+01CO2p+01EQ5sf6O1f5f4O5f0Q2SQ1<Q1<Q5jQ1[f0Q1XQ19fLO2S7zO2O2Q1=Q3CQ3DO1Q5`Q3Df8f7f6O4Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfFQ7Of`f0O2O3O6p+01GQ5nQ19Q5]Q6ZQ5qQ19f0fLO3O4O4O3O2Q1<Q1<Q6UQ1[f1Q1XQ19fMO2O2O2Q1=Q3CQ3DO1Q5`Q3Df9f8f7O4Q5`Q3DQ5VQ6VQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfGQ7Ofaf1O2O3O6p+01HQ5nQ19Q5]Q5oQ1GQ1Bp+01GO2O1S7{Q5qQ19f1fMO3O4O4O3Q70Q1;p+01Hp+01GO2p+01IQ5sf:O1f9f8O5f0Q1<Q6XQ1[f3Q1XQ19fOO2O2O2Q1=Q3CQ3DO1Q5`Q3Df<f;f:O4Q5`Q3DQ5VQ6YQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfJQ7Ofdf4O2O3O6p+01KQ5nQ19Q5]Q5oQ1GQ1Bp+01JO2O1S7|Q5qQ19f4fPO3O4O4O3g02UBQ3Df=Q5VQ1GQ1BQ1Wf5O1O2S7}Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfKQ7Ofef5O2O3O6S7~f<p+01Lf;Q5nQ19Q5]Q5oQ1GQ1Bp+01KO2O1S80Q5qQ19f5fQO3O4S81f0O8Q1<Q1=Q3Df=Q7~O3Q1<Q1=Q10f<p+01LO3Q1=Q12Q5]O1f;Q81O3O2O2Q1<Q1=Q3Df>Q5VQ1GQ1BQ1Wf6O1O2Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfLQ7Offf6O2O3O6O3Q1<Q1=Q10f=p+01MO3Q1=Q12Q5]O1f<Q5nQ19Q5]Q5oQ1GQ1Bp+01LO2O1Q5qQ19f6fRO3O4O3O2Q70Q1;p+01Mp+01LO2p+01NQ5sf?O1f>f=O5f0Q1=Q3Df@Q5VQ1GQ1BQ1Wf8O1O2S82Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfNQ7Ofhf8O2O3O6O3Q3XQ3DQ5VQ1GQ1BQ1Wf9O1O2S83Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfOQ7Ofif9O2O3O6Q3DQ1<Q1=Q10fAp+01QO3S84Q1=Q12Q5]O1f@Q5nQ19Q5]Q5oQ1GQ1Bp+01PO2O1Q5qQ19f:fVO3O4O3S85O2Q70Q1;p+01Qp+01PO2S86p+01RQ5sf1O1fBfAO5pB1000pB012ZQ1<Q1=Q10f@p+01PO3Q1=Q12Q5]O1f?Q5nQ19Q5]Q5oQ1GQ1Bp+01OO2O1S87Q5qQ19f9fUO3O4O3O2Q1<Q84Q85Q70Q86p+01RQ5sQ5VQ1GQ1BQ1Wf;O1O2S88Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfQQ7Ofkf;O2O3O6O1fBfAO5f0Q1=Q10fCp+01SO3Q3XQ10p+01TQ10Q1=Q12Q5]O1fDQ5nQ19Q5]Q5oQ1GQ1Bp+01TO2O1S89Q5qQ19f>fZO3O4S8:O3Q70Q1;p+01Up+01TO2S8;p+01VQ5sQ5VQ1GQ1BQ1Wf?O1O2Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfUQ7Ofof?O2O3O6O1S8<f1fEO5pB1000pB012PQ1=Q12Q5]O1fCQ5nQ19Q5]Q5oQ1GQ1Bp+01SO2O1S8=Q5qQ19f=fYO3O4O3Q3XQ12Q5]O1Q8:Q12Q5]O1Q70Q8;p+01VQ8<p+01Vf0O5pB012RQ5{Q1=Q10p+01Up+01UO3S8>Q1MQ1<Q1=Q1:fZQ5RO3Q1<Q1=Q5cQ5sQ5VQ1GQ1BQ1Wf>O1O2S8?Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfTQ7Ofnf>O2O3O6O1S8@Q5gO3Q1=Q12Q5]O1Q8:Q2iQ5]O1O3O2S8AO2S8BQ1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19f[O2O2O2S8CQ1<Q1=Q5cQ8<Q5lO3S8DQ1=Q12Q5]O1Q5nQ19Q5]Q5oQ1GQ1Bp+01UO2O1S8EQ5qQ19f?f[O3O4S8FQ5nQ19Q5]Q8EQ5qQ19f0f[O3O4S8GO3O2O2pB012NS8HO2S8IO2Q2UQ10p+01UO2g050?Q8BQ8IQ7`Q2SQ8Hf>Q5{Q1<Q1[Q1\Q1]O1f>O2Q1[f>Q1XQ19fZO2S8JO2O2Q1<Q1=Q5cQ8@Q5fQ8?O1S8KO3S8LQ1=Q12Q5]O1Q8:Q8:O3S8MO2f:Q5{Q8LQ8MQ2UQ5cQ8KO2Q2UQ12Q5]O1Q8:O2O4O4O4O3O4Q1<Q8>Q1MQ1<Q1=Q1:Q1bQ19p+01SO2S8NQ5RO3Q8AO2Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19Q1bQ19p+01TO2S8OO2O2O2Q1<Q8DQ1=Q12Q5]O1Q8FQ5nQ19Q5]Q8EQ5qQ19f0Q8OO3O4O3O2O2pB012NO2O2O2eQ70Q1;p+01Tp+01SO2p+01UQ8@p+01UQ8:O5efDf0O6pB012SfDf0O6pB012Sf1f0O2n2001000010121000000pB012SfAf0O6pB012Sf1f0O2n2101000000121000000i2\2HspB212\pB012\pB012Xf1f0O2n2011000000121000000pB012SpB012Nf1f0O2n201100000012112C000pB212\pB212SpB012\pB012RpB012PpB012ZQ5{Q7lQ7pQ5cQ10Q12Q5]O1Q7kQ1<Q1=Q10f2p+01BO3S8PQ1bQ19p+01@O2Q1:Q1MQ1<Q5eQ1<Q1=Q5cf4Q5gO3Q6:O2O2Q1oQ2SQ2SQ1<Q5kQ1<Q1=Q5cf5Q5lO3Q1=Q12Q5]O1f3Q5nQ19Q5]Q6WQ5rO4O3O2O2pB012NO2O2pB2120S8QQ1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1f5O3Q3FQ3Bp,4segsp+01EQ1KO3p+01DQ5`Q5cf0f4f3O4O3O2pB012ZO2f0Q1=Q10f4p+01DO3S8RQ3XQ10p+01EQ10Q1bQ19p+01DO2S8SQ1:Q1MQ1<Q5eQ1<Q1=Q5cf8Q5gO3Q6AO2S8TO2Q1oQ2SQ2SQ1<Q5kQ1<Q1=Q5cf9Q5lO3S8UQ1=Q12Q5]O1f7Q5nQ19Q5]Q7{Q5rO4O3O2O2pB012NO2O2pB2120S8VQ1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1f9O3S8WQ3FQ3Bp,4segsp+01IQ1KO3S8Xp+01HQ5`Q5cf0f2f7O4O3O2pB012ZO2pB1000pB012PQ1bQ19p+01CO2Q1:Q1MQ1<Q5eQ1<Q1=Q5cf7Q5gO3Q6;O2S8YO2Q1oQ2SQ2SQ1<Q5kQ1<Q1=Q5cf8Q5lO3S8ZQ1=Q12Q5]O1f6Q5nQ19Q5]Q6ZQ5rO4O3O2O2pB012NO2O2pB2120S8[Q1MQ1<Q1=Q1:Q8SQ5RO3Q8YO2Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19Q1bQ19p+01EO2S8\O2O2O2Q1<Q8ZQ1=Q12Q5]O1f6Q5nQ19Q5]Q6ZQ5qQ19f0Q8\O3O4O3O2O2pB012NO2Q1oQ5cQ5cQ1<Q8WQ3FQ8Xp+01HQ5`Q5cf0p+01Hf7O4O3O2pB012ZO2f0Q1<Q1=Q1:Q8\Q5RO3Q8TO2Q1<Q1=Q1:Q1bQ19p+01FO2S8]Q5RO3Q1<Q1=Q5cf9Q5gO3Q6DO2Q1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1f;O3Q3FQ3Bp,4segsp+01KQ1KO3p+01JQ5`Q5cf0p+01Jf9O4O3O2pB012ZO2S8^f0Q1=Q1:Q1bQ19p+01HO2Q5RO3Q1<Q1=Q5cf<Q5gO3Q6GO2g01?;S8_Q1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1f>O3Q3FQ3Bp,4segsp+01NQ1KO3p+01MQ5`Q5cf0p+01Mf<O4O3O2pB012ZO2Q4qQ1:fQQ1:Q5epB0120f1Q4DQ19fFfEO3S8`fDO6Q1=Q1:Q8`Q5RO3Q4qQ1:Q4DQ19fGfFO3Q1:Q12Q19p-0f0g01>^S8aQ2fn10112Y00020020000000i2]1epB012]Q1SQ5Rf0O6Q8aQ8_Q8af0O2S8bpB212Si2^4HnilpB212^O2pB012TpB012^f1f0O2n2001000000121000000pB012Sf0O1Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19Q8]O2O2O2Q1<Q8UQ1=Q12Q5]O1f7Q5nQ19Q5]Q7{Q5qQ19f0Q8]O3O4O3O2O2pB012NO2Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19Q1bQ19p+01GO2S8cO2O2O2Q1<Q1=Q5cf:Q5lO3Q1=Q12Q5]O1f8Q5nQ19Q5]Q5oQ1GQ1Bp+01HO2O1S8dQ5qQ19f0Q8cO3O4O3O2O2pB012NQ8^f0Q2SQ1<Q1<Q5jQ1[f0Q6oO2O2Q1<Q1=Q5cf<Q5lO3Q1=Q12Q5]O1f:Q5nQ19Q5]Q7|Q5qQ19f0Q6nO3O4O3O2O2Q1<Q1<Q6UQ1[f1Q1XQ19Q1bQ19p+01JO2S8eO2O2O2Q1<Q1=Q5cf=Q5fQ6VO1O3Q1=Q12Q5]O1f;Q5nQ19Q5]Q80Q5qQ19f1Q8eO3O4O3O2Q1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1f?O3Q3FQ3Bp,4segsp+01OQ1KO3p+01NQ5`Q5cf0p+01Nf=O4O3O2pB012ZO2f0Q1<Q6XQ1[f3Q1XQ19Q1bQ19p+01LO2O2O2O2Q1<Q1=Q5cf@Q5fQ6YO1O3Q1=Q12Q5]O1f>Q5nQ19Q5]Q5oQ1GQ1Bp+01NO2O1Q5qQ19f4Q1bQ19p+01MO2O3O4O3O2Q1<Q1=Q5cfAQ5fQ7}O1O3Q1=Q12Q5]O1f?Q5nQ19Q5]Q87Q5qQ19f5Q1bQ19p+01NO2O3O4O3Q1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1fCO3Q3FQ3Bp,4segsp+01SQ1KO3p+01RQ5`Q5cf0p+01RfAO4O3O2pB012ZO2f0Q1=Q5cfCQ5fQ1GQ1BQ1Wf7O1O2O1O3Q3XQ5cQ5fQ82O1Q5cQ1=Q12Q5]O1fCQ5nQ19Q5]Q8=Q5qQ19f9Q1bQ19p+01RO2O3O4S8fO3Q1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1f2O3Q3FQ3Bp,4segsp+01WQ1KO3S8gp+01VQ5`Q5cf0p+01VfEO4O3O2pB012ZO2pB1000pB012QQ1=Q12Q5]O1fBQ5nQ19Q5]Q5oQ1GQ1Bp+01RO2O1Q5qQ19f8Q1bQ19p+01QO2O3O4O3Q3XQ12Q5]O1Q8fQ12Q5]O1Q1oQ5cQ5cQ1<Q1=Q5cQ5sf0O1Q5fQ88O1O3Q3FQ8gp+01VQ5`Q5cf0p+01Vf1O4O3O2pB012ZO2pB012RQ7`Q5cQ5cQ1<Q1=Q5cQ5sf0O1Q5fQ1GQ1BQ1Wf:O1O2S8hO1O3Q3FQ3Bp,4segsp+01VQ1KO3p+01UQ5`Q5cf0p+01UQ5nQ19Q5]Q89Q5qQ19f:Q8NO3O4S8iO4O3O2pB012ZQ5VQ83Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfSQ7Ofmf9O2O3O6S8jQ5{Q1=Q5cQ5sQ8jO1Q5fQ83O1S8kO3Q3FQ3Bp,4segsp+01UQ1KO3p+01TQ5`Q5cQ8jp+01TQ8fO4O3Q2UQ5cQ8kO2Q3CQ3DO1Q1<Q3Ff[p+01Uf0O3Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19f\O2O2O2Q1=Q3CQ3DO1f2Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfVQ7Ofpf0O2O3O6p+01WQ5nQ19Q5]Q5oQ1GQ1Bp+01VO2O1Q5qQ19f0f\O3O4O4O3O2pB012NO2S8lpB1000Q1oQ2SQ2SQ1<Q8CQ1=Q3CQ3DO1f1Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfUQ7Ofof0O2O3O6p+01VQ8GO4S8mO3O2pB012NO2Q3Ff\p+01Vf1O3pB1000S8nQ8lQ3Ff]p+01Wf2O3pB1000fGf0O1f0n2111000010120000000pB012FQ3CQ3DO1Q8npB112Ff0Q5`Q5cQ5VQ8hQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfTQ7Ofnf:O2O3O6S8op+01UQ8iO4S8pQ7`Q2SQ2SQ1<Q8CQ1=Q3CQ3DO1Q5`Q5cQ5VQ88Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfUQ7Ofof;O2O3O6p+01VQ5nQ19Q5]Q8EQ5qQ19f;Q8OO3O4O4Q8mO3O2pB012Nf:Q5{Q1<Q1[Q1\Q1]O1f:O2Q1[f:Q8JO2O2Q1=Q3CQ3DO1Q8pQ5`Q3DQ8op+01UQ5nQ19Q5]Q89Q5qQ19f:fZO3O4O4S8qO3f6Q2UQ3CQ3DO1Q8qO2O4O4O2pB212SO4O4fCf0O6pB012SfDf0O6pB012Sf1f0O2n2011000000121000000pB012SpB012Xf1f0O2n2011000000121000000pB012SpB012Nf1f0O2n201100000012112C000pB012Sf0O1n211100000021100011000pB012Sf5f0O6pB012Sf1f0O2n2011000000121000000pB012SpB012RpB012PpB012QQ5{Q7nQ7oQ7mQ3CQ3DO1Q1<Q3FfFp+01@f0O3Q1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19fGO2O2O2S8rQ1=Q3CQ3DO1f2Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfAQ7Of[f0O2O3O6p+01BQ5nQ19Q5]Q5oQ1GQ1Bp+01AO2O1Q5qQ19f0fGO3O4O4S8sO3O2pB012NO2pB1000S8tQ1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19fFO2O2O2S8uQ1=Q3CQ3DO1f1Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5Pf@Q7OfZf0O2O3O6p+01AQ5nQ19Q5]Q6RQ5qQ19f0fFO3O4O4S8vO3O2pB012NO2Q3FfGp+01Af1O3S8wpB1000Q8wQ1oQ2SQ2SQ1<Q1<Q5jQ1[f0Q1XQ19fHO2O2O2Q1=Q3CQ3DO1f3Q5`Q3DQ5VQ3eQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfBQ7Of\f0O2O3O6p+01CQ5nQ19Q5]Q6SQ5qQ19f0fHO3O4O4O3O2pB012NO2pB1000f2f0O1f1n2111000010120000000pB012FQ3CQ3DO1Q8tpB112Ff0Q7gQ3DO1f1O2Q1oQ2SQ2SQ1<Q8uQ1=Q3CQ3DO1Q7gQ3DO1Q8vO3O2pB012NO2Q1oQ2SQ2SQ1<Q8rQ1=Q3CQ3DO1Q7gQ3DO1Q8sO3O2pB012NQ8af0Q2SQ1<Q7wQ1=Q3CQ3DO1Q7gQ3DO1Q7xO3O2Q1<Q1<Q6UQ1[f1Q7rO2O2Q1=Q3CQ3DO1Q7gQ3DO1Q5`Q3DQ5VQ6VQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfDQ7Of^f1O2O3O6p+01EQ5nQ19Q5]Q7tQ5qQ19f1fJO3O4O4O3Q8af0Q1<Q6XQ1[f3Q7zO2O2Q1=Q3CQ3DO1Q7gQ3DO1Q5`Q3DQ5VQ6YQ5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfGQ7Ofaf4O2O3O6p+01HQ5nQ19Q5]Q7{Q5qQ19f4fMO3O4O4O3Q4qQ3CQ3DO1Q7gQ3DO1Q3CQ3DO1Q3CQ3Dp-0f0Q8aQ2fi2_1mn10112F00023012C12_12R00pB012]Q1SQ5`Q3DQ5VQ7}Q5XQ5YQ5YQ2iQ5ZO1Q7NQ5PfHQ7Ofbf5O2O3O6p+01IQ5nQ19Q5]Q8dQ5qQ19f5fNO3O4O4f0O6Q8aQ8bpB212SpB012\pB012Tf1f0O2n2011000000121000000pB012SpB012Nf1f0O2n201100000012112C000pB212\pB212SpB012\Q7neQ5cQ10Q12Q5]O1Q7kQ1<Q8PQ8QQ1<Q1=Q1DQ1}f3O1Q20O3Q1|f3O1O2f0Q8RQ3XQ10p+01EQ10Q8VQ1<Q1=Q1DQ1}f1O1Q20O3Q1|f1O1O2pB1000pB012PQ8[Q5{Q1=Q1DQ1}p+01FO1Q20O3Q1|p+01FO1fXfYO4pB012Tf5f0O6pB012Sf1f0O2n2011000000121000000pB012SpB012RpB012PpB012QO4O4O4O4O4i2`5HcharpB212`i2a4Hbs1pB212apB212LpB212KpB012KpB012LpB012Mi2b3bs'pB012bi2c2b0pB012cf1f0O2n10112Y0102012112?12Yf0f4f3O3pB212MpB212Yi2d2CApB212dpB212KpB212Li2e4HimppB212ei2f6Hcnt32pB212fi2g3HsppB212gpB2120i2h1ipB212hi2i2HwpB012ii2j4HfdlpB012jf1f0O2n2001000000121000000i2k1apB212ki2l4HleqpB212li2m5HlenTpB012mi2n3HokpB012nf1f0O2n2011000000121000000pB212ki2o2HhpB012oi2p5HminvpB012pi2q5HbufspB012qi2r4HiovpB012rf1f0O2n2011000000121000000pB012SpB0122f1f0O2n201100000012112C000pB012Si2s6HiotoppB012sf1f0O2n2111000000121000000pB012Si2t4HrompB012tf1f0O2n2011000000121000000pB012Si2u4HtotpB012uf1f0O2n2011000000121000000pB012Si2v4HcntpB012vf1f0O2n2111000000121000000pB012Si2w3Ha2pB012wf1f0O2n2111000000121000000pB012Si2x3Ha0pB012xf1f0O2n2011000000121000000pB012Si2y3HfdpB012yf1f0O2n2011000000121000000pB012Si2z4HsvcpB012zf1f0O2n2111000000121000000pB012Si2{4bufspB012{i2|2fdpB012|i2}2mopB012}i2~2mspB012~o").
Qed.

End PerNode3.

Section PerNode4.
Variable segs : list Segment.

Definition vm_only (m m' : Model) : Prop :=
  m_fds m' = m_fds m /\ m_fs m' = m_fs m /\ m_halted m' = m_halted m /\
  m_tid m' = m_tid m /\ m_stdin m' = m_stdin m /\ (m_vm_lazy m = [] -> m_vm_lazy m' = [])
  /\ (m_vm_materialized m = [] -> m_vm_materialized m' = [])
  /\ alloc_top (m_vmmaps m') = alloc_top (m_vmmaps m)
  /\ m_channel_reader m' = m_channel_reader m
  /\ m_kernel m' = m_kernel m /\ vm_mmap_base (m_vmmaps m') = vm_mmap_base (m_vmmaps m).

Lemma vm_only_refl : forall m, vm_only m m.
Proof. intros m. repeat split; auto. Qed.

Lemma vm_only_trans : forall a b c, vm_only a b -> vm_only b c -> vm_only a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  unfold vm_only. rewrite B1, B2, B3, B4, B5, B8, B9, B10, B11. repeat split; auto.
Qed.

Lemma vm_only_alloc_top : forall m m', vm_only m m' -> alloc_top (m_vmmaps m') = alloc_top (m_vmmaps m).
Proof. intros m m' H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))). Qed.

Lemma vm_only_vdso : forall m m', vm_only m m' ->
  m_kernel m' = m_kernel m /\ vdso_top (m_vmmaps m') = vdso_top (m_vmmaps m).
Proof.
  intros m m' (_ & _ & _ & _ & _ & _ & _ & HA & _ & HK & HB). split; [exact HK|].
  unfold vdso_top, mmap_top. rewrite HA, HB. reflexivity.
Qed.

Lemma vm_only_with_vmmaps : forall h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) -> vm_only m (with_vmmaps h m).
Proof. intros h m H Hb. repeat split; auto. unfold alloc_top. rewrite m_vmmaps_with_vmmaps, H. reflexivity. Qed.

Lemma vm_only_vm_forget_range : forall lo hi m, vm_only m (vm_forget_range lo hi m).
Proof.
  intros lo hi m. unfold vm_only, vm_forget_range, with_vm_backing.
  cbn [m_fds m_fs m_halted m_tid m_stdin m_vm_lazy m_vm_materialized m_fd m_fsys m_proc m_io m_vm fdst_table vmst_lazy vmst_materialized].
  repeat split; try reflexivity.
  - intros H. change (vmst_lazy (m_vm m)) with (m_vm_lazy m). rewrite H. reflexivity.
  - intros H. change (vmst_materialized (m_vm m)) with (m_vm_materialized m). rewrite H. reflexivity.
Qed.

Lemma vm_only_forget_vm_ranges : forall rs m, vm_only m (forget_vm_ranges rs m).
Proof.
  induction rs as [|[a n] rs IH]; intros m; cbn [forget_vm_ranges].
  - apply vm_only_refl.
  - eapply vm_only_trans; [apply vm_only_vm_forget_range| apply IH].
Qed.

Lemma vm_only_with_brk_next : forall m req r, vm_only m (with_brk_next m req r).
Proof.
  intros m req r. unfold with_brk_next. eapply vm_only_trans; [apply vm_only_with_vmmaps| apply vm_only_forget_vm_ranges]. all: reflexivity.
Qed.

Lemma vm_only_with_mmap_backing : forall flags a n m,
  mmap_noreserve_b flags = false -> vm_only m (with_mmap_backing flags a n m).
Proof. intros flags a n m H. unfold with_mmap_backing. rewrite H. apply vm_only_refl. Qed.

Lemma vm_only_with_mmap_replacement : forall flags a n m,
  mmap_noreserve_b flags = false -> vm_only m (with_mmap_replacement flags a n m).
Proof.
  intros flags a n m H. unfold with_mmap_replacement.
  eapply vm_only_trans; [apply vm_only_vm_forget_range| apply vm_only_with_mmap_backing; exact H].
Qed.

Lemma vm_only_with_mmap_destroyed : forall a n h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m (with_mmap_destroyed a n h m).
Proof.
  intros a n h m H Hb. unfold with_mmap_destroyed.
  eapply vm_only_trans; [apply vm_only_with_vmmaps; [exact H| exact Hb]| apply vm_only_vm_forget_range].
Qed.

Lemma vm_only_mprotect_model_next : forall m a n, vm_only m (mprotect_model_next m a n).
Proof. intros m a n. unfold mprotect_model_next. apply vm_only_with_vmmaps; reflexivity. Qed.

Lemma minv_vm_only : forall mo mo', vm_only mo mo' -> minv mo -> minv mo'.
Proof.
  intros mo mo' (Hf & Hs & _ & Ht & _ & Hl & Hm & _ & Hrd & _ & _)
    (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd).
  unfold minv. rewrite Hf, Hs, Ht, Hrd.
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|]. split; [exact MF|].
  split; [exact MW|]. split; [exact MA|]. split; [exact MR|]. split; [exact MT|]. split; [exact MS|]. split; [exact MP|]. split; [exact MN|]. split; [exact MU| split; [exact (Hl ML)| split; [exact (Hm MM)|
    split; [exact MSt| split; [exact MEv| split; [exact MDg| split; [exact MAn| exact MRd]]]]]]].
Qed.

Ltac crush_check H :=
  repeat (cbv zeta beta iota in H;
          lazymatch type of H with
          | CheckReject = _ => discriminate H
          | CheckUnmodeled = _ => discriminate H
          | CheckOk _ _ = CheckOk _ _ => fail
          | check_ret_only _ _ _ _ = CheckOk _ _ => apply check_ret_only_ok_iff in H as (? & ? & ?); subst
          | (match ?x with _ => _ end) = _ => destruct x eqn:?
          end);
  try (lazymatch goal with G : CheckOk _ _ = CheckOk _ _ |- _ => injection G as <- <- end).

Lemma vmo_with_vmmaps : forall m0 h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m0 m -> vm_only m0 (with_vmmaps h m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_vmmaps; assumption]. Qed.
Lemma vmo_vm_forget_range : forall m0 lo hi m, vm_only m0 m -> vm_only m0 (vm_forget_range lo hi m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_vm_forget_range]. Qed.
Lemma vmo_forget_vm_ranges : forall m0 rs m, vm_only m0 m -> vm_only m0 (forget_vm_ranges rs m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_forget_vm_ranges]. Qed.
Lemma vmo_with_brk_next : forall m0 m req r, vm_only m0 m -> vm_only m0 (with_brk_next m req r).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_brk_next]. Qed.
Lemma vmo_with_mmap_backing : forall m0 flags a n m,
  mmap_noreserve_b flags = false -> vm_only m0 m -> vm_only m0 (with_mmap_backing flags a n m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_backing; assumption]. Qed.
Lemma vmo_with_mmap_replacement : forall m0 flags a n m,
  mmap_noreserve_b flags = false -> vm_only m0 m -> vm_only m0 (with_mmap_replacement flags a n m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_replacement; assumption]. Qed.
Lemma vmo_with_mmap_destroyed : forall m0 a n h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m0 m -> vm_only m0 (with_mmap_destroyed a n h m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_destroyed; assumption]. Qed.
Lemma vmo_mprotect_model_next : forall m0 m a n, vm_only m0 m -> vm_only m0 (mprotect_model_next m a n).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_mprotect_model_next]. Qed.

Ltac vmo_sp :=
  cbv beta delta [mmap_fixed_destroyed_next mmap_fixed_noaccess_span_next mmap_fixed_rw_next
                  mmap_fixed_rw_span_next brk_model_next];
  cbn [vm_init_sp vm_mmap_base];
  first [ reflexivity
        | rewrite ?m_vmmaps_with_vmmaps; cbn [vm_init_sp vm_mmap_base]; reflexivity ].

Ltac vmo :=
  lazymatch goal with
  | |- vm_only ?m ?m => apply vm_only_refl
  | |- vm_only _ (with_vmmaps _ _) => apply vmo_with_vmmaps; [vmo_sp| vmo_sp| vmo]
  | |- vm_only _ (vm_forget_range _ _ _) => apply vmo_vm_forget_range; vmo
  | |- vm_only _ (forget_vm_ranges _ _) => apply vmo_forget_vm_ranges; vmo
  | |- vm_only _ (with_brk_next _ _ _) => apply vmo_with_brk_next; vmo
  | |- vm_only _ (with_mmap_backing _ _ _ _) => apply vmo_with_mmap_backing; [assumption| vmo]
  | |- vm_only _ (with_mmap_replacement _ _ _ _) => apply vmo_with_mmap_replacement; [assumption| vmo]
  | |- vm_only _ (with_mmap_destroyed _ _ _ _) => apply vmo_with_mmap_destroyed; [vmo_sp| vmo_sp| vmo]
  | |- vm_only _ (mprotect_model_next _ _ _) => apply vmo_mprotect_model_next; vmo
  | |- vm_only _ _ => apply vm_only_refl
  end.

Ltac vm_only_done := split; [ vmo | split; reflexivity ].

Lemma check_brk_shape : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros req eff m m' evs H. unfold check_brk in H. crush_check H; vm_only_done. Qed.

Lemma check_mmap_shape : forall addr len prot flags fd off eff m m' evs,
  mmap_noreserve_b flags = false ->
  check_mmap addr len prot flags fd off eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros Hnr H. unfold check_mmap, check_mmap_fixed_overflow in H. crush_check H; vm_only_done. Qed.

Lemma check_munmap_shape : forall addr len eff m m' evs,
  check_munmap addr len eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros H. unfold check_munmap in H. crush_check H; vm_only_done. Qed.

Lemma check_mprotect_shape : forall addr len prot eff m m' evs,
  check_mprotect addr len prot eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros H. unfold check_mprotect in H. crush_check H; vm_only_done. Qed.

End PerNode4.

Ltac dispatch L :=
  rewrite L by reflexivity;
  rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si, ?in_a3_si, ?in_a4_si, ?in_a5_si.

Ltac dispatch_pure L :=
  rewrite L by reflexivity; cbn [in_arg in_args nth pure_input].

Section PerNode5.
Variable segs : list Segment.

Ltac no_unm :=
  repeat first [ apply check_ret_only_no_unmodeled
               | discriminate
               | match goal with |- (match ?x with _ => _ end) <> _ => destruct x end
               | progress cbv zeta beta iota ].

Lemma munmap_safe_no_unmodeled : forall addr len eff m,
  munmap_safe_b addr len (m_vmmaps m) = true -> check_munmap addr len eff m <> CheckUnmodeled.
Proof.
  intros addr len eff m. unfold munmap_safe_b, check_munmap.
  destruct (negb _ || w_is0 len); [intros _; apply check_ret_only_no_unmodeled|]. cbv zeta.
  destruct (TASK_SIZE <? _); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (map_has _ _ _); [intros _; no_unm|]. cbn [orb]. intros ->. apply check_ret_only_no_unmodeled.
Qed.

Lemma mprotect_safe_no_unmodeled : forall addr len prot eff m,
  mprotect_safe_b addr len prot (m_vmmaps m) = true ->
  region_free (vdso_reserved (m_kernel m) (vdso_top (m_vmmaps m))) addr (Z_to_bv 64 (page_round_up_Z (bv_unsigned len))) = true ->
  check_mprotect addr len prot eff m <> CheckUnmodeled.
Proof.
  intros addr len prot eff m Hs Hv. revert Hs. unfold mprotect_safe_b, check_mprotect.
  destruct (mprotect_grows_conflict_b prot); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (w_is0 len); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (two_pow_64 <=? _); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (mprotect_modeled_b prot); [|discriminate]. cbn [negb]. cbv zeta.
  rewrite Hv. cbn [negb].
  destruct (map_contains (vm_noaccess _) _ _ && map_contains _ _ _); [intros _; no_unm|].
  cbn [orb]. intros ->. no_unm.
Qed.

Lemma mmap_safe_no_unmodeled : forall addr len prot flags fd off eff m,
  (mmap_modeled_b prot flags off = true \/ mmap_noaccess_b prot flags off = true ->
   place_declined_b (m_kernel m) (m_vmmaps m) addr (page_round_up_Z (bv_unsigned len)) = false) ->
  mmap_safe_b addr len prot flags fd off (m_vmmaps m) = true ->
  check_mmap addr len prot flags fd off eff m <> CheckUnmodeled.
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g002VS10g0039S11g003WS12Q12Q12Q12Q12Q12g004<O1O1O1S13O1O1O1O1S14O1S15Q15Q15Q15Q15Q15g02=HS16g021gg043JS17g00>;S18g00S8S19g050YS1:f5f4f2O3g00_eS1;O3Q18Q19g051\S1<f5f4f2O3Q1;O3O2Q18Q19g052`S1=g053eS1>f1O1g054\S1?f1O1f8g055SS1@g00BJS1AQ14f7O2O1O4g00_ES1BO3pB1000g056Qf5O1Q19Q19Q18Q19g057VS1Cg00T5S1Df0O1Q19Q19Q1Dg0584S1Ef5O1O1S1FQ1;Q19Q19Q1Dg059;S1Gf7O1O1S1HQ1BQ19Q19g04X<S1If9O1g05:;S1Jf7O1Q19Q19Q1:f8f7f5O3S1KQ1;Q19Q19Q1<f8f7f5O3S1LQ1;Q19Q19g05;AS1Mf8f7f5O3S1NQ19Q19g05<KS1Og05<hS1Pg00AmS1QQ1AQ14f:O2S1RQ1@Q1AQ14f9O2S1SO1S1TO2S1UO2S1VQ1;Q19Q19Q1DQ1OQ1Ug05=aS1WQ1?f3O1O1O2O1S1XQ1BQ19Q19Q1Dg00SXS1Yg04\fS1ZQ1Rg05>YS1[O2g00GTS1\O2O1S1]Q1;Q19Q19Q1Dg00ZXS1^Q1\Q1RO2O1S1_Q1Bg03c1S1`Q1`Q1Cg05?QS1ag05@KS1bQ1?f3O1O1S1cf:g00?2S1dQ14Q1TO2S1eO3S1fg05AES1gg05B@S1hQ1?f3O1O1S1if:Q1eO3O2S1jQ1ag01A1S1kg008[S1lQ15Q15O2S1mQ1cQ1iO3f:Q1eO3S1nO2Q1fO2n0100000020001n0100000020001n0100000020001n0100000020001Q1Bn0100000020100n0100000020001n0100000020001n0100000020001n0100000020001S1on0100000020001O2Q1;O3g01FJS1pQ18g05C6S1qQ19Q1qQ1DQ1Ef6O1O1S1rg05D@S1sf5g03HVS1tg05EJS1uO1f4g00Y=S1vg02;ZS1wO1O4S1xQ19Q1qQ1DQ1Gf8O1O1S1yg009;S1zg01PES1{Q1qg01R5S1|g01nVS1}f4O1g02leS1~f7O1O2g05F?S20Q1sf5Q1tg049\S21O1f4Q1vQ1wO1O4i201xi211fn10112000021012100Q19Q1qQ1If:O1Q19Q1qQ1Jf8O1Q1xQ20n0100000020000Q19Q1qQ1:f9f8f6O3S22Q19Q1qQ1=Q1>f4O1Q1?f4O1f;Q1@Q1RO1S23O4S24Q20Q16Q1qf5g0000S25Q1lQ15Q25Q10Q11Q13O1O1O1O2S26Q1qf4Q25Q1mQ1qf2Q25g02:bS27Q1qf1Q25Q1lQ15g00H2O2S28Q1qf0Q19Q1qg05GIS29g05HQS2:f5O2S2;Q25Q1mQ1qf3g05IQS2<f:Q1vQ1wO1O2S2=g05J[S2>i222zsi231pi241ln10112200020020123124S2?Q19Q1qQ1CQ1Cg05KeS2@Q1?f:O1g05LmS2AQ1>f:O1O1fAQ1@Q1AQ14f@O2S2BO1S2Cf5O5S2Dg05MbS2Ef>f:Q2CO3S2FO2g05NoS2Gf3g00NQS2HQ1mg00X]S2IQ15Q15f5Q1dQ14Q2CO2S2JO4S2KQ1vQ1mO1S2LO3S2MO2O2Q2<g05P5S2Nf>f5Q2Jg05Q;S2Og05R5S2PQ1bQ1?f:O1O1S2QQ2HQ1mQ2KQ1hQ1?f:O1O1S2RO3S2Sg05RlS2TQ1?f:O1O1S2Ug05SfS2VQ1?f:O1O1S2Wg05TaS2XQ1?f:O1O1S2Yg05UVS2ZQ1?f:O1O1S2[g05VMS2\Q1?f:O1O1S2]g05WHS2^Q1?f:O1O1S2_O8f:O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>i25;eff_copyinsn10112500020120123124Q2>i26:eff_copiesi272m0n10112600020120127124Q2>i28:eff_unmapsn10112800020120123124Q2>i29:eff_writesn10112900020120123124i2:3effi2;1rn0112:00016112;129122128126125n0100000020001Q19Q1qQ1<f9f8f6O3S2`Q19Q1qQ24Q20Q16Q1qf5Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q2=Q2>i2<2usn10112<00020020123124S2aQ19Q1qQ1CQ2DQ2Gf2Q2MO2O2Q2<Q2Nf>f5Q2JQ2OQ2PQ2QQ2SQ2HQ1mQ2KQ2UO3Q2WQ2YQ2[Q2]Q2_O8f:O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>i2=9eff_zerosn10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125n0100000020001Q19Q1qQ1Mf9f8f6O3S2bQ19Q1qQ1OQ1PQ1QQ1AQ14f;O2S2cQ23O2S2dO2S2eg05XAS2ff;Q23f5f4O4S2gQ19Q1qQ1DQ1OQ2dQ1WQ1?f4O1O1O2O1S2hQ20Q19Q1qQ1DQ1YQ1ZQ2cQ1[O2Q1\O2O1S2iQ1xQ19Q1qQ1DQ1^Q1\Q2cO2O1S2jQ20Q19Q1qQ1CQ1aQ1bQ1?f4O1O1S2kf;Q1dQ14Q23O2S2lO3S2mQ1gQ1hQ1?f4O1O1S2nf;Q2lO3O2S2oQ16Q1qf5Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q2=Q19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fCQ1dQ14Q1@Q1AQ14fBO2S2pO1S2qO2S2rO4S2sQ2LO3S2tO2Q2<g05YVS2ufCQ2rg05Z^S2vQ1?f<O1fCQ2rO3f<O4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S2wQ19Q1qQ1Cg01M^S2xQ14f5fAO3S2yQ2Gf2Q2HQ1mQ2IQ15Q15fAQ2JO4S2zQ2LO3S2{O2O2S2|Q2<g05[lS2}f>fAQ2JQ2OQ2PQ2QQ2RQ2HQ1mQ2zg05]6S2~Q2UQ1AQ14fAO2S30Q1QQ30Q1AQ14Q2JO2O2O3O3Q2WQ2YQ2[Q2]Q2_O8f:O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q19Q1qQ1aQ1kQ1mQ2kQ2nO3f;Q2lO3S31Q16Q1qf5Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q2aQ19Q1qQ2|Q2<Q2Nf>fAQ2JQ2OQ2PQ2QQ2HQ1mQ2zQ2RO3S32Q2HQ1mQ2zQ2UO3Q2WQ2YQ2[Q2]Q2_O8f:O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S33Q19Q1qQ2mQ16Q1qf5Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q2wQ19Q1qQ2|Q2<Q2}f>fAQ2JQ2Og05^2S34Q1?f:O1fAQ2JO3f:O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qg05_DS35f9f8f6O3Q19Q1qQ2eQ2gQ19Q1qQ2hQ20Q19Q1qQ2iQ1xQ19Q1qQ2jQ20Q19Q1qQ2oQ16Q1qf5Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q2wQ2>n10112200020120123124S36Q25Q1mQ1qf2Q19Q1qQ1CQ1CQ2yQ2Gf3Q2{O2O2S37g05`HS38f>f:fAQ2JO4O2Q2<Q2}f>fAQ2JQ2Og05aTS39Q1?f:O1fAQ2JO3f:O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ31Q16Q1qf5Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q2?Q19Q1qQ1CQ37Q2FO2Q2<Q2Nf>fAQ2JQ2OQ2PQ2QQ32Q2UQ2WQ2YQ2[Q2]Q2_O8f:O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S3:Q19Q1qQ2mQ16Q1qf5Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q36Q25Q1mQ1qf2Q19Q1qQ1CQ37g05b[S3;f>f:fAQ2JO4O2Q2<Q2}f>fAQ2JQ2Og05clS3<Q1?f:O1fAQ2JO3f:O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qg05e8S3=f9f8f6O3Q19Q1qQ2eQ2gQ19Q1qQ2hQ20Q19Q1qQ2iQ1xQ19Q1qQ2jQ20Q19Q1qQ31Q33Q16Q1qf5Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ1`Q2;Q2xQ14f5Q1tg05fFO1O3O2S3>Q2=Q2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S3?n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qg05g;S3@f9f8f6O3Q19Q1qQ2eQ2gQ19Q1qQ2hQ20Q19Q1qQ2iQ1xQ19Q1qQ2jQ20Q19Q1qQ31Q3:Q3?n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001S3An0100000020001Q20O3O1pB1000f0Q18Q19Q1CQ1DQ1;O1Q19Q19Q1DQ1Ef4O1O1Q1;Q19Q19Q1DQ1Gf6O1O1Q1BQ19Q19Q1If8O1Q1Jf6O1Q19Q19Q1:f7f6f4O3Q1;Q19Q19Q1<f7f6f4O3Q1;Q19Q19Q1Mf7f6f4O3Q19Q19Q1OQ1PQ1QQ1SQ1@Q1AQ14f8O2O1S3BO2S3CO2Q1;Q19Q19Q1DQ1OQ3CQ1WQ1?f2O1O1O2O1Q1BQ19Q19Q1DQ1YQ1ZQ1SQ1[O2Q1\O2O1Q1;Q19Q19Q1DQ1^Q1\Q1SO2O1Q1BQ1`Q1`Q1CQ1aQ1bQ1?f2O1O1S3Df9Q1dQ14Q3BO2S3EO3S3FQ1gQ1hQ1?f2O1O1S3Gf9Q3EO3O2Q1aQ1kQ1mQ3DQ3GO3f9Q3EO3O2Q3FO2n0100000020001n0100000020001n0100000020001n0100000020001Q1Bn0100000020100n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001S3HO2Q1;O3Q18Q1qQ19Q1qQ1FQ1sf4Q1tQ1uO1f3Q1vQ1wO1O4S3IQ19Q1qQ1HQ1zQ1{Q1qQ1|Q1}f3O1Q1~f6O1O2Q20Q1sf4Q1tQ21O1f3Q1vQ1wO1O4n10112000021012100Q19Q1qQ1If9O1Q19Q1qQ1Jf7O1Q3IQ20n0100000020000Q19Q1qQ1KQ19Q1qQ1=Q1>f3O1Q1?f3O1f:Q1TO4S3JQ20Q16Q1qf4Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q2<f9Q1vQ1wO1O2S3KQ2>n10112200020020123124S3LQ19Q1qQ1CQ1CQ2@Q1?f9O1Q2AQ1>f9O1O1f@Q1@Q1AQ14f?O2O1S3Mf5O5S3NQ2Ef=f9Q3MO3S3OO2Q2Gf3Q2HQ1mQ2IQ15Q15f5Q1dQ14Q3MO2S3PO4S3QQ2LO3S3RO2O2Q2<Q2Nf=f5Q3PQ2OQ2PQ1bQ1?f9O1O1S3SQ2HQ1mQ3QQ1hQ1?f9O1O1S3TO3S3UQ2TQ1?f9O1O1S3VQ2VQ1?f9O1O1S3WQ2XQ1?f9O1O1S3XQ2ZQ1?f9O1O1S3YQ2\Q1?f9O1O1S3ZQ2^Q1?f9O1O1S3[O8f9O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125n0100000020001Q19Q1qQ1LQ19Q1qQ3JQ20Q16Q1qf4Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q3KQ2>n10112<00020020123124S3\Q19Q1qQ1CQ3NQ2Gf2Q3RO2O2Q2<Q2Nf=f5Q3PQ2OQ2PQ3SQ3UQ2HQ1mQ3QQ3VO3Q3WQ3XQ3YQ3ZQ3[O8f9O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125n0100000020001Q19Q1qQ1NQ19Q1qQ1VQ2ff:Q1Tf4f3O4S3]Q19Q1qQ1XQ20Q19Q1qQ1]Q3IQ19Q1qQ1_Q20Q19Q1qQ1jQ16Q1qf4Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q3KQ19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fBQ1dQ14Q1@Q30O1S3^O2S3_O4S3`Q2LO3S3aO2Q2<Q2ufBQ3_Q2vQ1?f;O1fBQ3_O3f;O4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S3bQ19Q1qQ1CQ2xQ14f5f@O3S3cQ2Gf2Q2HQ1mQ2IQ15Q15f@Q3PO4S3dQ2LO3S3eO2O2S3fQ2<Q2}f=f@Q3PQ2OQ2PQ3SQ3TQ2HQ1mQ3dQ2~Q3VQ2BQ1QQ2BQ1AQ14Q3PO2O2O3O3Q3WQ3XQ3YQ3ZQ3[O8f9O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q19Q1qQ1nQ16Q1qf4Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q3\Q19Q1qQ3fQ2<Q2Nf=f@Q3PQ2OQ2PQ3SQ2HQ1mQ3dQ3TO3S3gQ2HQ1mQ3dQ3VO3Q3WQ3XQ3YQ3ZQ3[O8f9O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S3hQ19Q1qQ1fQ16Q1qf4Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q3bQ19Q1qQ3fQ2<Q2}f=f@Q3PQ2OQ34Q1?f9O1f@Q3PO3f9O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ35f8f7f5O3Q19Q1qQ1VQ3]Q19Q1qQ1XQ20Q19Q1qQ1]Q3IQ19Q1qQ1_Q20Q19Q1qQ1jQ16Q1qf4Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q3bQ2>n10112200020120123124S3iQ25Q1mQ1qf2Q19Q1qQ1CQ1CQ3cQ2Gf3Q3eO2O2S3jQ38f=f9f@Q3PO4O2Q2<Q2}f=f@Q3PQ2OQ39Q1?f9O1f@Q3PO3f9O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ1nQ16Q1qf4Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q3LQ19Q1qQ1CQ3jQ3OO2Q2<Q2Nf=f@Q3PQ2OQ2PQ3SQ3gQ3VQ3WQ3XQ3YQ3ZQ3[O8f9O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S3kQ19Q1qQ1fQ16Q1qf4Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q3iQ25Q1mQ1qf2Q19Q1qQ1CQ3jQ3;f=f9f@Q3PO4O2Q2<Q2}f=f@Q3PQ2OQ3<Q1?f9O1f@Q3PO3f9O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3=f8f7f5O3Q19Q1qQ1VQ3]Q19Q1qQ1XQ20Q19Q1qQ1]Q3IQ19Q1qQ1_Q20Q19Q1qQ1nQ3hQ16Q1qf4Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ3>Q3KQ2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S3ln0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3@f8f7f5O3Q19Q1qQ1VQ3]Q19Q1qQ1XQ20Q19Q1qQ1]Q3IQ19Q1qQ1_Q20Q19Q1qQ1nQ3kQ3ln0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001Q20O3S3mg01<[S3nQ19Q1CQ1DQ1;O1Q19Q19Q1rQ1;Q19Q19Q1yQ1BQ19Q19Q1If:O1Q1Jf8O1Q19Q19Q22Q1;Q19Q19Q2`Q1;Q19Q19Q2bQ19Q19Q2eQ1;Q19Q19Q2hQ1BQ19Q19Q2iQ1;Q19Q19Q2jQ1BQ1`Q1`Q2oQ31O2Q2mO2n0100000020001n0100000020001n0100000020001n0100000020001Q1Bn0100000020100n0100000020001n0100000020001n0100000020001S3on0100000020001S3pn0100000020001O2Q19Q19p-0f0g01>^S3qg018fS3ri2>1bn0112>00020000i2?1epB012?S3sg008?S3tQ1;f1O6Q3qg01?;Q3qf0O2S3ui2@2H1pB212@i2A2H0pB012AQ1pQ3mO1S3vei2B1HpB012BQ1Ef4O1Q19Q19Q18Q19Q19Q19Q1Df0O1Q1;Q3pn0100000020001Q1;O3Q1pQ18Q1qQ19Q1qQ1Df1O1Q1sf6Q1tQ1uO1f5Q1vQ1wO1O4S3wQ19Q1qQ1DQ1Gf9O1O1Q1zQ1{Q1qQ1|Q1}f5O1Q1~f8O1O2Q20Q1sf6Q1tQ21O1f5Q1vQ1wO1O4n10112000021012100S3xQ19Q1qQ1If;O1Q19Q1qQ1Jf9O1Q3wQ20n0100000020000Q19Q1qQ1:f:f9f7O3S3yQ19Q1qQ1=Q1>f5O1Q1?f5O1f<Q1@Q2cO1S3zO4S3{Q20Q16Q1qf6Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q2<f;Q1vQ1wO1O2S3|Q2>n10112200020020123124S3}Q19Q1qQ1CQ1CQ2@Q1?f;O1Q2AQ1>f;O1O1fBQ3^f5O5S3~Q2Ef?f;Q3^O3S40O2Q2Gf3Q2HQ1mQ2IQ15Q15f5Q3_O4S41Q2LO3S42O2O2Q2<Q2Nf?f5Q3_Q2OQ2PQ1bQ1?f;O1O1S43Q2HQ1mQ41Q1hQ1?f;O1O1S44O3S45Q2TQ1?f;O1O1S46Q2VQ1?f;O1O1S47Q2XQ1?f;O1O1S48Q2ZQ1?f;O1O1S49Q2\Q1?f;O1O1S4:Q2^Q1?f;O1O1S4;O8f;O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125n0100000020001Q19Q1qQ1<f:f9f7O3S4<Q19Q1qQ3{Q20Q16Q1qf6Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q3|Q2>n10112<00020020123124S4=Q19Q1qQ1CQ3~Q2Gf2Q42O2O2Q2<Q2Nf?f5Q3_Q2OQ2PQ43Q45Q2HQ1mQ41Q46O3Q47Q48Q49Q4:Q4;O8f;O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125n0100000020001Q19Q1qQ1Mf:f9f7O3S4>Q19Q1qQ1OQ1PQ1QQ1AQ14f<O2S4?Q3zO2S4@O2S4AQ2ff<Q3zf6f5O4S4BQ19Q1qQ1DQ1OQ4@Q1WQ1?f5O1O1O2O1S4CQ20Q19Q1qQ1DQ1YQ1ZQ4?Q1[O2Q1\O2O1S4DQ3wQ19Q1qQ1DQ1^Q1\Q4?O2O1S4EQ20Q19Q1qQ1CQ1aQ1bQ1?f5O1O1S4Ff<Q1dQ14Q3zO2S4GO3S4HQ1gQ1hQ1?f5O1O1S4If<Q4GO3O2S4JQ16Q1qf6Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q3|Q19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fDQ1dQ14Q1@Q1AQ14fCO2S4KO1S4LO2S4MO4S4NQ2LO3S4OO2Q2<Q2ufDQ4MQ2vQ1?f=O1fDQ4MO3f=O4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S4PQ19Q1qQ1CQ2xQ14f5fBO3S4QQ2Gf2Q3aO2O2S4RQ2<Q2}f?fBQ3_Q2OQ2PQ43Q44Q2HQ1mQ3`Q2~Q46Q2pQ1QQ2pQ1AQ14Q3_O2O2O3O3Q47Q48Q49Q4:Q4;O8f;O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q19Q1qQ1aQ1kQ1mQ4FQ4IO3f<Q4GO3S4SQ16Q1qf6Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q4=Q19Q1qQ4RQ2<Q2Nf?fBQ3_Q2OQ2PQ43Q2HQ1mQ3`Q44O3S4TQ2HQ1mQ3`Q46O3Q47Q48Q49Q4:Q4;O8f;O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S4UQ19Q1qQ4HQ16Q1qf6Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q4PQ19Q1qQ4RQ2<Q2}f?fBQ3_Q2OQ34Q1?f;O1fBQ3_O3f;O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ35f:f9f7O3Q19Q1qQ4AQ4BQ19Q1qQ4CQ20Q19Q1qQ4DQ3wQ19Q1qQ4EQ20Q19Q1qQ4JQ16Q1qf6Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q4PQ2>n10112200020120123124S4VQ25Q1mQ1qf2Q19Q1qQ1CQ1CQ4QQ2Gf3Q3aO2O2S4WQ38f?f;fBQ3_O4O2Q2<Q2}f?fBQ3_Q2OQ39Q1?f;O1fBQ3_O3f;O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ4SQ16Q1qf6Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q3}Q19Q1qQ1CQ4WQ40O2Q2<Q2Nf?fBQ3_Q2OQ2PQ43Q4TQ46Q47Q48Q49Q4:Q4;O8f;O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S4XQ19Q1qQ4HQ16Q1qf6Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q4VQ25Q1mQ1qf2Q19Q1qQ1CQ4WQ3;f?f;fBQ3_O4O2Q2<Q2}f?fBQ3_Q2OQ3<Q1?f;O1fBQ3_O3f;O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3=f:f9f7O3Q19Q1qQ4AQ4BQ19Q1qQ4CQ20Q19Q1qQ4DQ3wQ19Q1qQ4EQ20Q19Q1qQ4SQ4UQ16Q1qf6Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ3>Q3|Q2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S4Yn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3@f:f9f7O3Q19Q1qQ4AQ4BQ19Q1qQ4CQ20Q19Q1qQ4DQ3wQ19Q1qQ4EQ20Q19Q1qQ4SQ4XQ4Yn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001S4Zn0100000020001n0100000020001Q20O3O1pB1000f0Q1Gf7O1Q19Q19Q18Q19Q19Q19Q1Df0O1Q1BQ19Q19Q1If;O1Q1Jf9O1Q19Q19Q3yQ1;Q19Q19Q4<Q1;Q19Q19Q4>Q19Q19Q4AQ1;Q19Q19Q4CQ1BQ19Q19Q4DQ1;Q19Q19Q4EQ1BQ1`Q1`Q4JQ4SO2Q4HO2n0100000020001n0100000020001n0100000020001n0100000020001Q1Bn0100000020100n0100000020001n0100000020001n0100000020001n0100000020001Q1;O3Q1pQ18Q1qQ19Q1qQ1Df1O1Q1zQ1{Q1qQ1|Q1}f6O1Q1~f9O1O2Q20Q1sf7Q1tQ21O1f6Q1vQ1wO1O4n10112000021012100Q19Q1qQ1If<O1Q19Q1qQ1Jf:O1Q1sf7Q1tQ1uO1f6Q1vQ1wO1O4S4[Q20n0100000020000Q19Q1qQ1:f;f:f8O3S4\Q19Q1qQ1=Q1>f6O1Q1?f6O1f=Q1@Q4?O1S4]O4S4^Q20Q16Q1qf7Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q2<f<Q1vQ1wO1O2S4_Q2>n10112200020020123124S4`Q19Q1qQ1CQ1CQ2@Q1?f<O1Q2AQ1>f<O1O1fCQ2qf5O5S4aQ2Ef@f<Q2qO3S4bO2Q2Gf3Q2HQ1mQ2IQ15Q15f5Q2rO4S4cQ2LO3S4dO2O2Q2<Q2Nf@f5Q2rQ2OQ2PQ1bQ1?f<O1O1S4eQ2HQ1mQ4cQ1hQ1?f<O1O1S4fO3S4gQ2TQ1?f<O1O1S4hQ2VQ1?f<O1O1S4iQ2XQ1?f<O1O1S4jQ2ZQ1?f<O1O1S4kQ2\Q1?f<O1O1S4lQ2^Q1?f<O1O1S4mO8f<O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125n0100000020001Q19Q1qQ1<f;f:f8O3S4nQ19Q1qQ4^Q20Q16Q1qf7Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q4_Q2>n10112<00020020123124S4oQ19Q1qQ1CQ4aQ2Gf2Q4dO2O2Q2<Q2Nf@f5Q2rQ2OQ2PQ4eQ4gQ2HQ1mQ4cQ4hO3Q4iQ4jQ4kQ4lQ4mO8f<O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125n0100000020001Q19Q1qQ1Mf;f:f8O3S4pQ19Q1qQ1OQ1PQ1QQ1AQ14f=O2S4qQ4]O2S4rO2S4sQ2ff=Q4]f7f6O4S4tQ19Q1qQ1DQ1OQ4rQ1WQ1?f6O1O1O2O1S4uQ20Q19Q1qQ1DQ1YQ1ZQ4qQ1[O2Q1\O2O1S4vQ4[Q19Q1qQ1DQ1^Q1\Q4qO2O1S4wQ20Q19Q1qQ1CQ1aQ1bQ1?f6O1O1S4xf=Q1dQ14Q4]O2S4yO3S4zQ1gQ1hQ1?f6O1O1S4{f=Q4yO3O2S4|Q16Q1qf7Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q4_Q19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fEQ1dQ14Q1@Q1AQ14fDO2S4}O1S4~O2S50O4Q2LO3O2Q2<Q2ufEQ50Q2vQ1?f>O1fEQ50O3f>O4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S51Q19Q1qQ1CQ2xQ14f5fCO3S52Q2Gf2Q2tO2O2S53Q2<Q2}f@fCQ2rQ2OQ2PQ4eQ4fQ2HQ1mQ2sQ2~Q4hQ4KQ1QQ4KQ1AQ14Q2rO2O2O3O3Q4iQ4jQ4kQ4lQ4mO8f<O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q19Q1qQ1aQ1kQ1mQ4xQ4{O3f=Q4yO3S54Q16Q1qf7Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q4oQ19Q1qQ53Q2<Q2Nf@fCQ2rQ2OQ2PQ4eQ2HQ1mQ2sQ4fO3S55Q2HQ1mQ2sQ4hO3Q4iQ4jQ4kQ4lQ4mO8f<O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S56Q19Q1qQ4zQ16Q1qf7Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q51Q19Q1qQ53Q2<Q2}f@fCQ2rQ2OQ34Q1?f<O1fCQ2rO3f<O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ35f;f:f8O3Q19Q1qQ4sQ4tQ19Q1qQ4uQ20Q19Q1qQ4vQ4[Q19Q1qQ4wQ20Q19Q1qQ4|Q16Q1qf7Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q51Q2>n10112200020120123124S57Q25Q1mQ1qf2Q19Q1qQ1CQ1CQ52Q2Gf3Q2tO2O2S58Q38f@f<fCQ2rO4O2Q2<Q2}f@fCQ2rQ2OQ39Q1?f<O1fCQ2rO3f<O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ54Q16Q1qf7Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q4`Q19Q1qQ1CQ58Q4bO2Q2<Q2Nf@fCQ2rQ2OQ2PQ4eQ55Q4hQ4iQ4jQ4kQ4lQ4mO8f<O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S59Q19Q1qQ4zQ16Q1qf7Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q57Q25Q1mQ1qf2Q19Q1qQ1CQ58Q3;f@f<fCQ2rO4O2Q2<Q2}f@fCQ2rQ2OQ3<Q1?f<O1fCQ2rO3f<O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3=f;f:f8O3Q19Q1qQ4sQ4tQ19Q1qQ4uQ20Q19Q1qQ4vQ4[Q19Q1qQ4wQ20Q19Q1qQ54Q56Q16Q1qf7Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ3>Q4_Q2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S5:n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3@f;f:f8O3Q19Q1qQ4sQ4tQ19Q1qQ4uQ20Q19Q1qQ4vQ4[Q19Q1qQ4wQ20Q19Q1qQ54Q59Q5:n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q20O3O1pB1000f0Q1If:O1Q19Q19Q18Q19Q19Q19f0Q1Jf:O1Q19Q19Q4\Q1;Q19Q19Q4nQ1;Q19Q19Q4pQ19Q19Q4sQ1;Q19Q19Q4uQ1BQ19Q19Q4vQ1;Q19Q19Q4wQ1BQ1`Q1`Q4|Q54O2Q4zO2n0100000020001n0100000020001n0100000020001n0100000020001Q1Bn0100000020100n0100000020001n0100000020001n0100000020001Q1;O3Q1pQ18Q1qQ19Q1qf1Q19Q1qQ1Jf;O1Q1sf8Q1tQ1uO1f7Q1vQ1wO1O4S5;Q20n0100000020000Q19Q1qQ1:f<f;f9O3S5<Q19Q1qQ1=Q1>f7O1Q1?f7O1f>Q1@Q4qO1S5=O4S5>Q20Q16Q1qf8Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q2<f=Q1vQ1wO1O2S5?Q2>n10112200020020123124S5@Q19Q1qQ1CQ1CQ2@Q1?f=O1Q2AQ1>f=O1O1fDQ4Lf5O5S5AQ2EfAf=Q4LO3S5BO2Q2Gf3Q2HQ1mQ2IQ15Q15f5Q4MO4S5CQ2LO3S5DO2O2Q2<Q2NfAf5Q4MQ2OQ2PQ1bQ1?f=O1O1S5EQ2HQ1mQ5CQ1hQ1?f=O1O1S5FO3S5GQ2TQ1?f=O1O1S5HQ2VQ1?f=O1O1S5IQ2XQ1?f=O1O1S5JQ2ZQ1?f=O1O1S5KQ2\Q1?f=O1O1S5LQ2^Q1?f=O1O1S5MO8f=O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125n0100000020001Q19Q1qQ1<f<f;f9O3Q19Q1qQ5>Q20Q16Q1qf8Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q5?Q2>n10112<00020020123124S5NQ19Q1qQ1CQ5AQ2Gf2Q5DO2O2Q2<Q2NfAf5Q4MQ2OQ2PQ5EQ5GQ2HQ1mQ5CQ5HO3Q5IQ5JQ5KQ5LQ5MO8f=O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125n0100000020001Q19Q1qQ1Mf<f;f9O3Q19Q1qQ1OQ1PQ1QQ1AQ14f>O2S5OQ5=O2S5PO2S5QQ2ff>Q5=f8f7O4S5RQ19Q1qQ1DQ1OQ5PQ1WQ1?f7O1O1O2O1S5SQ20Q19Q1qQ1DQ1YQ1ZQ5OQ1[O2Q1\O2O1S5TQ5;Q19Q1qQ1DQ1^Q1\Q5OO2O1S5UQ20Q19Q1qQ1CQ1aQ1bQ1?f7O1O1S5Vf>Q1dQ14Q5=O2S5WO3S5XQ1gQ1hQ1?f7O1O1S5Yf>Q5WO3O2S5ZQ16Q1qf8Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q5?Q19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fFQ1dQ14Q1@Q1AQ14fEO2S5[O1S5\O2S5]O4Q2LO3O2Q2<Q2ufFQ5]Q2vQ1?f?O1fFQ5]O3f?O4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S5^Q19Q1qQ1CQ2xQ14f5fDO3S5_Q2Gf2Q4OO2O2S5`Q2<Q2}fAfDQ4MQ2OQ2PQ5EQ5FQ2HQ1mQ4NQ2~Q5HQ4}Q1QQ4}Q1AQ14Q4MO2O2O3O3Q5IQ5JQ5KQ5LQ5MO8f=O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q19Q1qQ1aQ1kQ1mQ5VQ5YO3f>Q5WO3S5aQ16Q1qf8Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q5NQ19Q1qQ5`Q2<Q2NfAfDQ4MQ2OQ2PQ5EQ2HQ1mQ4NQ5FO3S5bQ2HQ1mQ4NQ5HO3Q5IQ5JQ5KQ5LQ5MO8f=O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S5cQ19Q1qQ5XQ16Q1qf8Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q5^Q19Q1qQ5`Q2<Q2}fAfDQ4MQ2OQ34Q1?f=O1fDQ4MO3f=O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ35f<f;f9O3Q19Q1qQ5QQ5RQ19Q1qQ5SQ20Q19Q1qQ5TQ5;Q19Q1qQ5UQ20Q19Q1qQ5ZQ16Q1qf8Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q5^Q2>n10112200020120123124S5dQ25Q1mQ1qf2Q19Q1qQ1CQ1CQ5_Q2Gf3Q4OO2O2S5eQ38fAf=fDQ4MO4O2Q2<Q2}fAfDQ4MQ2OQ39Q1?f=O1fDQ4MO3f=O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ5aQ16Q1qf8Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q5@Q19Q1qQ1CQ5eQ5BO2Q2<Q2NfAfDQ4MQ2OQ2PQ5EQ5bQ5HQ5IQ5JQ5KQ5LQ5MO8f=O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S5fQ19Q1qQ5XQ16Q1qf8Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q5dQ25Q1mQ1qf2Q19Q1qQ1CQ5eQ3;fAf=fDQ4MO4O2Q2<Q2}fAfDQ4MQ2OQ3<Q1?f=O1fDQ4MO3f=O2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3=f<f;f9O3Q19Q1qQ5QQ5RQ19Q1qQ5SQ20Q19Q1qQ5TQ5;Q19Q1qQ5UQ20Q19Q1qQ5aQ5cQ16Q1qf8Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ3>Q5?Q2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S5gn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3@f<f;f9O3Q19Q1qQ5QQ5RQ19Q1qQ5SQ20Q19Q1qQ5TQ5;Q19Q1qQ5UQ20Q19Q1qQ5aQ5fQ5gn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001Q20O3O1pB1000f0Q18Q19Q1Jf9O1Q1;O3g00RZS5hQ19Q1;Q19Q1pQ18Q1qQ19Q1qf0Q5;Q20n0100000020000Q20O3O1pB012>g05hCS5if7Q1tQ1uO1f6Q1vQ1wO1O4Q1Jf:O1f0O6pB012BQ3yQ19g004aS5jQ19f0O2S5kQ18Q19Q4\f0O3Q19Q18Q19Q1:f=f<f:O3f0O3Q17Q18Q19f1Q1;O3S5lQ18Q19Q1<f>f=f;O3S5mQ1;O3S5nO2Q18Q19Q1=Q1>f:O1Q1?f:O1fAQ2CO4Q1BO3pB1000Q18Q19Q19Q19f2Q1;Q19Q19Q1<f?f>f<O3S5oQ1;Q19Q19Q1Mf?f>f<O3Q19Q19Q1OQ1PQ1QQ30Q2CO2S5pO2Q1;Q19Q19Q1DQ1OQ5pQ1WQ1?f:O1O1O2O1Q1BQ19Q19Q1DQ1YQ1ZQ30Q1[O2Q1\O2O1Q1;Q19Q19Q1DQ1^Q1\Q30O2O1Q1BQ1`Q1`Q1CQ1aQ2QfAQ2JO3S5qQ1gQ2RfAQ2JO3O2Q1aQ1kQ1mQ2QQ2RO3fAQ2JO3O2Q5qO2n0100000020001n0100000020001n0100000020001n0100000020001Q1Bn0100000020100n0100000020001n0100000020001Q1;O3Q1pQ18Q1qQ19Q1qf3Q19Q1qQ1=Q1>f;O1Q1?f;O1fBQ3^O4S5rQ20Q16Q1qf<Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q2<fAQ1vQ1wO1O2S5sQ2>n10112200020020123124S5tQ19Q1qQ1CQ1CQ2@Q1?fAO1Q2AQ1>fAO1O1fHQ1@Q1AQ14fGO2S5uO1S5vf5O5S5wQ2EfEfAQ5vO3S5xO2Q2Gf3Q2HQ1mQ2IQ15Q15f5Q1dQ14Q5vO2S5yO4S5zQ2LO3S5{O2O2Q2<Q2NfEf5Q5yQ2OQ2PQ1bQ1?fAO1O1S5|Q2HQ1mQ5zQ1hQ1?fAO1O1S5}O3S5~Q2TQ1?fAO1O1S60Q2VQ1?fAO1O1S61Q2XQ1?fAO1O1S62Q2ZQ1?fAO1O1S63Q2\Q1?fAO1O1S64Q2^Q1?fAO1O1S65O8fAO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124S66n0112:00016112;129122128126125S67n0100000020001Q19Q1qQ1<f@f?f=O3S68Q19Q1qQ5rQ20Q16Q1qf<Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q5sQ2>n10112<00020020123124S69Q19Q1qQ1CQ5wQ2Gf2Q5{O2O2Q2<Q2NfEf5Q5yQ2OQ2PQ5|Q5~Q2HQ1mQ5zQ60O3Q61Q62Q63Q64Q65O8fAO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125n0100000020001Q19Q1qQ1Mf@f?f=O3Q19Q1qQ1OQ1PQ1QQ2pQ3^O2S6:O2S6;Q2ffBQ3^f<f;O4S6<Q19Q1qQ1DQ1OQ6:Q1WQ1?f;O1O1O2O1S6=Q20Q19Q1qQ1DQ1YQ1ZQ2pQ1[O2Q1\O2O1S6>Q1sf<Q1tQ1uO1f;Q1vQ1wO1O4S6?Q19Q1qQ1DQ1^Q1\Q2pO2O1S6@Q20Q19Q1qQ1CQ1aQ43fBQ3_O3S6AQ1gQ44fBQ3_O3O2S6BQ16Q1qf<Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q5sQ19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fJQ1dQ14Q1@Q1AQ14fIO2O1S6CO2S6DO4Q2LO3O2Q2<Q2ufJQ6DQ2vQ1?fCO1fJQ6DO3fCO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S6EQ19Q1qQ1CQ2xQ14f5fHO3S6FQ2Gf2Q2HQ1mQ2IQ15Q15fHQ5yO4S6GQ2LO3S6HO2O2S6IQ2<Q2}fEfHQ5yQ2OQ2PQ5|Q5}Q2HQ1mQ6GQ2~Q60Q1AQ14fHO2S6JQ1QQ6JQ1AQ14Q5yO2O2O3O3Q61Q62Q63Q64Q65O8fAO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q19Q1qQ1aQ1kQ1mQ43Q44O3fBQ3_O3S6KQ16Q1qf<Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q69Q19Q1qQ6IQ2<Q2NfEfHQ5yQ2OQ2PQ5|Q2HQ1mQ6GQ5}O3S6LQ2HQ1mQ6GQ60O3Q61Q62Q63Q64Q65O8fAO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S6MQ19Q1qQ6AQ16Q1qf<Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q6EQ19Q1qQ6IQ2<Q2}fEfHQ5yQ2OQ34Q1?fAO1fHQ5yO3fAO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ35f@f?f=O3Q19Q1qQ6;Q6<Q19Q1qQ6=Q20Q19Q1qQ6>Q6?Q19Q1qQ6@Q20Q19Q1qQ6BQ16Q1qf<Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q6EQ2>n10112200020120123124S6NQ25Q1mQ1qf2Q19Q1qQ1CQ1CQ6FQ2Gf3Q6HO2O2S6OQ38fEfAfHQ5yO4O2Q2<Q2}fEfHQ5yQ2OQ39Q1?fAO1fHQ5yO3fAO2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ6KQ16Q1qf<Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q5tQ19Q1qQ1CQ6OQ5xO2Q2<Q2NfEfHQ5yQ2OQ2PQ5|Q6LQ60Q61Q62Q63Q64Q65O8fAO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S6PQ19Q1qQ6AQ16Q1qf<Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q6NQ25Q1mQ1qf2Q19Q1qQ1CQ6OQ3;fEfAfHQ5yO4O2Q2<Q2}fEfHQ5yQ2OQ3<Q1?fAO1fHQ5yO3fAO2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3=f@f?f=O3Q19Q1qQ6;Q6<Q19Q1qQ6=Q20Q19Q1qQ6>Q6?Q19Q1qQ6@Q20Q19Q1qQ6KQ6MQ16Q1qf<Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ3>Q5sQ2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S6Qn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3@f@f?f=O3Q19Q1qQ6;Q6<Q19Q1qQ6=Q20Q19Q1qQ6>Q6?Q19Q1qQ6@Q20Q19Q1qQ6KQ6PQ6Qn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101Q20O3O1pB1000i2C5HdeclpB112Ci2D4EmodpB112Df1Q18Q19Q5<Q1;O3Q17Q18Q19Q1;Q1;O3S6RQ18Q19Q1<f=f<f:O3Q1;O3S6SO2Q18Q19Q1=Q1>f9O1Q1?f9O1f@Q3MO4S6TQ1BO3S6UpB1000Q5hQ19Q1BQ19Q6RQ1pQ18Q1qQ19Q1qf1Q20Q67n0100000020001Q20O3O1pB1000pB012>Q6RQ16Q1pQ18Q1qQ16Q1qf0Q66n0112:00016112;129122128126125Q20O3O1f;Q15Q25Q26O1S6VQ25Q1mO1S6WQ6WQ25Q27O1Q25Q28O1S6XQ25Q26Q1pQ18Q1qQ25Q26Q1qf0Q25Q1mQ1qf3Q25Q27Q1qf2Q25Q28Q1qf1Q19Q1qQ29Q2:f6O2S6YQ25Q1mQ1qf4Q2<fGQ1vQ1wO1O2S6ZQ2>n10112200020020123124Q19Q1qQ1CQ1CQ2@Q1?fGO1Q2AQ1>fGO1O1fNQ1@Q1AQ14fMO2S6[O1S6\f6O5Q2EfKfGQ6\O3S6]O2Q2Gf4Q2HQ1mQ2IQ15Q15f6Q1dQ14Q6\O2S6^O4S6_Q2LO3O2O2S6`Q2<Q2NfKf6Q6^Q2OQ2PQ1bQ1?fGO1O1S6aQ2HQ1mQ6_Q1hQ1?fGO1O1S6bO3Q2TQ1?fGO1O1S6cQ2VQ1?fGO1O1S6dQ2XQ1?fGO1O1S6eQ2ZQ1?fGO1O1S6fQ2\Q1?fGO1O1S6gQ2^Q1?fGO1O1S6hO8fGO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001S6iQ2>n10112500020120123124S6jQ2>n10112600020120127124S6kQ2>n10112800020120123124Q2>n10112900020120123124Q20O3O1f4Q25Q1mQ1pQ18Q1qQ25Q1mQ1qf0Q6kQ2>n10112800020120123124Q20O3O1f2Q25Q27Q1pQ18Q1qQ25Q27Q1qf0Q6jQ2>n10112600020120127124Q20O3O1f1Q25Q28Q1pQ18Q1qQ25Q28Q1qf0Q6iQ2>n10112500020120123124Q20O3O1f0Q2;Q19Q19Q1pQ18Q1qQ19Q1qf0Q25Q1mQ1qf5Q2<fHQ1vQ1wO1O2S6lQ2>n10112200020020123124Q19Q1qQ1CQ1CQ2@Q1?fHO1Q2AQ1>fHO1O1fOQ1@Q1AQ14fNO2S6mO1S6nf7O5Q2EfLfHQ6nO3O2Q2Gf5Q2HQ1mQ2IQ15Q15f7Q1dQ14Q6nO2S6oO4S6pQ2LO3O2O2Q2<Q2NfLf7Q6oQ2OQ2PQ1bQ1?fHO1O1S6qQ2HQ1mQ6pQ1hQ1?fHO1O1S6rO3Q2TQ1?fHO1O1Q2VQ1?fHO1O1Q2XQ1?fHO1O1Q2ZQ1?fHO1O1Q2\Q1?fHO1O1Q2^Q1?fHO1O1O8fHO2O4Q1vQ1wO1O2S6sQ2>n0100000020100n0100000020001Q20O3O1f0Q25Q1mQ1pQ18Q1qQ25Q1mQ1qf0Q6lQ2>n10112200020020123124Q20O3O1f4Q18Q1qQ6ZQ20O3S6tQ3nQ1qQ6lQ1qQ1qp-0f0Q3rQ3qQ3qi2E1ci2F1mi2G3evsn0112E00032012F12G0000pB012?S6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ6tO1eQ1mQ6WQ18Q1qQ2>Q20O3S6vQ3nQ1qQ2>Q1qQ1qp-0f0Q3qQ3rQ3qn0112E00032012F12G0000pB012?Q3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ6vO1eS6wpB012=pB0123f1f0O2S6xn10112400020021123124Q6`Q19Q19Q1pQ18Q1qQ19Q1qf0Q2<Q2NfMf8Q1dQ14Q1@Q1AQ14fOO2S6yO1O2S6zQ2OQ2PQ1bQ1?fIO1O1S6{Q2HQ1mQ2IQ15Q15f8Q6zO4Q1hQ1?fIO1O1S6|O3Q2TQ1?fIO1O1Q2VQ1?fIO1O1Q2XQ1?fIO1O1Q2ZQ1?fIO1O1Q2\Q1?fIO1O1Q2^Q1?fIO1O1O8fIO2O4Q1vQ1wO1O2S6}Q2>n0100000020100Q20O3O1f0Q18Q1qQ6sQ20O3S6~Q3nQ1qQ6}Q6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ6~O1eQ6wn0112>01020100pB212>n0112>01020101pB212>Q28Q6XQ6wpB0125pB0123f1f0O2S70n10112401020121123124Q27Q25Q27O1Q6wpB0126pB0127f1f0O2S71n1011240102012012F124Q1mQ6WQ6wpB0128pB0123f1f0O2S72n10112401020121123124Q26Q6VQ6wpB0129pB0123f1f0O2S73n10112401020121123124pB0125pB0126pB0128pB012=pB0129i2H7eff_retpB012Hf5f4f3f2f1f0O6i2I1sn0112I01016112H12912=128126125i2J2_HpB012JQ6RQ1pQ18Q1qQ16Q1qf;Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q2<f@Q1vQ1wO1O2Q2>n10112200020020123124Q19Q1qQ1CQ1CQ2@Q1?f@O1Q2AQ1>f@O1O1fGQ1@Q1AQ14fFO2S74O1S75f5O5Q2EfDf@Q75O3O2Q2Gf3Q2HQ1mQ2IQ15Q15f5Q1dQ14Q75O2S76O4S77Q2LO3O2O2Q2<Q2NfDf5Q76Q2OQ2PQ1bQ1?f@O1O1S78Q2HQ1mQ77Q1hQ1?f@O1O1S79O3Q2TQ1?f@O1O1Q2VQ1?f@O1O1Q2XQ1?f@O1O1Q2ZQ1?f@O1O1Q2\Q1?f@O1O1Q2^Q1?f@O1O1O8f@O2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125Q20O3O1pB1000eQ6Tf0g04kOQ6RQ5nQ5jQ19Q1;O2S7:O3O1O6pB012CpB012DQ18Q19Q5<Q1BO3Q17Q18Q19Q1BQ1;O3S7;Q6SO2Q6UpB1000Q5mQ19Q5kQ18Q19Q5of0O3Q19Q18Q19Q1<fAf@f>O3f0O3Q17Q7;Q5lO2Q18Q19Q1=Q1>f>O1Q1?f>O1fEQ4~O4Q1BO3pB1000Q18Q19Q19Q19f2Q1;Q19Q19Q1MfCfBf@O3S7<Q19Q19Q1OQ1PQ1QQ5[Q4~O2S7=O2Q1;Q19Q19Q1DQ1OQ7=Q1WQ1?f>O1O1O2O1Q1BQ19Q19Q1DQ1YQ1ZQ5[Q1[O2Q1\O2O1Q1;Q19Q19Q1DQ1^Q1\Q5[O2O1Q1BQ1`Q1`Q1CQ1aQ1bQ1?f>O1O1S7>fEQ50O3S7?Q1gQ1hQ1?f>O1O1S7@fEQ50O3O2Q1aQ1kQ1mQ7>Q7@O3fEQ50O3O2Q7?O2n0100000020001n0100000020001n0100000020001n0100000020001Q1Bn0100000020100n0100000020001Q1;O3Q1pQ18Q1qQ19Q1qf3Q19Q1qQ1=Q1>f?O1Q1?f?O1fFQ5\O4Q20Q16Q1qf@Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q2<fEQ1vQ1wO1O2S7AQ2>n10112<00020020123124S7BQ19Q1qQ1CQ2@Q1?fEO1Q2AQ1>fEO1O1fLQ1@Q1AQ14fKO2S7CO1S7Df5O5Q2Gf2Q2HQ1mQ2IQ15Q15f5Q1dQ14Q7DO2S7EO4S7FQ2LO3O2O2Q2<Q2NfIf5Q7EQ2OQ2PQ1bQ1?fEO1O1S7GQ2HQ1mQ7FQ1hQ1?fEO1O1S7HO3Q2HQ1mQ7FQ2TQ1?fEO1O1S7IO3Q2VQ1?fEO1O1S7JQ2XQ1?fEO1O1S7KQ2ZQ1?fEO1O1S7LQ2\Q1?fEO1O1S7MQ2^Q1?fEO1O1S7NO8fEO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124S7On0112:00016112;12912=12<126125S7Pn0100000020001Q19Q1qQ1MfDfCfAO3Q19Q1qQ1OQ1PQ1QQ74Q5\O2S7QO2S7RQ2ffFQ5\f@f?O4S7SQ19Q1qQ1DQ1OQ7QQ1WQ1?f?O1O1O2O1S7TQ20Q19Q1qQ1DQ1YQ1ZQ74Q1[O2Q1\O2O1S7UQ1sf@Q1tQ1uO1f?Q1vQ1wO1O4S7VQ19Q1qQ1DQ1^Q1\Q74O2O1S7WQ20Q19Q1qQ1CQ1aQ1bQ1?f?O1O1S7XfFQ5]O3S7YQ1gQ1hQ1?f?O1O1S7ZfFQ5]O3O2S7[Q16Q1qf@Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q7AQ19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fNQ6^O4S7\Q2LO3S7]O2Q2<Q2ufNQ6^Q2vQ1?fGO1fNQ6^O3fGO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S7^Q19Q1qQ1CQ2xQ14f5fLO3S7_Q2Gf2Q2HQ1mQ2IQ15Q15fLQ7EO4S7`Q2LO3S7aO2O2S7bQ2<Q2}fIfLQ7EQ2OQ2PQ7GQ7HQ2HQ1mQ7`Q2~Q7IQ1AQ14fLO2S7cQ1QQ7cQ1AQ14Q7EO2O2O3O3Q7JQ7KQ7LQ7MQ7NO8fEO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S7dQ19Q1qQ1aQ1kQ1mQ7XQ7ZO3fFQ5]O3S7eQ16Q1qf@Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q7BQ19Q1qQ7bQ2<Q2NfIfLQ7EQ2OQ2PQ7GQ2HQ1mQ7`Q7HO3S7fQ2HQ1mQ7`Q7IO3Q7JQ7KQ7LQ7MQ7NO8fEO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S7gQ19Q1qQ7YQ16Q1qf@Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q7^Q19Q1qQ7bQ2<Q2}fIfLQ7EQ2OQ34Q1?fEO1fLQ7EO3fEO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125S7hQ20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ35fDfCfAO3Q19Q1qQ7RQ7SQ19Q1qQ7TQ20Q19Q1qQ7UQ7VQ19Q1qQ7WQ20Q19Q1qQ7[Q16Q1qf@Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q7^Q2>n10112200020120123124S7iQ25Q1mQ1qf2Q19Q1qQ1CQ1CQ7_Q2Gf3Q7aO2O2S7jQ38fIfEfLQ7EO4O2Q2<Q2}fIfLQ7EQ2OQ39Q1?fEO1fLQ7EO3fEO2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ7eQ16Q1qf@Q25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q7AQ2>n10112200020020123124Q19Q1qQ1CQ7jQ2EfIfEQ7DO3O2Q2<Q2NfIfLQ7EQ2OQ2PQ7GQ7fQ7IQ7JQ7KQ7LQ7MQ7NO8fEO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S7kQ19Q1qQ7YQ16Q1qf@Q25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q7iQ25Q1mQ1qf2Q19Q1qQ1CQ7jQ3;fIfEfLQ7EO4O2Q2<Q2}fIfLQ7EQ2OQ3<Q1?fEO1fLQ7EO3fEO2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3=fDfCfAO3Q19Q1qQ7RQ7SQ19Q1qQ7TQ20Q19Q1qQ7UQ7VQ19Q1qQ7WQ20Q19Q1qQ7eQ7gQ16Q1qf@Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ3>Q7AQ2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S7ln0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3@fDfCfAO3Q19Q1qQ7RQ7SQ19Q1qQ7TQ20Q19Q1qQ7UQ7VQ19Q1qQ7WQ20Q19Q1qQ7eQ7kQ7ln0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101n0100000020101n0100000020101Q20O3O1pB1000pB112Ci2K4EnoapB112Kf1Q18Q19Q68Q1;O3Q17Q7;Q6RO2Q18Q19Q1=Q1>f=O1Q1?f=O1fDQ4LO4S7mQ1BO3S7npB1000Q5hQ19Q1BQ19Q6RQ1pQ18Q1qQ19Q1qf1Q20Q7Pn0100000020001Q20O3O1pB1000pB012>Q6RQ16Q1pQ18Q1qQ16Q1qf0Q7On0112:00016112;12912=12<126125Q20O3O1f?Q15Q6VQ6WQ6WQ25Q27O1Q6XQ25Q26Q1pQ18Q1qQ25Q26Q1qf0Q25Q1mQ1qf4Q25Q27Q1qf2Q25Q28Q1qf1Q19Q1qQ6YQ25Q1mQ1qf3Q2<fKQ1vQ1wO1O2S7oQ2>n10112<00020020123124Q19Q1qQ1CQ2@Q1?fKO1Q2AQ1>fKO1O1fRQ1@Q1AQ14fQO2O1S7pf6O5Q2Gf3Q2HQ1mQ2IQ15Q15f6Q1dQ14Q7pO2S7qO4S7rQ2LO3O2O2S7sQ2<Q2NfOf6Q7qQ2OQ2PQ1bQ1?fKO1O1S7tQ2HQ1mQ7rQ1hQ1?fKO1O1O3Q2HQ1mQ7rQ2TQ1?fKO1O1O3Q2VQ1?fKO1O1Q2XQ1?fKO1O1Q2ZQ1?fKO1O1Q2\Q1?fKO1O1Q2^Q1?fKO1O1O8fKO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001S7uQ2>n10112500020120123124S7vQ2>n10112600020120127124S7wQ2>n10112=00020120123124Q2>n10112900020120123124Q20O3O1f4Q25Q1mQ1pQ18Q1qQ25Q1mQ1qf0Q7wQ2>n10112=00020120123124Q20O3O1f3Q25Q27Q1pQ18Q1qQ25Q27Q1qf0Q7vQ2>n10112600020120127124Q20O3O1f1Q25Q28Q1pQ18Q1qQ25Q28Q1qf0Q7uQ2>n10112500020120123124Q20O3O1f0Q2;Q19Q19Q1pQ18Q1qQ19Q1qf0Q25Q1mQ1qf4Q2<fLQ1vQ1wO1O2S7xQ2>n10112<00020020123124Q19Q1qQ1CQ2@Q1?fLO1Q2AQ1>fLO1O1fSQ1@Q1AQ14fRO2O1S7yf7O5Q2Gf4Q2HQ1mQ2IQ15Q15f7Q1dQ14Q7yO2S7zO4S7{Q2LO3O2O2Q2<Q2NfPf7Q7zQ2OQ2PQ1bQ1?fLO1O1Q2HQ1mQ7{Q1hQ1?fLO1O1O3Q2HQ1mQ7{Q2TQ1?fLO1O1O3Q2VQ1?fLO1O1Q2XQ1?fLO1O1Q2ZQ1?fLO1O1Q2\Q1?fLO1O1Q2^Q1?fLO1O1O8fLO2O4Q1vQ1wO1O2S7|Q2>n0100000020100n0100000020001Q20O3O1f0Q25Q1mQ1pQ18Q1qQ25Q1mQ1qf0Q7xQ2>n10112<00020020123124Q20O3O1f3Q18Q1qQ7oQ20O3S7}Q3nQ1qQ7xQ6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ7}O1eQ72n10112400020021123124Q7sQ19Q19Q1pQ18Q1qQ19Q1qf0Q2<Q2NfQf8Q1dQ14Q1@Q1AQ14fSO2O1O2S7~Q2OQ2PQ1bQ1?fMO1O1Q2HQ1mQ2IQ15Q15f8Q7~O4S80Q1hQ1?fMO1O1O3Q2HQ1mQ80Q2TQ1?fMO1O1O3Q2VQ1?fMO1O1Q2XQ1?fMO1O1Q2ZQ1?fMO1O1Q2\Q1?fMO1O1Q2^Q1?fMO1O1O8fMO2O4Q1vQ1wO1O2S81Q2>n0100000020100Q20O3O1f0Q18Q1qQ7|Q20O3S82Q3nQ1qQ81Q6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ82O1eQ6wn0112>01020100pB212>n0112>01020101pB212>Q70n10112401020121123124Q71n1011240102012012F124Q6xn10112401020121123124Q73n10112401020121123124pB0125pB0126pB0128pB012=pB0129pB012Hf5f4f3f2f1f0O6n0112I01016112H12912=128126125pB012JQ6RQ1pQ18Q1qQ16Q1qf?Q25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q2<fDQ1vQ1wO1O2Q2>n10112<00020020123124Q19Q1qQ1CQ2@Q1?fDO1Q2AQ1>fDO1O1fKQ1@Q1AQ14fJO2S83O1S84f5O5Q2Gf2Q2HQ1mQ2IQ15Q15f5Q1dQ14Q84O2S85O4S86Q2LO3O2O2Q2<Q2NfHf5Q85Q2OQ2PQ1bQ1?fDO1O1Q2HQ1mQ86Q1hQ1?fDO1O1O3Q2HQ1mQ86Q2TQ1?fDO1O1O3Q2VQ1?fDO1O1Q2XQ1?fDO1O1Q2ZQ1?fDO1O1Q2\Q1?fDO1O1Q2^Q1?fDO1O1O8fDO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q20O3O1pB1000eQ7mf0g050?Q7;Q6RQ7:O3O1O6pB012CpB012KQ18Q19Q68Q1BO3Q17Q7;Q7;O2Q7npB1000Q1qQ1qQ1qQ1pQ18Q1qf2Q20O3O1S87Q87Q87Q1OQ1PQ1QQ83Q6CO2O2Q19Q19Q18Q19Q19Q19f0Q1;Q19Q19Q1DQ1OQ1QQ7cQ7DO2Q1WQ1?fEO1O1S88O2O1Q1BQ19Q19Q1DQ1YQ1ZQ7cQ1[O2Q1\O2O1S89Q1;Q19Q19Q1DQ1^Q1\Q7cO2O1S8:Q1BQ1`Q1`Q1CQ1aQ7GfLQ7EO3S8;Q1gQ7HfLQ7EO3O2Q1aQ1kQ1mQ7GQ7HO3S8<fLQ7EO3O2Q8;O2n0100000020001n0100000020001n0100000020001n0100000020001Q1;O3Q1pQ18Q1qQ19Q1qf1Q2ffMQ1@Q7cO1S8=fGfFO4Q19Q1qQ1DQ1OQ1QQ6[Q8=O2Q1WQ1?fFO1O1O2O1Q20Q19Q1qQ1DQ1YQ1ZQ6[Q1[O2Q1\O2O1S8>Q1sfGQ1tQ1uO1fFQ1vQ1wO1O4Q19Q1qQ1DQ1^Q1\Q6[O2O1S8?Q20Q19Q1qQ1CQ1aQ1bQ1?fFO1O1S8@fMQ1dQ14Q8=O2S8AO3S8BQ1gQ1hQ1?fFO1O1S8CfMQ8AO3O2S8Df8Q19Q1qQ1aQ1kQ1mQ8@Q8CO3S8EfMQ8AO3S8Ff7Q19Q1qQ8Bf6Q20n0100000020000n0100000020000n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q20O3O1pB1000f0Q6Rg05iZfLQ7DfFfEO4pB012JQ1DQ1OQ1QQ7CQ84O2Q1WQ1?fDO1O1O2O1Q19Q19Q18Q19Q19Q19f0Q1BQ19Q19Q8>Q1;Q19Q19Q8?Q1BQ1`Q1`Q8DQ8FO2Q8BO2n0100000020001n0100000020001n0100000020001Q1;O3Q1pQ18Q1qQ19Q1qf1Q20Q19Q1qQ1DQ1YQ1ZQ6mQ1[O2Q1\O2O1Q1sfHQ1tQ1uO1fGQ1vQ1wO1O4Q19Q1qQ1DQ1^Q1\Q6mO2O1S8GQ20Q19Q1qQ1CQ1aQ6afNQ6^O3S8HQ1gQ6bfNQ6^O3O2S8If9Q19Q1qQ1aQ1kQ1mQ6aQ6bO3fNQ6^O3S8Jf8Q19Q1qQ8Hf7Q20n0100000020000n0100000020000n0100000020001n0100000020001n0100000020001n0100000020001Q20O3O1pB1000f0Q7;Q18Q1qQ20Q20O3S8KQ3nQ19Q1BQ3sQ3tQ1;f1O6Q3qQ3upB212@S8LpB012AQ1pQ8KO1epB012BS8MQ89Q19Q19Q18Q19Q19Q19f0Q1;Q19Q19Q8GQ1BQ1`Q1`Q8IQ8JO2Q8HO2n0100000020001n0100000020001Q1;O3Q1pQ18Q1qQ19Q1qf1Q1sfIQ1tQ1uO1fHQ1vQ1wO1O4Q19Q1qQ1DQ1^Q1\Q6yO2O1S8NQ20Q19Q1qQ1CQ1aQ6qfOQ6oO3S8OQ1gQ6rfOQ6oO3O2S8Pf:Q19Q1qQ1aQ1kQ1mQ6qQ6rO3S8QfOQ6oO3S8Rf9Q19Q1qQ8Of8Q20n0100000020000n0100000020000n0100000020001n0100000020001n0100000020001Q20O3O1pB1000f0Q6RQ5ifHQ1tQ1uO1fGQ1vQ1wO1O4pB012JQ8?Q19Q19Q18Q19Q19Q19f0Q1BQ1`Q1`Q8PQ8RO2Q8OO2n0100000020001Q1;O3Q1pQ18Q1qQ19Q1qf1Q20Q19Q1qQ1CQ1aQ6{fPQ6zO3S8SQ1gQ6|fPQ6zO3O2f;Q19Q1qQ1aQ1kQ1mQ6{Q6|O3S8TfPQ6zO3S8Uf:Q19Q1qQ8Sf9Q20n0100000020000n0100000020000n0100000020001n0100000020001Q20O3O1pB1000f0Q8MQ8IQ19Q19Q18Q19Q1`Q1`f0Q8UO2Q8SO2Q1;O3Q1pQ18Q1qQ19Q1qf1f<Q19Q1qQ1aQ1kQ1mQ1bQ1?fJO1O1S8VQ1hQ1?fJO1O1O3fQQ1dQ14Q1@Q1AQ14fPO2O1O2S8WO3f;Q19Q1qQ1aQ8VfQQ8WO3S8Xf:Q20n0100000020000S8Yn0100000020000n0100000020001Q20O3O1pB1000f0Q18Q19Q1`Q1`Q1;Q8RO2Q8OO2Q1;O3f8pB012JQ8RQ19Q19Q18Q19Q1`Q1`Q1Bf0O2Q8XO2Q1;O3Q1pQ18Q1qQ19Q1qf1f<Q19Q1qQ1aQ7tfRQ7qO3f;Q20n0100000020000n0100000020000Q20O3O1pB1000f0Q18Q19Q1`Q1`Q1BQ1;O2Q8SO2Q1;O3f8pB012JQ18Q19Q8SQ1;O3Q5hQ19Q1;Q19Q1pQ18Q1qQ19Q1qf0f;Q20n0100000020000Q20O3O1pB012>f7Q8Xf0O6pB012BQ18Q19Q1`Q1`Q1BQ1BO2Q8SO2Q1;O3Q1pQ18Q1qQ8YQ20O3O1pB1000en0112>01020001pB212>n0112>01020101pB212>n0112>01020001pB212>n0112>01020001pB212>n0112>01020001pB212>n0112>01020001pB212>Q18Q19Q6Cg009]S8ZQ1dQ14f0O2S8[Q15Q19Q19Q1OQ1PQ1QQ7cf1O2S8\O2Q1;Q19Q19Q1DQ1OQ8\Q88O2O1Q1BQ19Q19Q89Q1;Q19Q19Q8:Q1BQ1`Q1`Q1CQ1aQ7GfLf0O3S8]Q1gQ7HfLf0O3O2Q1aQ8<fLf0O3O2Q8]O2n0100000020001n0100000020001n0100000020001n0100000020001i2L1npB212Li2M2nZpB212MQ1;O3Q1pQ18Q1qQ84Q8ZQ19Q1qQ1OQ1PQ1QQ7cf0O2S8^O2Q2ffLf0fFfEO4Q19Q1qQ1DQ1OQ8^Q88O2O1Q20Q19Q1qQ89Q1sfFQ1tQ1uO1fEQ1vQ1wO1O4Q19Q1qQ8:Q20Q8[Q15Q19Q1qQ1CQ1aQ8@fMf0O3S8_Q1gQ8CfMf0O3O2f8Q19Q1qQ1aQ8EfMf0O3f7Q19Q1qQ8_f6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001n0100000020001n0100000020001n0100000020001pB212MQ20O3O1pB1000S8`ei2N2HZpB012Ni2O2HYpB012Oi2P2HXpB012Pi2Q1ZpB012Qi2R1YpB012Ri2S1XpB012SQ1qQ1qQ1qQ87Q87Q87Q8`pB1000pB1000pB1000pB112QpB112RpB112SQ7<Q19Q19Q18Q19Q19Q19f0Q19Q19Q1OQ1PQ1QQ5uQ75O2S8aO2S8bQ1;Q19Q19Q1DQ1OQ8aQ1WQ1?f@O1O1O2O1S8cQ1BQ19Q19Q1DQ1YQ1ZQ5uQ1[O2Q1\O2O1S8dQ1;Q19Q19Q1DQ1^Q1\Q5uO2O1S8eQ1BQ1`Q1`Q1CQ1aQ78fGQ76O3S8fQ1gQ79fGQ76O3O2S8gQ1aQ1kQ1mQ78Q79O3fGQ76O3S8hO2Q8fO2n0100000020001n0100000020001n0100000020001n0100000020001Q1Bn0100000020100Q1;O3Q1pQ18Q1qQ19Q1qf1Q19Q1qQ1OQ1PQ1QQ6JQ5vO2S8iO2S8jQ2ffHQ5vfBfAO4S8kQ19Q1qQ1DQ1OQ8iQ1WQ1?fAO1O1O2O1S8lQ20Q19Q1qQ1DQ1YQ1ZQ6JQ1[O2Q1\O2O1S8mQ1sfBQ1tQ1uO1fAQ1vQ1wO1O4S8nQ19Q1qQ1DQ1^Q1\Q6JO2O1S8oQ20Q19Q1qQ1CQ1aQ5|fHQ5yO3S8pQ1gQ5}fHQ5yO3O2S8qQ16Q1qfBQ25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q6ZQ19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fPQ6zO4Q2LO3O2Q2<Q2ufPQ6zQ2vQ1?fIO1fPQ6zO3fIO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S8rQ19Q1qQ1CQ2xQ14f5fNO3S8sQ2Gf2Q7]O2O2S8tQ2<Q2}fKfNQ6^Q2OQ2PQ6aQ6bQ2HQ1mQ7\Q2~Q6cQ6mQ1QQ6mQ1AQ14Q6^O2O2O3O3Q6dQ6eQ6fQ6gQ6hO8fGO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124S8un0112:00016112;12912=12<126125Q19Q1qQ1aQ1kQ1mQ5|Q5}O3fHQ5yO3S8vQ16Q1qfBQ25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q6ZQ2>n10112<00020020123124Q19Q1qQ8tQ2<Q2NfKfNQ6^Q2OQ2PQ6aQ2HQ1mQ7\Q6bO3S8wQ2HQ1mQ7\Q6cO3Q6dQ6eQ6fQ6gQ6hO8fGO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124S8xn0112:00016112;12912=12<126125S8yQ19Q1qQ8pQ16Q1qfBQ25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q8rQ19Q1qQ8tQ2<Q2}fKfNQ6^Q2OQ34Q1?fGO1fNQ6^O3fGO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124S8zn0112:00016112;12912=12<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ35fFfEfCO3Q19Q1qQ8jQ8kQ19Q1qQ8lQ20Q19Q1qQ8mQ8nQ19Q1qQ8oQ20Q19Q1qQ8qQ16Q1qfBQ25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q8rQ2>n10112200020120123124S8{Q25Q1mQ1qf2Q19Q1qQ1CQ1CQ8sQ2Gf3Q7]O2O2S8|Q38fKfGfNQ6^O4O2Q2<Q2}fKfNQ6^Q2OQ39Q1?fGO1fNQ6^O3fGO2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ8vQ16Q1qfBQ25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q6ZQ2>n10112200020020123124Q19Q1qQ1CQ8|Q6]O2Q2<Q2NfKfNQ6^Q2OQ2PQ6aQ8wQ6cQ6dQ6eQ6fQ6gQ6hO8fGO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S8}Q19Q1qQ8pQ16Q1qfBQ25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q8{Q25Q1mQ1qf2Q19Q1qQ1CQ8|Q3;fKfGfNQ6^O4O2Q2<Q2}fKfNQ6^Q2OQ3<Q1?fGO1fNQ6^O3fGO2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3=fFfEfCO3Q19Q1qQ8jQ8kQ19Q1qQ8lQ20Q19Q1qQ8mQ8nQ19Q1qQ8oQ20Q19Q1qQ8vQ8yQ16Q1qfBQ25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ3>Q6ZQ2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S8~n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3@fFfEfCO3Q19Q1qQ8jQ8kQ19Q1qQ8lQ20Q19Q1qQ8mQ8nQ19Q1qQ8oQ20Q19Q1qQ8vQ8}Q8~n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101n0100000020101Q20O3O1pB1000f0f1Q7dQ7gQ7hQ16Q1qQ1qQ1qQ87Q87Q87Q18Q19Q8=Q8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ6yf1O2S90O2Q1;Q19Q19Q1DQ1OQ90Q1WQ1?fHO1O1S91O2O1Q1BQ19Q19Q1DQ1YQ1ZQ6yQ1[O2Q1\O2O1S92Q1;Q19Q19Q8NQ1BQ1`Q1`Q1CQ1aQ6qfOf0O3S93Q1gQ6rfOf0O3O2Q1aQ8QfOf0O3O2Q93O2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3Q1pQ18Q1qQ6\Q8ZQ19Q1qQ1OQ1PQ1QQ6yf0O2S94O2Q2ffOf0f8fHO4Q19Q1qQ1DQ1OQ94Q91O2O1Q20Q19Q1qQ92Q1sf8Q1tQ1uO1fHQ1vQ1wO1O4Q19Q1qQ8NQ20Q8[Q15Q19Q1qQ1CQ1aQ6{fPf0O3S95Q1gQ6|fPf0O3O2f8Q19Q1qQ1aQ8TfPf0O3f7Q19Q1qQ95f6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001n0100000020001n0100000020001n0100000020001pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS96Q1pQ18Q1qQ16Q1qf1Q8un0112:00016112;12912=12<126125Q20O3O1i2T6HfixedpB112Tf@Q15Q6VQ6WQ6WQ25Q27O1Q6XQ1qQ1qQ1qQ87Q87Q87Q18Q19Q1@Q1AQ14fWO2S97O1S98Q8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14fZO2S99f1O2S9:O2Q1;Q19Q19Q1DQ1OQ9:Q1WQ1?fSO1O1S9;O2O1Q1BQ19Q19Q1DQ1YQ1ZQ99Q1[O2Q1\O2O1S9<Q1;Q19Q19Q1DQ1^Q1\Q99O2O1S9=Q1BQ1`Q1`Q1CQ1aQ1bQ1?fSO1O1S9>fZf0O3S9?Q1gQ1hQ1?fSO1O1S9@fZf0O3O2Q1aQ1kQ1mQ9>Q9@O3fZf0O3O2Q9?O2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3Q1pQ18Q1qQ1@Q1AQ14fXO2S9AO1S9BQ8ZQ19Q1qQ1OQ1PQ1QQ99f0O2S9CO2Q2ffZf0g029dS9Df=f<f;f:f9f8O6S9EfSO4Q19Q1qQ1DQ1OQ9CQ9;O2O1Q20Q19Q1qQ9<Q1sQ9EQ1tQ1uO1fSQ1vQ1wO1O4Q19Q1qQ9=Q20Q8[Q15Q19Q1qQ1CQ1aQ1bQ1?fTO1O1S9Ff[f0O3S9GQ1gQ1hQ1?fTO1O1S9Hf[f0O3O2S9If8Q19Q1qQ1aQ1kQ1mQ9FQ9HO3f[f0O3S9Jf7Q19Q1qQ9Gf6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001n0100000020001n0100000020001n0100000020001pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS9KQ25Q26Q1qQ1qQ1qQ87Q87Q87Q18Q19Q1@Q1AQ14fYO2S9LO1S9MQ8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14f\O2S9Nf1O2S9OO2Q1;Q19Q19Q1DQ1OQ9OQ1WQ1?fUO1O1S9PO2O1Q1BQ19Q19Q1DQ1YQ1ZQ9NQ1[O2Q1\O2O1S9QQ1;Q19Q19Q1DQ1^Q1\Q9NO2O1S9RQ1BQ1`Q1`Q1CQ1aQ1bQ1?fUO1O1S9Sf\f0O3S9TQ1gQ1hQ1?fUO1O1S9Uf\f0O3O2S9VQ1aQ1kQ1mQ9SQ9UO3f\f0O3S9WO2Q9TO2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3S9XQ1pQ18Q1qQ1@Q99O1S9YQ8ZQ19Q1qQ1OQ1PQ1QQ9Nf0O2S9ZO2S9[Q2ff\f0Q9Df?f8f=f<f;f:O6S9\fUO4Q19Q1qQ1DQ1OQ9ZQ9PO2O1S9]Q20Q19Q1qQ9QQ1sQ9\Q1tQ1uO1fUQ1vQ1wO1O4Q19Q1qQ9RQ20Q8[Q15Q19Q1qQ1CQ1aQ1bQ1?fVO1O1S9^f]f0O3S9_Q1gQ1hQ1?fVO1O1S9`f]f0O3O2S9af8Q19Q1qQ1aQ1kQ1mQ9^Q9`O3f]f0O3S9bf7Q19Q1qQ9_f6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001S9cn0100000020001n0100000020001n0100000020001pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS9dQ1pQ18Q1qQ25Q26Q1qf1Q25Q1mQ1qf6Q25Q27Q1qf4Q25Q28Q1qf3Q19Q1qQ29Q2:f8O2S9eQ25Q1mQ1qf5Q2<fNQ1vQ1wO1O2S9fQ19Q1qQ2Gf7Q2HQ1mQ2IQ15Q15fWQ1dQ14Q1@Q1AQ14fVO2S9gO1O2S9hO4S9iQ2LO3O2S9jQ2<Q2ufWQ9hQ2vQ1?fPO1fWQ9hO3fPO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S9kQ19Q1qQ1CQ2xQ14f8fUO3Q2Gf5Q2HQ1mQ2IQ15Q15fUQ1dQ14Q1@Q1AQ14fTO2O1O2S9lO4S9mQ2LO3O2O2S9nQ2<Q2}fRfUQ9lQ2OQ2PQ1bQ1?fNO1O1S9oQ1hQ1?fNO1O1S9pQ2HQ1mQ9mQ2~Q2TQ1?fNO1O1S9qQ1AQ14fUO2S9rQ1QQ9rQ1AQ14Q9lO2O2O3O3Q2VQ1?fNO1O1S9sQ2XQ1?fNO1O1S9tQ2ZQ1?fNO1O1S9uQ2\Q1?fNO1O1S9vQ2^Q1?fNO1O1S9wO8fNO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124Q20O3O1pB112Tf5Q1qQ1qQ1qQ87Q87Q87Q18Q19Q9BQ8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14f[O2S9xf1O2S9yO2Q1;Q19Q19Q1DQ1OQ9yQ1WQ1?fTO1O1S9zO2O1Q1BQ19Q19Q1DQ1YQ1ZQ9xQ1[O2Q1\O2O1S9{Q1;Q19Q19Q1DQ1^Q1\Q9xO2O1S9|Q1BQ1`Q1`Q9IQ9JO2Q9GO2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3Q1pQ18Q1qQ9MQ8ZQ19Q1qQ1OQ1PQ1QQ9xf0O2S9}O2Q2ff[f0Q9Df>Q1vQ26O1S9~f<f;f:f9O6S:0fTO4Q19Q1qQ1DQ1OQ9}Q9zO2O1Q20Q19Q1qQ9{Q1sQ:0Q1tQ1uO1fTQ1vQ1wO1O4Q19Q1qQ9|Q20Q8[Q15Q19Q1qQ9Vf8Q19Q1qQ9Wf7Q19Q1qQ9Tf6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001n0100000020001n0100000020001n0100000020001pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS:1Q25Q1mQ1qQ1qQ1qQ87Q87Q87Q18Q19Q9YQ8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14f]O2S:2f1O2S:3O2Q1;Q19Q19Q1DQ1OQ:3Q1WQ1?fVO1O1S:4O2O1Q1BQ19Q19Q1DQ1YQ1ZQ:2Q1[O2Q1\O2O1S:5Q1;Q19Q19Q1DQ1^Q1\Q:2O2O1S:6Q1BQ1`Q1`Q9aQ9bO2Q9_O2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3S:7Q1pQ18Q1qQ1@Q9xO1S:8Q8ZQ19Q1qQ1OQ1PQ1QQ:2f0O2S:9O2S::Q2ff]f0Q9Df@Q9~f8f=f<f;O6S:;fVO4Q19Q1qQ1DQ1OQ:9Q:4O2O1S:<Q20Q19Q1qQ:5Q1sQ:;Q1tQ1uO1fVQ1vQ1wO1O4Q19Q1qQ:6Q20Q8[Q15Q19Q1qQ1CQ1aQ1bQ1?fWO1O1S:=f^f0O3S:>Q1gQ1hQ1?fWO1O1S:?f^f0O3O2S:@f8Q19Q1qQ1aQ1kQ1mQ:=Q:?O3f^f0O3S:Af7Q19Q1qQ:>f6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001S:Bn0100000020001n0100000020001n0100000020001pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS:CQ1pQ18Q1qQ25Q1mQ1qf1Q25Q27Q1qf5Q25Q28Q1qf4Q19Q1qQ29Q2:f9O2S:DQ25Q1mQ1qf6Q2<fOQ1vQ1wO1O2S:EQ19Q1qQ2Gf8Q2HQ1mQ2IQ15Q15fXQ1dQ14Q98O2S:FO4S:GQ2LO3O2S:HQ2<Q2ufXQ:FQ2vQ1?fQO1fXQ:FO3fQO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S:IQ19Q1qQ1CQ2xQ14f9fVO3Q2Gf6Q2HQ1mQ2IQ15Q15fVQ1dQ14Q1@Q9rO1O2S:JO4S:KQ2LO3O2O2S:LQ2<Q2}fSfVQ:JQ2OQ2PQ1bQ1?fOO1O1S:MQ1hQ1?fOO1O1S:NQ2HQ1mQ:KQ2~Q2TQ1?fOO1O1S:OQ9gQ1QQ9gQ1AQ14Q:JO2O2O3O3Q2VQ1?fOO1O1S:PQ2XQ1?fOO1O1S:QQ2ZQ1?fOO1O1S:RQ2\Q1?fOO1O1S:SQ2^Q1?fOO1O1S:TO8fOO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q20O3O1pB112Tf5Q1qQ1qQ1qQ87Q87Q87Q9XQ1pQ18Q1qQ9YQ8ZQ19Q1qQ9[Q2ff\f0Q9Df?Q9~Q2Lf<f;f:O6S:UfUO4Q19Q1qQ9]Q20Q19Q1qQ9QQ1sQ:UQ1tQ1uO1fUQ1vQ1wO1O4Q9cn0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS:VQ25Q27Q1qQ1qQ1qQ87Q87Q87Q18Q19Q:8Q8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14f^O2S:Wf1O2S:XO2Q1;Q19Q19Q1DQ1OQ:XQ1WQ1?fWO1O1S:YO2O1Q1BQ19Q19Q1DQ1YQ1ZQ:WQ1[O2Q1\O2O1S:ZQ1;Q19Q19Q1DQ1^Q1\Q:WO2O1S:[Q1BQ1`Q1`Q:@Q:AO2Q:>O2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3S:\Q1pQ18Q1qQ1@Q9NO1S:]Q8ZQ19Q1qQ1OQ1PQ1QQ:Wf0O2S:^O2S:_Q2ff^f0Q9DfAQ9~Q2Lf>f8f<O6S:`fWO4Q19Q1qQ1DQ1OQ:^Q:YO2O1S:aQ20Q19Q1qQ:ZQ1sQ:`Q1tQ1uO1fWQ1vQ1wO1O4Q19Q1qQ:[Q20Q8[Q15Q19Q1qQ1CQ1aQ1bQ1?fXO1O1S:bf_f0O3S:cQ1gQ1hQ1?fXO1O1S:df_f0O3O2S:ef8Q19Q1qQ1aQ1kQ1mQ:bQ:dO3f_f0O3S:ff7Q19Q1qQ:cf6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001S:gn0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS:hQ1pQ18Q1qQ25Q27Q1qf1Q25Q28Q1qf5Q19Q1qQ29Q2:f:O2S:iQ25Q1mQ1qf7Q2<fPQ1vQ1wO1O2S:jQ19Q1qQ2Gf9Q2HQ1mQ2IQ15Q15fYQ1dQ14Q9BO2S:kO4S:lQ2LO3O2S:mQ2<Q2ufYQ:kQ2vQ1?fRO1fYQ:kO3fRO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S:nQ19Q1qQ1CQ2xQ14f:fWO3Q9jO2S:oQ2<Q2}fTfWQ9hQ2OQ2PQ1bQ1?fPO1O1S:pQ1hQ1?fPO1O1S:qQ2HQ1mQ9iQ2~Q2TQ1?fPO1O1S:rQ97Q1QQ97Q1AQ14Q9hO2O2O3O3Q2VQ1?fPO1O1S:sQ2XQ1?fPO1O1S:tQ2ZQ1?fPO1O1S:uQ2\Q1?fPO1O1S:vQ2^Q1?fPO1O1S:wO8fPO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q20O3O1pB112Tf4Q1qQ1qQ1qQ87Q87Q87Q:7Q1pQ18Q1qQ:8Q8ZQ19Q1qQ::Q2ff]f0Q9Df@Q9~Q2Lf=Q1vQ27O1f;O6S:xfVO4Q19Q1qQ:<Q20Q19Q1qQ:5Q1sQ:xQ1tQ1uO1fVQ1vQ1wO1O4Q:Bn0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS:yQ25Q28Q1qQ1qQ1qQ87Q87Q87Q18Q19Q:]Q8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14f_O2S:zf1O2S:{O2Q1;Q19Q19Q1DQ1OQ:{Q1WQ1?fXO1O1S:|O2O1Q1BQ19Q19Q1DQ1YQ1ZQ:zQ1[O2Q1\O2O1S:}Q1;Q19Q19Q1DQ1^Q1\Q:zO2O1S:~Q1BQ1`Q1`Q:eQ:fO2Q:cO2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3S;0Q1pQ18Q1qQ1@Q:2O1S;1Q8ZQ19Q1qQ1OQ1PQ1QQ:zf0O2S;2O2S;3Q2ff_f0Q9DfBQ9~Q2Lf?Q1vQ27O1f8O6S;4fXO4Q19Q1qQ1DQ1OQ;2Q:|O2O1S;5Q20Q19Q1qQ:}Q1sQ;4Q1tQ1uO1fXQ1vQ1wO1O4Q19Q1qQ:~Q20Q8[Q15Q19Q1qQ1CQ1aQ1bQ1?fYO1O1S;6f`f0O3S;7Q1gQ1hQ1?fYO1O1S;8f`f0O3O2S;9f8Q19Q1qQ1aQ1kQ1mQ;6Q;8O3f`f0O3S;:f7Q19Q1qQ;7f6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001S;;n0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS;<Q1pQ18Q1qQ25Q28Q1qf1Q19Q1qQ29Q2:f;O2S;=Q25Q1mQ1qf8Q2<fQQ1vQ1wO1O2S;>Q19Q1qQ2Gf:Q2HQ1mQ2IQ15Q15fZQ1dQ14Q9MO2S;?O4S;@Q2LO3O2Q2<Q2ufZQ;?Q2vQ1?fSO1fZQ;?O3fSO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S;AQ19Q1qQ1CQ2xQ14f;fXO3Q:HO2S;BQ2<Q2}fUfXQ:FQ2OQ2PQ1bQ1?fQO1O1S;CQ1hQ1?fQO1O1S;DQ2HQ1mQ:GQ2~Q2TQ1?fQO1O1S;EQ9AQ1QQ9AQ1AQ14Q:FO2O2O3O3Q2VQ1?fQO1O1S;FQ2XQ1?fQO1O1S;GQ2ZQ1?fQO1O1S;HQ2\Q1?fQO1O1S;IQ2^Q1?fQO1O1S;JO8fQO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q20O3O1pB112Tf4Q1qQ1qQ1qQ87Q87Q87Q:\Q1pQ18Q1qQ:]Q8ZQ19Q1qQ:_Q2ff^f0Q9DfAQ9~Q2Lf>Q1vQ27O1Q1vQ28O1S;KO6S;LfWO4Q19Q1qQ:aQ20Q19Q1qQ:ZQ1sQ;LQ1tQ1uO1fWQ1vQ1wO1O4Q:gn0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS;MQ:iQ19Q19Q1pQ18Q1qQ19Q1qf0Q25Q1mQ1qf9Q2<fRQ1vQ1wO1O2S;NQ19Q1qQ2Gf;Q2HQ1mQ2IQ15Q15f[Q1dQ14Q9YO2S;OO4Q2LO3O2Q2<Q2uf[Q;OQ2vQ1?fTO1f[Q;OO3fTO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124S;PQ19Q1qQ1CQ2xQ14f<fYO3Q:mO2S;QQ2<Q2}fVfYQ:kQ2OQ2PQ1bQ1?fRO1O1S;RQ1hQ1?fRO1O1S;SQ2HQ1mQ:lQ2~Q2TQ1?fRO1O1S;TQ9LQ1QQ9LQ1AQ14Q:kO2O2O3O3Q2VQ1?fRO1O1S;UQ2XQ1?fRO1O1S;VQ2ZQ1?fRO1O1S;WQ2\Q1?fRO1O1S;XQ2^Q1?fRO1O1S;YO8fRO2O4Q1vQ1wO1O2S;ZQ2>n0100000020100n0100000020101Q20O3O1f0Q25Q1mQ1qQ1qQ1qQ87Q87Q87Q18Q19Q1@Q:WO1S;[Q8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14faO2S;\f1O2S;]O2Q1;Q19Q19Q1DQ1OQ;]Q1WQ1?fZO1O1S;^O2O1Q1BQ19Q19Q1DQ1YQ1ZQ;\Q1[O2Q1\O2O1S;_Q1;Q19Q19Q1DQ1^Q1\Q;\O2O1S;`Q1BQ1`Q1`Q1CQ1aQ1bQ1?fZO1O1S;afaf0O3S;bQ1gQ1hQ1?fZO1O1S;cfaf0O3O2S;dQ1aQ1kQ1mQ;aQ;cO3faf0O3S;eO2Q;bO2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3S;fQ1pQ18Q1qQ1@Q:zO1S;gQ8ZQ19Q1qQ1OQ1PQ1QQ;\f0O2S;hO2S;iQ2ffaf0Q9DfDQ9~Q2Lf8Q1vQ27O1Q;KO6S;jfZO4Q19Q1qQ1DQ1OQ;hQ;^O2O1S;kQ20Q19Q1qQ;_Q1sQ;jQ1tQ1uO1fZQ1vQ1wO1O4Q19Q1qQ;`Q20Q8[Q15Q19Q1qQ1CQ1aQ1bQ1?f[O1O1S;lfbf0O3S;mQ1gQ1hQ1?f[O1O1S;nfbf0O3O2S;of8Q19Q1qQ1aQ1kQ1mQ;lQ;nO3fbf0O3S;pf7Q19Q1qQ;mf6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001S;qn0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS;rQ1pQ18Q1qQ25Q1mQ1qf1Q2<fSQ1vQ1wO1O2S;sQ19Q1qQ2Gf3Q2HQ1mQ2IQ15Q15f\Q1dQ14Q:8O2S;tO4Q2LO3O2Q2<Q2uf\Q;tQ2vQ1?fUO1f\Q;tO3fUO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124Q20O3O1pB112Tf8Q1qQ1qQ1qQ87Q87Q87Q18Q19Q;1Q8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14f`O2S;uf1O2S;vO2Q1;Q19Q19Q1DQ1OQ;vQ1WQ1?fYO1O1S;wO2O1Q1BQ19Q19Q1DQ1YQ1ZQ;uQ1[O2Q1\O2O1S;xQ1;Q19Q19Q1DQ1^Q1\Q;uO2O1S;yQ1BQ1`Q1`Q;9Q;:O2Q;7O2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3S;zQ1pQ18Q1qQ;[Q8ZQ19Q1qQ1OQ1PQ1QQ;uf0O2S;{O2S;|Q2ff`f0Q9DfCQ9~Q2LQ2LQ1vQ27O1Q;KO6S;}fYO4Q19Q1qQ1DQ1OQ;{Q;wO2O1S;~Q20Q19Q1qQ;xQ1sQ;}Q1tQ1uO1fYQ1vQ1wO1O4Q19Q1qQ;yQ20Q8[Q15Q19Q1qQ;df8Q19Q1qQ;ef7Q19Q1qQ;bf6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001S<0n0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SQ18Q1qQ;NQ20O3S<1Q3nQ1qQ;sQ6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ<1O1epB012TS<2Q1mQ6WQ1qQ1qQ1qQ87Q87Q87Q18Q19Q1@Q;\O1Q8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ1AQ14fdO2S<3f1O2S<4O2Q1;Q19Q19Q1DQ1OQ<4Q1WQ1?f]O1O1S<5O2O1Q1BQ19Q19Q1DQ1YQ1ZQ<3Q1[O2Q1\O2O1S<6Q1;Q19Q19Q1DQ1^Q1\Q<3O2O1S<7Q1BQ1`Q1`Q1CQ1aQ1bQ1?f]O1O1S<8fdf0O3S<9Q1gQ1hQ1?f]O1O1S<:fdf0O3O2Q1aQ1kQ1mQ<8Q<:O3fdf0O3O2Q<9O2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3Q1pQ18Q1qQ1@Q1AQ14fbO2S<;O1Q8ZQ19Q1qQ1OQ1PQ1QQ<3f0O2S<<O2Q2ffdf0Q9DfGQ9~Q2LQ2HQ1mf9f8O3S<=Q1vQ27O1Q;KO6S<>f]O4Q19Q1qQ1DQ1OQ<<Q<5O2O1Q20Q19Q1qQ<6Q1sQ<>Q1tQ1uO1f]Q1vQ1wO1O4Q19Q1qQ<7Q20Q8[Q15Q19Q1qQ1CQ1aQ1bQ1?f^O1O1S<?fef0O3S<@Q1gQ1hQ1?f^O1O1S<Afef0O3O2f8Q19Q1qQ1aQ1kQ1mQ<?Q<AO3fef0O3f7Q19Q1qQ<@f6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001n0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SS<BQ2GQ2HQ1mf2f1O3Q2HQ1mQ2IQ15Q15f]Q1dQ14Q:]O2O4Q2LO3O2Q19Q19Q1pQ18Q1qQ19Q1qf0Q2<Q2uf_Q1dQ14Q;[O2S<CQ2vQ1?fXO1f_Q<CO3fXO4Q1vQ1wO1O2S<DQ2>n0100000020100Q20O3O1f0Q18Q1qQ2<Q2uf^Q1dQ14Q;1O2S<EQ2vQ1?fWO1f^Q<EO3fWO4Q1vQ1wO1O2Q20O3S<FQ3nQ1qQ<DQ6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ<FO1eQ6wn0112>01020100pB212>pB012TpB0128pB0123f1f0O2n10112401020121123124f1O1S<GQ;BQ19Q19Q1pQ18Q1qQ19Q1qf0Q2<Q2}fWfZQ;?Q2OQ2PQ9>Q9@Q2HQ1mQ;@Q2~Q2TQ1?fSO1O1S<HQ99Q1QQ99Q1AQ14Q;?O2O2O3O3Q2VQ1?fSO1O1S<IQ2XQ1?fSO1O1S<JQ2ZQ1?fSO1O1S<KQ2\Q1?fSO1O1S<LQ2^Q1?fSO1O1S<MO8fSO2O4Q1vQ1wO1O2S<NQ2>n0100000020100Q20O3O1f0Q18Q1qQ;ZQ20O3S<OQ3nQ1qQ<NQ6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ<OO1eQ6wn0112>01020100pB212>n0112>01020101pB212>pB012TQ28Q6XQ1qQ1qQ1qQ87Q87Q87Q18Q19Q;gQ8ZQ8[Q15Q19Q19Q1OQ1PQ1QQ<;f1O2S<PO2Q1;Q19Q19Q1DQ1OQ<PQ1WQ1?f[O1O1S<QO2O1Q1BQ19Q19Q1DQ1YQ1ZQ<;Q1[O2Q1\O2O1S<RQ1;Q19Q19Q1DQ1^Q1\Q<;O2O1S<SQ1BQ1`Q1`Q;oQ;pO2Q;mO2n0100000020001n0100000020001n0100000020001n0100000020001pB212LpB212MQ1;O3Q1pQ18Q1qQ1@Q;uO1Q8ZQ19Q1qQ1OQ1PQ1QQ<;f0O2S<TO2Q2ffbf0Q9DfEQ9~Q2LfBQ1vQ27O1Q2HQ28f9f8O3O6S<Uf[O4Q19Q1qQ1DQ1OQ<TQ<QO2O1Q20Q19Q1qQ<RQ1sQ<UQ1tQ1uO1f[Q1vQ1wO1O4Q19Q1qQ<SQ20Q8[Q15Q19Q1qQ1CQ1aQ1bQ1?f\O1O1S<Vfcf0O3S<WQ1gQ1hQ1?f\O1O1S<Xfcf0O3O2f8Q19Q1qQ1aQ1kQ1mQ<VQ<XO3fcf0O3f7Q19Q1qQ<Wf6Q20n0100000020000n0100000020000n0100000020001pB212Ln0100000020001n0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SQ6wpB012TpB0125pB0123f1f0O2S<Yn10112401020121123124f0O1pB012TQ27Q25Q27O1Q1qQ1qQ1qQ87Q87Q87Q;fQ1pQ18Q1qQ;gQ8ZQ19Q1qQ;iQ2ffaf0Q9DfDQ9~Q2LfAQ2HQ27f9f8O3f?O6S<ZfZO4Q19Q1qQ;kQ20Q19Q1qQ;_Q1sQ<ZQ1tQ1uO1fZQ1vQ1wO1O4Q;qn0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SQ6wpB012TpB0126pB0127f1f0O2S<[n1011240102012112F124f0O1pB012TQ1mQ6WQ1qQ1qQ1qQ87Q87Q87Q;zQ1pQ18Q1qQ;[Q8ZQ19Q1qQ;|Q2ff`f0Q9DfCQ9~Q<=f@f?f>O6S<\fYO4Q19Q1qQ;~Q20Q19Q1qQ;xQ1sQ<\Q1tQ1uO1fYQ1vQ1wO1O4Q<0n0100000020101n0100000020001n0100000020101pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SQ6wpB012TpB012=pB0123f1f0O2S<]n10112401020121123124f0O1pB012TQ26Q6VQ1qQ1qQ1qQ87Q87Q87Q;0Q1pQ18Q1qQ;1Q8ZQ19Q1qQ;3Q2ff_f0Q9DfBQ2HQ26f9f8O3f@f?f>f=O6S<^fXO4Q19Q1qQ;5Q20Q19Q1qQ:}Q1sQ<^Q1tQ1uO1fXQ1vQ1wO1O4Q;;n0100000020001n0100000020001n0100000020001pB212MQ20O3O1pB1000pB1000pB1000pB1000pB112QpB112RpB112SQ6wpB012TpB0129pB0123f1f0O2S<_n10112401020121123124f0O1pB012TpB0125pB0126pB0128pB012=pB0129pB012Hf5f4f3f2f1f0O6n0112I01016112H12912=128126125f1O1Q16Q96Q1pQ18Q1qQ16Q1qf1Q8xn0112:00016112;12912=12<126125Q20O3O1pB112Tf@Q15Q6VQ6WQ6WQ25Q27O1Q6XQ9KQ25Q26Q9dQ1pQ18Q1qQ25Q26Q1qf1Q25Q1mQ1qf6Q25Q27Q1qf4Q25Q28Q1qf3Q19Q1qQ9eQ25Q1mQ1qf5Q9fQ2>n10112<00020020123124Q19Q1qQ9nQ2<Q2NfRfUQ9lQ2OQ2PQ9oQ2HQ1mQ9mQ9pO3Q2HQ1mQ9mQ9qO3Q9sQ9tQ9uQ9vQ9wO8fNO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124Q20O3O1pB112Tf5Q:1Q25Q1mQ:CQ1pQ18Q1qQ25Q1mQ1qf1Q25Q27Q1qf5Q25Q28Q1qf4Q19Q1qQ:DQ25Q1mQ1qf6Q:EQ2>n10112<00020020123124Q19Q1qQ:LQ2<Q2NfSfVQ:JQ2OQ2PQ:MQ2HQ1mQ:KQ:NO3Q2HQ1mQ:KQ:OO3Q:PQ:QQ:RQ:SQ:TO8fOO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q20O3O1pB112Tf5Q:VQ25Q27Q:hQ1pQ18Q1qQ25Q27Q1qf1Q25Q28Q1qf5Q19Q1qQ:iQ25Q1mQ1qf7Q:jQ2>n10112<00020020123124Q19Q1qQ:oQ2<Q2NfTfWQ9hQ2OQ2PQ:pQ2HQ1mQ9iQ:qO3Q2HQ1mQ9iQ:rO3Q:sQ:tQ:uQ:vQ:wO8fPO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q20O3O1pB112Tf4Q:yQ25Q28Q;<Q1pQ18Q1qQ25Q28Q1qf1Q19Q1qQ;=Q25Q1mQ1qf8Q;>Q2>n10112<00020020123124Q19Q1qQ;BQ2<Q2NfUfXQ:FQ2OQ2PQ;CQ2HQ1mQ:GQ;DO3Q2HQ1mQ:GQ;EO3Q;FQ;GQ;HQ;IQ;JO8fQO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q20O3O1pB112Tf4Q;MQ:iQ19Q19Q1pQ18Q1qQ19Q1qf0Q25Q1mQ1qf9Q;NQ2>n10112<00020020123124Q19Q1qQ;QQ2<Q2NfVfYQ:kQ2OQ2PQ;RQ2HQ1mQ:lQ;SO3Q2HQ1mQ:lQ;TO3Q;UQ;VQ;WQ;XQ;YO8fRO2O4Q1vQ1wO1O2S<`Q2>n0100000020100n0100000020001Q20O3O1f0Q25Q1mQ;rQ1pQ18Q1qQ25Q1mQ1qf1Q;sQ2>n10112<00020020123124Q20O3O1pB112Tf8Q<2Q1mQ6WQ<BQ6wpB012TpB0128pB0123f1f0O2n10112401020121123124f1O1Q;BQ19Q19Q1pQ18Q1qQ19Q1qf0Q2<Q2NfWfZQ;?Q2OQ2PQ9>Q2HQ1mQ;@Q9@O3Q2HQ1mQ;@Q<HO3Q<IQ<JQ<KQ<LQ<MO8fSO2O4Q1vQ1wO1O2S<aQ2>n0100000020100Q20O3O1f0Q18Q1qQ<`Q20O3S<bQ3nQ1qQ<aQ6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ<bO1eQ6wn0112>01020100pB212>n0112>01020101pB212>pB012TQ<Yn10112401020121123124f0O1pB012TQ<[n1011240102012112F124f0O1pB012TQ<]n10112401020121123124f0O1pB012TQ<_n10112401020121123124f0O1pB012TpB0125pB0126pB0128pB012=pB0129pB012Hf5f4f3f2f1f0O6n0112I01016112H12912=128126125f1O1Q16Q96Q1pQ18Q1qQ16Q1qf1Q8zn0112:00016112;12912=12<126125Q20O3O1pB112Tf@Q15Q6VQ6WQ6WQ25Q27O1Q6XQ9KQ25Q26Q9dQ1pQ18Q1qQ25Q26Q1qf1Q25Q1mQ1qf6Q25Q27Q1qf4Q25Q28Q1qf3Q19Q1qQ9eQ9kQ19Q1qQ9nQ2<Q2}fRfUQ9lQ2OQ34Q1?fNO1fUQ9lO3fNO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124Q20O3O1pB112Tf5Q:1Q25Q1mQ:CQ1pQ18Q1qQ25Q1mQ1qf1Q25Q27Q1qf5Q25Q28Q1qf4Q19Q1qQ:DQ:IQ19Q1qQ:LQ2<Q2}fSfVQ:JQ2OQ34Q1?fOO1fVQ:JO3fOO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q20O3O1pB112Tf5Q:VQ25Q27Q:hQ1pQ18Q1qQ25Q27Q1qf1Q25Q28Q1qf5Q19Q1qQ:iQ:nQ19Q1qQ:oQ2<Q2}fTfWQ9hQ2OQ34Q1?fPO1fWQ9hO3fPO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q20O3O1pB112Tf4Q:yQ25Q28Q;<Q1pQ18Q1qQ25Q28Q1qf1Q19Q1qQ;=Q;AQ19Q1qQ;BQ2<Q2}fUfXQ:FQ2OQ34Q1?fQO1fXQ:FO3fQO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020101Q2>n10112500020120123124Q20O3O1pB112Tf4Q;MQ:iQ19Q19Q1pQ18Q1qQ19Q1qf0Q;PQ19Q1qQ;QQ2<Q2}fVfYQ:kQ2OQ34Q1?fRO1fYQ:kO3fRO2O4Q1vQ1wO1O2S<cQ2>n0100000020100n0100000020101Q20O3O1f0Q<GQ;BQ19Q19Q1pQ18Q1qQ19Q1qf0Q2<Q2}fWfZQ;?Q2OQ34Q1?fSO1fZQ;?O3fSO2O4Q1vQ1wO1O2S<dQ2>n0100000020100Q20O3O1f0Q18Q1qQ<cQ20O3S<eQ3nQ1qQ<dQ6uQ3tQ20f0O6Q3qQ3upB212ApB012BQ1pQ<eO1eQ6wn0112>01020100pB212>n0112>01020101pB212>pB012TQ<Yn10112401020121123124f0O1pB012TQ<[n1011240102012112F124f0O1pB012TQ<]n10112401020121123124f0O1pB012TQ<_n10112401020121123124f0O1pB012TpB0125pB0126pB0128pB012=pB0129pB012Hf5f4f3f2f1f0O6n0112I01016112H12912=128126125f1O1O6Q7;Q18Q1qQ19Q1qQ35fEfDfBO3Q19Q1qQ8bQ2ffGQ75fAf@O4S<fQ19Q1qQ8cQ20Q19Q1qQ8dQ1sfAQ1tQ1uO1f@Q1vQ1wO1O4S<gQ19Q1qQ8eQ20Q19Q1qQ8gQ16Q1qfAQ25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q25Q1mQ1qf2Q2<fFQ1vQ1wO1O2S<hQ19Q1qQ2Gf4Q2HQ1mQ2IQ15Q15fOQ6oO4Q2LO3O2Q2<Q2ufOQ6oQ2vQ1?fHO1fOQ6oO3fHO4Q1vQ1wO1O2Q2>n0100000020100n10112<00020021123124Q2>n10112200020120123124S<iQ25Q1mQ1qf2Q19Q1qQ1CQ1CQ2xQ14f5fMO3S<jQ2Gf3Q2HQ1mQ2IQ15Q15fMQ8AO4S<kQ2LO3S<lO2O2S<mQ38fJfFfMQ8AO4O2Q2<Q2}fJfMQ8AQ2OQ39Q1?fFO1fMQ8AO3fFO2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q19Q1qQ8hQ16Q1qfAQ25Q26Q1qf4Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf3Q<hQ2>n10112200020020123124Q19Q1qQ1CQ<mQ2EfJfFQ8=O3O2Q2<Q2NfJfMQ8AQ2OQ2PQ8@Q2HQ1mQ<kQ8CO3S<nQ2TQ1?fFO1O1S<oQ2VQ1?fFO1O1S<pQ2XQ1?fFO1O1S<qQ2ZQ1?fFO1O1S<rQ2\Q1?fFO1O1S<sQ2^Q1?fFO1O1S<tO8fFO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112800020120123124Q2>n10112900020120123124n0112:00016112;129122128126125S<uQ19Q1qQ8fQ16Q1qfAQ25Q26Q1qf4Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q<iQ25Q1mQ1qf2Q19Q1qQ1CQ<mQ3;fJfFfMQ8AO4O2Q2<Q2}fJfMQ8AQ2OQ3<Q1?fFO1fMQ8AO3fFO2O4Q1vQ1wO1O2Q2>n0100000020100Q2>n10112<00020120123124n0100000020101Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112900020120123124n0112:00016112;12912212<126125Q20n0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3=fEfDfBO3Q19Q1qQ8bQ<fQ19Q1qQ8cQ20Q19Q1qQ8dQ<gQ19Q1qQ8eQ20Q19Q1qQ8hQ16Q1qfAQ25Q26Q1qf4Q25Q1mQ1qf3Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ2;Q25Q1mQ1qf2Q<hQ2>n10112<00020020123124Q19Q1qQ1CQ<jQ2Gf2Q<lO2O2Q2<Q2NfJfMQ8AQ2OQ2PQ8@Q<nQ2HQ1mQ<kQ<oO3Q<pQ<qQ<rQ<sQ<tO8fFO2O4Q1vQ1wO1O2Q2>n0100000020100n0100000020001Q2>n10112500020120123124Q2>n10112600020120127124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=12<126125Q16Q1qfAQ25Q26Q1qf4Q25Q1mQ1qf3Q25Q1mQ1qf2Q25Q27Q1qf1Q25Q28Q1qf0Q19Q1qQ3>Q<hQ2>n0100000020000Q2>n10112500020020123124Q2>n10112600020020127124Q2>n10112800020120123124Q2>n10112=00020120123124Q2>n10112900020120123124n0112:00016112;12912=128126125S<vn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q19Q1qQ3@fEfDfBO3Q19Q1qQ8bQ<fQ19Q1qQ8cQ20Q19Q1qQ8dQ<gQ19Q1qQ8eQ20Q19Q1qQ8hQ<uQ<vn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q20n0100000020100n0100000020101n0100000020101Q20O3S<wQ8LpB012AQ1pQ<wO1epB012Bn0112>01020101pB212>pB212TpB012CpB012Kn0112>01020101f0f2O2pB212KpB212>pB012CpB012Dn0112>01020101f0f6O2pB212DpB212>n0112>01020001pB212>Q18Q19Q19Q19Q1DQ1;O1Q1BQ3on0100000020001Q1;O3Q1pQ18Q1qQ19Q1qQ1DQ1;O1Q3xQ4Zn0100000020001Q20O3O1pB1000eQ7;Q18Q1qQ3xQ20O3S<xQ8LpB012AQ1pQ<xO1epB012BQ18Q19Q19Q19Q1DQ1BO1Q1BQ3on0100000020001Q1;O3Q1pQ18Q1qQ19Q1qQ1DQ1BO1Q3xQ4Zn0100000020001Q20O3O1pB1000en0112>01020101pB212>Q18Q19Q19Q19Q1DQ1;O1Q1;Q1on0100000020001Q1;O3Q1pQ18Q1qQ19Q1qQ1DQ1;O1Q1xQ3An0100000020001Q20O3O1pB1000eQ6RQ5if5Q1tQ1uO1f4Q1vQ1wO1O4pB012JQ18Q19Q19Q19Q1DQ1BO1Q1;Q1on0100000020001Q1;O3Q1pQ18Q1qQ19Q1qQ1DQ1BO1Q1xQ3An0100000020001Q20O3O1pB1000en0112>01020101pB212>Q18Q19Q1CQ1DQ1BO1Q3HO2Q1;O3Q3vpB1000en0112>01020101pB212>Q18Q19g05k<f8f7f6f5f4f3Q1?f1O1O7Q1;O3Q1pQ18Q1qg05laf9f8f7f6f5f4f3f2O8Q20O3O1pB1000epB012CpB012FpB012:i2U3offpB012Ui2V2fdpB012Vi2W5flagspB012Wi2X4protpB012Xi2Y3lenpB012Yi2Z4addrpB012Zo").
Qed.

Lemma mmap_safe_noreserve : forall addr len prot flags fd off h,
  mmap_safe_b addr len prot flags fd off h = true -> mmap_noreserve_b flags = false.
Proof.
  intros. unfold mmap_safe_b in H. destruct (mmap_noreserve_b flags); [discriminate|reflexivity].
Qed.

Lemma strip_id : forall eff, eff_copyins eff = [] -> strip eff = eff.
Proof. intros [r ws zs us cs ci] H. cbn in H. subst. reflexivity. Qed.

Lemma mm_facts : forall ms mo n i x8 (chk : resp -> check_result),
  node_input n = Some i ->
  (forall eff mo' evs, nstep n mo eff mo' evs <->
     (evs = [] /\ (syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff))) ->
  ms_svc_pending ms = Some x8 -> minv mo -> m_halted mo = None ->
  in_sysno (sys_input segs ms x8) = in_sysno i -> in_arg (sys_input segs ms x8) 0 = in_arg i 0 ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo = chk eff) ->
  (forall eff, check_syscall i eff mo = chk eff) ->
  (forall eff, chk eff <> CheckUnmodeled) ->
  (forall eff mo' evs, chk eff = CheckOk mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = []) ->
  node_facts_fo segs ms mo n.
Proof.
  intros ms mo n i x8 chk Hi Hn Hsvc Hminv Hh Hno Ha0 Hc1 Hc2 Hnu Hshape.
  assert (Hsp : forall eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff
                            <-> spurious_refusal_cfg alloc_forced_cfg i mo eff).
  { intros eff. apply spurious_iff_of_checks; [exact Hno | exact Ha0 |]. intros e. rewrite Hc1, Hc2. reflexivity. }
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hs0 Hns. apply check_syscall_ok_iff in Hs0. rewrite Hc1 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (_ & -> & Hci). rewrite (strip_id _ Hci).
    apply Hn. split; [reflexivity|]. split.
    + apply check_syscall_ok_iff. rewrite Hc2. exact Hs0.
    + intros Hs. apply Hns. apply Hsp. exact Hs.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [Hs0 Hnsp]]. apply check_syscall_ok_iff in Hs0. rewrite Hc2 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (_ & _ & Hci). exists rsp. split; [apply strip_id; exact Hci|]. split.
    + apply check_syscall_ok_iff. rewrite Hc1. exact Hs0.
    + intros Hs. apply Hnsp. apply Hsp. exact Hs.
  - intros Hs0. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hs0. rewrite Hc1 in Hs0.
    exact (Hnu _ Hs0).
  - intros eff mo' evs Hs0. apply check_syscall_ok_iff in Hs0. rewrite Hc1 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (Hv & _ & _). destruct Hv as (_ & _ & -> & _). exact Hh.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [Hs0 _]]. apply check_syscall_ok_iff in Hs0. rewrite Hc2 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (Hv & _ & _). split.
    + destruct Hv as (_ & _ & -> & _). exact Hh.
    + eapply minv_vm_only; eassumption.
Qed.

Lemma brk_facts : forall ms mo req,
  at_node segs (NBrk req) ms -> minv mo -> m_halted mo = None -> nsafe (NBrk req) mo -> node_facts_fo segs ms mo (NBrk req).
Proof.
  intros ms mo req (Hsvc & Ha0) Hminv Hh _.
  eapply (mm_facts ms mo (NBrk req) _ _ (fun eff => check_brk (Z_to_bv 64 req) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_brk. rewrite Ha0. reflexivity.
  - intros eff. dispatch_pure check_syscall_brk. reflexivity.
  - intros [r ws zs us cs ci]. unfold check_brk. destruct ws; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate]. destruct (_ && _); discriminate.
  - intros eff mo' evs. apply check_brk_shape.
Qed.

Lemma mmap_facts : forall ms mo addr len prot flags,
  at_node segs (NMmap addr len prot flags) ms -> minv mo -> m_halted mo = None -> nsafe (NMmap addr len prot flags) mo ->
  node_facts_fo segs ms mo (NMmap addr len prot flags).
Proof.
  intros ms mo addr len prot flags (Hsvc & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5) Hminv Hh Hsafe.
  pose proof (mmap_safe_noreserve _ _ _ _ _ _ _ (proj1 Hsafe)) as Hnr.
  eapply (mm_facts ms mo (NMmap addr len prot flags) _ _
            (fun eff => check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                                   (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_mmap. rewrite Ha0, Ha1, Ha2, Ha3, Ha4, Ha5. reflexivity.
  - intros eff. dispatch_pure check_syscall_mmap. reflexivity.
  - intros eff. exact (mmap_safe_no_unmodeled _ _ _ _ _ _ eff mo (proj2 Hsafe) (proj1 Hsafe)).
  - intros eff mo' evs. apply check_mmap_shape. exact Hnr.
Qed.

Lemma munmap_facts : forall ms mo addr len,
  at_node segs (NMunmap addr len) ms -> minv mo -> m_halted mo = None -> nsafe (NMunmap addr len) mo ->
  node_facts_fo segs ms mo (NMunmap addr len).
Proof.
  intros ms mo addr len (Hsvc & Ha0 & Ha1) Hminv Hh Hsafe.
  eapply (mm_facts ms mo (NMunmap addr len) _ _
            (fun eff => check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_munmap. rewrite Ha0, Ha1. reflexivity.
  - intros eff. dispatch_pure check_syscall_munmap. reflexivity.
  - intros eff. apply munmap_safe_no_unmodeled. exact Hsafe.
  - intros eff mo' evs. apply check_munmap_shape.
Qed.

Lemma mprotect_facts : forall ms mo addr len prot,
  at_node segs (NMprotect addr len prot) ms -> minv mo -> m_halted mo = None -> nsafe (NMprotect addr len prot) mo ->
  node_facts_fo segs ms mo (NMprotect addr len prot).
Proof.
  intros ms mo addr len prot (Hsvc & Ha0 & Ha1 & Ha2) Hminv Hh [Hsafe Hv].
  eapply (mm_facts ms mo (NMprotect addr len prot) _ _
            (fun eff => check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_mprotect. rewrite Ha0, Ha1, Ha2. reflexivity.
  - intros eff. dispatch_pure check_syscall_mprotect. reflexivity.
  - intros eff. apply mprotect_safe_no_unmodeled; [exact Hsafe | exact Hv].
  - intros eff mo' evs. apply check_mprotect_shape.
Qed.

End PerNode5.

(** The allocation nodes read through their checkers.  Since the forced-only port the node relation also
    says the outcome is not a spurious refusal of the node's input ([munmap] injects nothing, so its
    reading is unchanged). *)
Lemma nstep_brk_iff : forall req mo eff mo' evs,
  nstep (NBrk req) mo eff mo' evs <->
  (check_brk (Z_to_bv 64 req) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 214 [Z_to_bv 64 req]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_brk.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_brk_shape _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mmap_iff : forall addr len prot flags mo eff mo' evs,
  mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  nstep (NMmap addr len prot flags) mo eff mo' evs <->
  (check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
              (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                           Z_to_bv 64 (-1); Z_to_bv 64 0]) mo eff).
Proof.
  intros until evs; intros Hnr. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mmap.
  split; [tauto|]. intros [H Hns].
  split; [exact (proj1 (proj2 (check_mmap_shape _ _ _ _ _ _ _ _ _ _ Hnr H)))| auto].
Qed.

Lemma nstep_munmap_iff : forall addr len mo eff mo' evs,
  nstep (NMunmap addr len) mo eff mo' evs <->
  (check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_munmap.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_munmap_shape _ _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mprotect_iff : forall addr len prot mo eff mo' evs,
  nstep (NMprotect addr len prot) mo eff mo' evs <->
  (check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mprotect.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_mprotect_shape _ _ _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mm_vm_only : forall n mo eff mo' evs,
  match n with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
             | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
  nstep n mo eff mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = [].
Proof.
  ltac2:(KReplay.run1 (kr_t_Nodes ()) [] "p%1p%2p'2g05mgS10g021gS11g02HFS12Q11g0000S13g02;ZS14O1Q10p-0f4g01>^S15Q15Q15Q15Q15Q15Q15g018fS16g00>;S17g00S8S18g056QS19g00?2S1:g0039S1;g003WS1<Q1<Q1<Q1<Q1<Q1<g004<S1=O1O1O1S1>O1O1O1O1S1?f0O2O1g00_ES1@O3S1AQ16Q16i201ni212fdi224bufsi234pathi243bufi255counti263reqi274codei284addri293leni2:4proti2;5flagsn01120000;20121122101233012112412510121201211260010127101264012812912:12;201281293012812912:g02P4S1Bf5f4f3f2f1O5Q10Q10p-0f0Q15Q15Q15Q15Q15Q15Q15Q16Q1AQ16Q16n01120000;20121122101233012112412510121201211260010127101264012812912:12;201281293012812912:Q1Bf1f7f6f5f4O5g00=`S1Cg05oGS1Df8f6O2Q1CQ17Q13Q14O1f5g00Y=S1EQ14O1O3Q17Q13g008[g002VS1FQ1?O1S1Gg00H2O2S1HO1S1Ig060hS1Jf7O1Q1EQ1HO1S1KO3O2O2i2<1HpB112<i2=2HnpB112=f6g009]S1LQ13Q13Q1FQ1;Q1>O1O1O1S1MO1Q15Q1Bg04QGf2f1O2f:f9f8f7O5g01?;S1NQ1CQ1Df;f9O2Q1CQ17Q13Q14O1f8Q1EQ14O1O3Q17Q1IQ1Jf:O1Q1KO3O2O2f1O2S1OpB012<pB012=pB0122pB0121f1f0O2Q1MQ15Q1Bg02XSf1O1f8f7f6f5O5Q1NQ1CQ1Df9f7O2Q1CQ17Q13Q14O1f6Q1EQ14O1O3Q17Q1IQ1Jf8O1Q1KO3O2O2S1Pf1O2S1QpB012<pB012=pB0123f0O1Q1LQ1LQ1LQ15Q1Bg03hOf3f2f1O3f<f;f:f9O5Q1NQ1CQ1Df=f;O2Q1CQ17Q13Q14O1f:Q1EQ14O1O3Q17Q1IQ1Jf<O1Q1KO3O2O2f1O2pB012<pB012=pB0125pB0124pB0121f2f1f0O3Q1LQ15Q1Bg061bf1O1f8f7f6f5O5Q1QpB012<pB012=pB0121f0O1Q1LQ1LQ15Q1Bg063Bf2f1O2f:f9f8f7O5Q1OpB012<pB012=pB0126pB0121f1f0O2Q15Q1Bg024>f6f5f4f3O5Q1NQ1CQ1Df7f5O2Q1CQ17Q13Q14O1f4Q1EQ14O1O3Q17Q1IQ1Jf6O1Q1KO3O2O2f1O2pB012<pB012=Q1LQ15Q1Bg064bf1O1f8f7f6f5O5Q1NQ1Pf0O2pB012<pB012=pB0127f0O1Q1LQ16Q1Bg066BS1Rf1O1f8f7f6f5O5Q1LQ11Q12Q11Q13Q14O1Q1CQ1BQ1Rf4O1f3f2f1f0O5Q1CQ17g05C6S1Sg067bS1TQ1:Q1?f5O2S1Uf3f4O3g05IQS1Vf2f1O2S1WO3g01FJS1Xg068gS1Yg069hS1Zg06;RS1[g007aS1\Q1<g007<S1]Q1]Q1<Q1]Q1<Q1]Q1=O1O1O1S1^O1O1O1S1_O1O1S1`g00NQS1aQ1GQ1UQ1EQ1GO1S1bO3S1cO2f4f3O4O1O2pB1000S1dQ1CQ17Q1SQ1TQ1:Q1?f4O2S1ef2f3O3Q1Vf1f0O2S1fO3Q1XQ1YQ1ZQ1[Q1`Q1aQ1GQ1eQ1bO3S1gO2S1hf3f2O4O1O2Q1BQ1Rf5O1f4f3f2f1O5S1ipB1000Q1iQ1CQ17Q1SQ1TQ1:Q1?f6O2S1jf4f5O3Q1Vf3f2O2S1kO3Q1XQ1YQ1ZQ1[Q1`Q1aQ1GQ1jQ1bO3S1lO2f5f4O4O1O2pB1000g06=6f4f3f2f1f0O5f1n2111000010120000000i2>3evspB012>i2?3mo'pB012?i2@3effpB012@i2A2mopB012ApB0126Q1LQ11Q12Q11Q13Q14O1Q1dpB112>pB112?pB112@pB112ApB1126f0f3f:f9f8f7f1O6Q1CQ17Q1SQ1TQ1:Q1?f3O2S1mf9f:O3Q1Vf8f7O2O3Q1XQ1YQ1ZQ1[Q1`Q1aQ1GQ1mQ1bO3S1nO2f:f9O4O1O2Q1CQ17Q1SQ1TQ1ef:f;O3Q1Vf9f8O2O3Q1XQ1YQ1ZQ1hf;f:O4O1Q1CQ1Df<f:O2Q1CQ17Q13Q14O1f9Q1EQ14O1O3Q17Q1IQ1Jf;O1Q1KO3O2O2f0Q17Q1SQ1TQ1jf<f=O3Q1Vf;f:O2S1oO3Q1XQ1YQ1ZQ1[Q1`Q1aQ1GQ1:Q1?f7O2S1pQ1bO3S1qO2f>f=O4O1g06>]Q1:Q1?f8O2S1rf>f?f=f<f1O6i2B2_HpB012BpB012<f1f0O2n2011000010121000000pB212<i2C2H0pB212CpB012<pB012=pB0126f0O1Q1LQ1LQ1LQ1LQ1AQ1Bg06@FS1sf4f3f2f1O4f>f=f<f;O5Q1LQ1LQ1LQ1LQ11Q12Q11Q13Q14O1Q17Q18Q19Q1eO1Q1@O3S1tQ1CQ1BQ1sf8f7f6f5O4f4f3f2f1O5Q1CQ17Q1Sg05laS1uQ1:Q1?f9O2S1vQ1rQ1pQ1jQ1:Q1?g010VQ1=O1O2S1wQ1:Q1?g00GTO2S1xf4f5O8Q1kO3Q1XQ1YQ1ZQ1[Q1\Q1<Q1]Q1]Q1]Q1^O1O1O1O1O1S1yQ1aQ1GQ1vQ1aQ1GQ1rQ1aQ1GQ1pQ1aQ1GQ1jQ1aQ1GQ1wQ1aQ1GQ1xQ1bO3O3S1zO3O3O3O3O2f5f4O4O1O2pB1000S1{Q1CQ17Q1SQ1uQ1rQ1pQ1jQ1UQ1wQ1xf3f4O8Q1WO3Q1XQ1YQ1ZQ1[Q1yQ1aQ1GQ1rQ1aQ1GQ1pQ1aQ1GQ1jQ1aQ1GQ1UQ1zO3O3O3O3O2f4f3O4O1O2Q1BQ1sf9f8f7f6O4f5f4f3f2O5S1|pB1000Q1|Q1CQ17Q1SQ1uQ1:Q1?f:O2S1}Q1vQ1rQ1pQ1wQ1xf5f6O8Q1Vf4f3O2O3Q1XQ1YQ1ZQ1[Q1yQ1aQ1GQ1}Q1aQ1GQ1vQ1aQ1GQ1rQ1aQ1GQ1pQ1zO3O3O3O3O2S1~f6f5O4O1O2pB1000g06Aff8f7f6f5f4f3f2f1f0O9f1n2111000010120000000pB0000pB012>pB012?pB012@pB012ApB012;pB012:pB0129pB0128Q1LQ1LQ1LQ1LQ11Q12Q11Q13Q14O1Q1tQ1{pB1000pB112>pB112?pB112@pB112ApB112;pB112:pB1129pB1128f0f6f5f4f3f@f?f>f=f2f1O:Q1CQ17Q1SQ1uQ1jQ1UQ1eQ1mQ1wQ1xf?f@O8Q1Vf>f=O2O3Q1XQ1YQ1ZQ1[Q1yQ1aQ1GQ1jQ1aQ1GQ1UQ1aQ1GQ1eQ1aQ1GQ1mQ1zO3O3O3O3O2f@f?O4O1O2Q1CQ17Q1SQ1uQ1pQ1jQ1UQ1eQ1wQ1xf@fAO8Q1Vf?f>O2S20O3Q1XQ1YQ1ZQ1[Q1yQ1aQ1GQ1pQ1aQ1GQ1jQ1aQ1GQ1UQ1aQ1GQ1eQ1zO3O3O3O3O2fAf@O4O1Q1CQ1DfBf@O2Q1CQ17Q13Q14O1f?Q1EQ14O1O3Q17Q1IQ1JfAO1Q1KO3O2O2f0Q17Q1SQ1uQ1vQ1rQ1pQ1jQ1wQ1xfBfCO8Q1VfAf@O2O3Q1XQ1YQ1ZQ1~fDfCO4O1g06CNQ1:Q1?f;O2Q1}Q1vQ1rQ1wQ1xfDfEfCfBf7f1O<pB012BpB012<f1f0O2n2111000010121000000pB212<pB212CpB012<pB012=pB012;pB012:pB0129pB0128f3f2f1f0O4Q1LQ1LQ16Q1Bg06E8S21f2f1O2f:f9f8f7O5Q1LQ1LQ11Q12Q11Q13Q14O1Q1CQ1BQ21f5f4O2f3f2f1f0O5Q1CQ17Q1Sg06FXS22Q1jQ1Uf3f4O4Q1WO3Q1XQ1YQ1ZQ1[Q1\Q1]Q1_O1O1S23Q1aQ1GQ1jQ1cO3S24O2f4f3O4O1O2pB1000S25Q1CQ17Q1SQ22Q1UQ1ef2f3O4Q1fO3Q1XQ1YQ1ZQ1[Q23Q1aQ1GQ1UQ1gO3S26O2S27f3f2O4O1O2Q1BQ21f6f5O2f4f3f2f1O5S28pB1000Q28Q1CQ17Q1SQ22Q1pQ1jf4f5O4Q1kO3Q1XQ1YQ1ZQ1[Q23Q1aQ1GQ1pQ1lO3S29O2f5f4O4O1O2pB1000g06G`f5f4f3f2f1f0O6f1n2111000010120000000pB012>pB012?pB012@pB012ApB0129pB0128Q1LQ1LQ11Q12Q11Q13Q14O1Q25pB112>pB112?pB112@pB112ApB1129pB1128f0f4f3f<f;f:f9f1O7Q1CQ17Q1SQ22Q1eQ1mf;f<O4Q1Vf:f9O2O3Q1XQ1YQ1ZQ1[Q23Q1aQ1GQ1eQ1nO3S2:O2f<f;O4O1O2Q1CQ17Q1SQ22Q1UQ1ef<f=O4Q1oO3Q1XQ1YQ1ZQ27f=f<O4O1Q1CQ1Df>f<O2Q1CQ17Q13Q14O1f;Q1EQ14O1O3Q17Q1IQ1Jf=O1Q1KO3O2O2f0Q17Q1SQ22Q1pQ1jf>f?O4Q1Vf=f<O2S2;O3Q1XQ1YQ1ZQ1[Q23Q1aQ1GQ1rQ1qO3S2<O2f@f?O4O1g06IJQ1vQ1rf@fAf?f>f1O7pB012BpB012<f1f0O2n2011000010121000000pB212<pB212CpB012<pB012=pB0129pB0128f1f0O2Q1LQ1LQ1LQ16Q1Bg06K6S2=f3f2f1O3f<f;f:f9O5Q1LQ1LQ1LQ11Q12Q11Q13Q14O1Q1CQ1BQ2=f6f5f4O3f3f2f1f0O5Q1CQ17Q1Sg06LVS2>Q1pQ1jQ1Uf3f4O5Q1WO3Q1XQ1YQ1ZQ1[Q1\Q1<Q1]Q1<Q1<Q1<Q1]Q1]Q1=O1O1O1O1O1O1O1O1S2?Q1aQ1GQ1pQ24O3O2f4f3O4O1O2pB1000S2@Q1CQ17Q1SQ2>Q1jQ1UQ1ef2f3O5Q1fO3Q1XQ1YQ1ZQ1[Q2?Q1aQ1GQ1jQ26O3O2S2Af3f2O4O1O2Q1BQ2=f7f6f5O3f4f3f2f1O5S2BpB1000Q2BQ1CQ17Q1SQ2>Q1rQ1pQ1jf4f5O5Q1kO3Q1XQ1YQ1ZQ1[Q2?Q1aQ1GQ1rQ29O3O2f5f4O4O1O2pB1000g06Mdf6f5f4f3f2f1f0O7f1n2111000010120000000pB012>pB012?pB012@pB012ApB012:pB0129pB0128Q1LQ1LQ1LQ11Q12Q11Q13Q14O1Q2@pB112>pB112?pB112@pB112ApB112:pB1129pB1128f0f5f4f3f>f=f<f;f1O8Q1CQ17Q1SQ2>Q1UQ1eQ1mf=f>O5Q1Vf<f;O2O3Q1XQ1YQ1ZQ1[Q2?Q1aQ1GQ1UQ2:O3O2f>f=O4O1O2Q1CQ17Q1SQ2>Q1jQ1UQ1ef>f?O5Q2;O3Q1XQ1YQ1ZQ2Af?f>O4O1Q1CQ1Df@f>O2Q1CQ17Q13Q14O1f=Q1EQ14O1O3Q17Q1IQ1Jf?O1Q1KO3O2O2f0Q17Q1SQ2>Q1rQ1pQ1jf@fAO5Q20O3Q1XQ1YQ1ZQ1[Q2?Q1aQ1GQ1vQ2<O3O2fBfAO4O1g06OPQ1}Q1vQ1rfBfCfAf@f1O8pB012BpB012<f1f0O2n2111000010121000000pB212<pB212CpB012<pB012=pB012:pB0129pB0128f2f1f0O3n01120010;21121122111233112112412511121211211260111127111264112812912:12;211281293112812912:f1f0O2pB012<pB012=pB012>pB012?pB012@pB012ApB0120o").
Qed.

Lemma nsafe_mmap_rw : forall addr len mo,
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
    (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false ->
  nsafe (NMmap addr len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof.
  intros addr len mo Hdecl. cbn [nsafe]. split; [|intros _; exact Hdecl].
  unfold mmap_safe_b. destruct (w_is0 (Z_to_bv 64 len)); reflexivity.
Qed.

Lemma nsafe_mmap_none : forall addr len mo,
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
    (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false ->
  nsafe (NMmap addr len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof.
  intros addr len mo Hdecl. cbn [nsafe]. split; [|intros _; exact Hdecl].
  unfold mmap_safe_b. destruct (w_is0 (Z_to_bv 64 len)); reflexivity.
Qed.

Lemma nsafe_mmap_rw_null : forall len mo,
  nsafe (NMmap 0 len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof. intros len mo. apply nsafe_mmap_rw. apply place_declined_b_null. Qed.

Lemma nsafe_mmap_none_null : forall len mo,
  nsafe (NMmap 0 len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof. intros len mo. apply nsafe_mmap_none. apply place_declined_b_null. Qed.

Lemma alloc_fd_range : forall mo,
  minv mo -> fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  3 <= bv_unsigned (alloc_fd (m_fds mo)) <= 4096.
Proof.
  intros mo (M0 & M1 & M2 & _) Hfree. pose proof (alloc_fd_le (m_fds mo)) as Hle.
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (H : forall z e, fd_lookup (m_fds mo) (Z_to_bv 64 z) = Some e -> 0 <= z < 2^64 -> bv_unsigned fd <> z).
  { intros z e Hz Hr E. rewrite <- (Z_to_bv_bv_unsigned fd), E in Hfree. congruence. }
  pose proof (H 0 _ M0 ltac:(lia)). pose proof (H 1 _ M1 ltac:(lia)). pose proof (H 2 _ M2 ltac:(lia)).
  pose proof (bv_unsigned_in_range 64 fd). lia.
Qed.

Definition no_noreserve (n : node) : Prop :=
  match n with NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => True end.

Lemma minv_preserved_gen : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> no_noreserve n -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe H.
  assert (Hor : forall ent, open_result mo ent eff mo' ->
            match ent with FdDir => True | FdFile p _ => fs_lookup (m_fs mo) p <> None | _ => False end ->
            m_halted mo' = None /\ minv mo').
  { intros ent [(e & _ & _ & ->) | (Hlk & _ & ->)] Hent; [auto|].
    split; [exact Hh|]. apply minv_open_insert; assumption. }
  assert (Hmm : forall n', match n' with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
                          | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
                nstep n' mo eff mo' evs -> m_halted mo' = None /\ minv mo').
  { intros n' Hn' H'. destruct (nstep_mm_vm_only n' mo eff mo' evs Hn' H') as [Hv _].
    split; [destruct Hv as (_ & _ & -> & _); exact Hh | eapply minv_vm_only; eassumption]. }
  destruct n; cbn [nstep] in H.
  - destruct H as (-> & _); auto.
  - destruct H as [_ H].
    destruct (path_max <=? length path)%nat. { destruct H as [_ ->]; auto. }
    destruct path as [|c path']. { destruct H as [_ ->]; auto. }
    destruct (path_eqb (c :: path') dot_path). { exact (Hor FdDir H I). }
    destruct (fs_lookup (m_fs mo) (c :: path')) eqn:E.
    + apply (Hor _ H). cbn. congruence.
    + destruct H as [_ ->]; auto.
  - destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |s|pi pw|rd wr| |si sside sst|ectx|fam|ai aaf]|] eqn:Hlk; try contradiction.
    + destruct (fs_lookup (m_fs mo) p); [|contradiction]. destruct H as [_ ->].
      split; [exact Hh|]. eapply minv_update_file; eassumption.
    + destruct H as [_ ->]. auto.
    + destruct H as [_ ->]. auto.
  - destruct H as (_ & Hfd & H). destruct (fd_lookup _ _); destruct H as [_ ->]; [|auto].
    split; [exact Hh|]. apply minv_remove; assumption.
  - destruct H as (_ & _ & ->); auto.
  - destruct H as (_ & t & _ & Ht). destruct (m_tid mo); destruct Ht as [Hr ->]; auto.
    split; [exact Hh|]. apply minv_with_tid; assumption.
  - destruct H.
  - apply (Hmm (NBrk req) I). cbn [nstep]. exact H.
  - apply (Hmm (NMmap addr len prot flags)); [| cbn [nstep]; exact H]. exact Hsafe.
  - apply (Hmm (NMunmap addr len) I). cbn [nstep]. exact H.
  - apply (Hmm (NMprotect addr len prot) I). cbn [nstep]. exact H.
Qed.

Lemma nsafe_no_noreserve : forall n mo, nsafe n mo -> no_noreserve n.
Proof.
  intros n mo H. destruct n; try exact I. cbn [nsafe] in H. eapply mmap_safe_noreserve. exact (proj1 H).
Qed.

Lemma minv_preserved : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> nsafe n mo -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe H.
  exact (minv_preserved_gen n mo eff mo' evs Hminv Hh (nsafe_no_noreserve n mo Hsafe) H).
Qed.

Lemma nstep_kernel : forall n mo eff mo' evs,
  nsafe n mo -> nstep n mo eff mo' evs -> m_kernel mo' = m_kernel mo.
Proof.
  intros n mo eff mo' evs Hsafe H. pose proof (nsafe_no_noreserve n mo Hsafe) as Hnr.
  assert (Hor : forall ent, open_result mo ent eff mo' -> m_kernel mo' = m_kernel mo).
  { intros ent [(e & _ & _ & ->) | (Hlk & _ & ->)]; reflexivity. }
  assert (Hmm : forall n', match n' with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
                          | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
                nstep n' mo eff mo' evs -> m_kernel mo' = m_kernel mo).
  { intros n' Hn' H'. destruct (nstep_mm_vm_only n' mo eff mo' evs Hn' H') as [Hv _].
    exact (proj1 (vm_only_vdso _ _ Hv)). }
  destruct n; cbn [nstep] in H.
  - destruct H as (-> & _); reflexivity.
  - destruct H as [_ H].
    destruct (path_max <=? length path)%nat. { destruct H as [_ ->]; reflexivity. }
    destruct path as [|c path']. { destruct H as [_ ->]; reflexivity. }
    destruct (path_eqb (c :: path') dot_path). { exact (Hor FdDir H). }
    destruct (fs_lookup (m_fs mo) (c :: path')) eqn:E.
    + exact (Hor _ H).
    + destruct H as [_ ->]; reflexivity.
  - destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |s|pi pw|rd wr| |si sside sst|ectx|fam|ai aaf]|] eqn:Hlk; try contradiction.
    + destruct (fs_lookup (m_fs mo) p); [|contradiction]. destruct H as [_ ->]. reflexivity.
    + destruct H as [_ ->]. reflexivity.
    + destruct H as [_ ->]. reflexivity.
  - destruct H as (_ & Hfd & H). destruct (fd_lookup _ _); destruct H as [_ ->]; reflexivity.
  - destruct H as (_ & _ & ->); reflexivity.
  - destruct H as (_ & t & _ & Ht). destruct (m_tid mo); destruct Ht as [Hr ->]; reflexivity.
  - destruct H.
  - apply (Hmm (NBrk req) I). cbn [nstep]. exact H.
  - apply (Hmm (NMmap addr len prot flags)); [| cbn [nstep]; exact H]. exact Hnr.
  - apply (Hmm (NMunmap addr len) I). cbn [nstep]. exact H.
  - apply (Hmm (NMprotect addr len prot) I). cbn [nstep]. exact H.
Qed.

(** The non-allocation nodes' syscalls are not filtered under the forced-only configuration: none is an
    injecting arm except [openat], whose family (fs) stays may-fail. *)
Lemma nonalloc_family_on : forall segs n ms x8,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NExit _ => False | _ => True end ->
  at_node segs n ms -> ms_svc_pending ms = Some x8 ->
  injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false.
Proof.
  intros segs n ms x8 Hn Hat Hsvc. unfold injected_family_off. rewrite in_sysno_si.
  destruct n; try contradiction; cbn [at_node] in Hat;
    first [ rewrite (proj1 Hat) in Hsvc | rewrite Hat in Hsvc ]; injection Hsvc as <-; reflexivity.
Qed.

Lemma nonalloc_facts_fo : forall segs n ms mo,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NExit _ => False | _ => True end ->
  at_node segs n ms -> node_facts segs ms mo n -> node_facts_fo segs ms mo n.
Proof.
  intros segs n ms mo Hn Hat Hf. apply node_facts_fo_of_node_facts; [| exact Hf].
  intros x8 Hsvc. exact (nonalloc_family_on segs n ms x8 Hn Hat Hsvc).
Qed.

Lemma all_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo -> node_facts_fo segs ms mo n.
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe. destruct n; try contradiction.
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply writev_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply open_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply read_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply close_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply ioctl_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply set_tid_facts; assumption].
  - apply brk_facts; assumption.
  - apply mmap_facts; assumption.
  - apply munmap_facts; assumption.
  - apply mprotect_facts; assumption.
Qed.

Definition exit_code (c : Z) : word := bv_and (Z_to_bv 64 c) (Z_to_bv 64 255).

Lemma exit_node_facts_fo : forall segs ms mo c,
  at_node segs (NExit c) ms -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (m_fs mo)])
  /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) [ExitEv (exit_code c) (m_fs mo)]
       (SNext (mkCfg ms (with_halted (exit_code c) mo))).
Proof.
  intros segs ms mo c Hat Hh.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct (proj1 Hat) as [H|H]; eexists; exact H. }
  destruct Hx as [x8 Hsvc].
  apply (exit_kit_cfg segs alloc_forced_cfg ms mo x8 (exit_code c) Hsvc Hh).
  exact (exit_char segs ms mo c x8 Hat Hsvc).
Qed.

Lemma nonexit_node_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists eff mo', X = SNext (mkCfg (nret ms eff) mo') /\ nstep n mo eff mo' evs)
  /\ (forall eff mo' evs, nstep n mo eff mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms eff) mo')))
  /\ (exists eff mo' evs, nstep n mo eff mo' evs).
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe.
  exact (node_kit_cfg segs ms mo n (all_facts segs n ms mo Hne Hat Hminv Hh Hsafe) Hh).
Qed.

(** The node relation is sound and complete for the FILTERED step relation at the zlib re-issue's
    configuration (memory forced-only); it replaces the unfiltered [nodes_sound] of the patch-04 tree. *)
Theorem nodes_sound_fo : forall segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep nexit minv nsafe.
Proof.
  intros segs. constructor.
  -
    intros mo Hminv. exact (minv_lazy mo Hminv).
  -
    intros n ms Hat.
    assert (Hx : exists x8, ms_svc_pending ms = Some x8).
    { destruct n as [| | | | | |c| | | |]; cbn [at_node] in Hat;
        first [ destruct Hat as [[H|H] _]; eexists; exact H
              | destruct Hat as [H _]; eexists; exact H
              | eexists; exact Hat ]. }
    destruct Hx as [x8 ->]. discriminate.
  -
    intros n ms mo evs X Hat Hh Hminv Hsafe Hst.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts_fo segs ms mo c Hat Hh) as [Hc _]. destruct (Hc _ _ Hst) as [-> ->].
      right. eexists _, _. split; [reflexivity|]. split; [split; reflexivity| reflexivity].
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (Hc & _ & _). left. exact (Hc _ _ Hst).
  -
    intros n ms mo rsp mo' evs Hat Hh Hminv Hsafe HP.
    assert (Hne : match n with NExit _ => False | _ => True end) by (destruct n; first [exact I | destruct HP]).
    destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & Hs & _). exact (Hs _ _ _ HP).
  -
    intros n ms mo code mo' Hat Hh Hminv Hsafe HX.
    destruct n as [| | | | | |c| | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exact (proj2 (exit_node_facts_fo segs ms mo c Hat Hh)).
  -
    intros n ms mo Hat Hh Hminv Hsafe.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & _ & Hp). left. exact Hp.
Qed.

(** Forced-only port: a refusal outcome of an allocation node, beside a non-refusal outcome of the same
    input, is not a node step — the node relation removes it as a spurious refusal.  This is the one fact
    the patch-04 proofs read off the patched errno lists ([mmap_errnos_when] of a [*_refusable] test);
    each use supplies the non-refusal outcome (the GRANT) of its arm. *)
Lemma nstep_refusal_no_grant : forall n i mo eff mo' evs eff2 mo2 evs2,
  node_input n = Some i -> nstep n mo eff mo' evs ->
  injected_family_off alloc_forced_cfg i = true ->
  refusal_b i mo (eff_ret eff) = true ->
  syscall_spec i mo (Ok eff2 mo2 evs2) -> refusal_b i mo (eff_ret eff2) = false -> False.
Proof.
  intros n i mo eff mo' evs eff2 mo2 evs2 Hi Hst Hoff Hr Hs2 Hnr2.
  destruct n; cbn [node_input] in Hi; try discriminate; injection Hi as <-; cbn [nstep node_input] in Hst;
    destruct Hst as (_ & _ & Hns);
    apply Hns; (split; [exact Hoff|]); (split; [exact Hr|]); exists eff2, mo2, evs2; split; assumption.
Qed.
