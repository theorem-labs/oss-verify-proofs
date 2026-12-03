(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import CatSim ExitSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_NodesA () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8nil_consC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes6option01K47Corelib4Init5Logic2eq01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics;memory_readC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctCmemory_read1_hiddenC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romK47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct9mrestrictC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3mrdI47Corelib4Init5Logic3and00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA>seg_rom_hiddenC47Corelib4Init5Logic9False_indK47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC47Corelib4Init9Datatypes6lengthK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib5Lists4List9nth_errorc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA<mrd_restrictC47Corelib4Init5Logic5proj2I47Corelib4Init5Peano2le00C46Stdlib5Lists4List>nth_error_NoneC56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C46Stdlib5Lists4List6nth_okI47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notC45stdpp9bitvector;definitions;bv_unsignedC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<find_segmentC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType<seg_writableC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType9seg_bytesC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8seg_baseC56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z4to_NC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics?segment_byte_atI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesACwview_restrict_someC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula05C56Stdlib6ZArith6BinInt1Z9mod_smallC45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct4woffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct<range_avoidsK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4aregI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsI47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedC4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00C4ELinuxProcessSemantics?LinuxProcessSem5State8with_fdsI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00K4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesI4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS6io_effC4ELinuxProcessSemantics?LinuxProcessSem5State<with_copyinsI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct<ranges_avoidC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3ASTC4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS5macctC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3HIDC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct8restrictC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS2HZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct>H_off_segmentsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS7HID_offI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I47Corelib4Init5Logic2or00K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA<restrict_svcc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA=restrict_aregC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct4A_wfI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct4MInv00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct=ranges_from_bK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS7ExitSim:is_exit_noC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg7rz_exitK47Corelib4Init5Logic2or02C45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_exitI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableI4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00C4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS7vm_sameC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputC4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS=ast_node_coreC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct7node_okK4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to01I4ELinuxProcessSemantics?LinuxProcessSem3Run5sstep00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg7node_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg:rz_silent1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C47Corelib4Init5Logic3iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS5nretAI4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetC45stdpp9bitvector;definitions4BvWfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4eff0C4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_removeC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupC4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open:close_specC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_57C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec=close_outcomeC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7fd32_idC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a0_sic99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA@vm_same_with_fdsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA?io_eff_mkEffectc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesAAranges_avoid_nil'c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA9ast_node1C47Corelib7Classes?RelationClasses>iff_TransitiveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes6efferrK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5cmd32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Ioctl:ioctl_specC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_29C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Ioctl@tty_only_requestC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecAioctl_tty_outcomeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a1_sic99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA<vm_same_reflC4ELinuxProcessSemantics?LinuxProcessSem5State9errno_retC4ELinuxProcessSemantics?LinuxProcessSem5State6ENOTTYK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry0:C4ELinuxProcessSemantics?LinuxProcessSem2Fs9file_readC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Uaccess@delivered_writesK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry02C4ELinuxProcessSemantics?LinuxProcessSem2Fs9fs_lookupC4ELinuxProcessSemantics?LinuxProcessSem6BvBase8len_wordc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA7AST_offC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct<restrict_memc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA>wr_at_restrictC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natC47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnC47Corelib4Init3Nat3minC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3minC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z8min_specC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List=length_firstnC4ELinuxProcessSemantics?LinuxProcessSem2FsCfile_read_unguardedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesDwr_at_read_bytes_mapC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics@ms_writable_byteC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite9read_specC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_63C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes=access_okb_wrC4ELinuxProcessSemantics?LinuxProcessSem5State:access_okbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MStateCZ_to_bv_bv_unsignedC4ELinuxProcessSemantics?LinuxProcessSem5State>rw_count_clampC4ELinuxProcessSemantics?LinuxProcessSem5StateDrw_count_clamp_smallC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecAread_file_outcomeC4ELinuxProcessSemantics?LinuxProcessSem5State7in_wmemC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes:in_wmem_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a2_siC4ELinuxProcessSemantics?LinuxProcessSem5State>write_accessesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesAGrange_avoids_of_visibleC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctAranges_avoid_consC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesC47Corelib4Init9Datatypes3appC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_insertC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula06C4ELinuxProcessSemantics?LinuxProcessSem5State>read_bytes_mapC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minK46Stdlib9micromega=RingMicromega3Op201C4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEC4ELinuxProcessSemantics?LinuxProcessSem5State<MAX_RW_COUNTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec@read_dir_outcomeC4ELinuxProcessSemantics?LinuxProcessSem5State6EISDIRK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8bytes_inC4ELinuxProcessSemantics?LinuxProcessSem5StateCcstr_access_len_auxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes=bytes_in_consC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec;bv_eqb_reflC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7wa_succC47Corelib4Init9Datatypes8list_indC56Stdlib6ZArith4Znat5Nat2Z8inj_succc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA7open_atK47Corelib7Numbers7BinNums1Z03C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei>path_has_slashC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes;bytes_at_inC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenEmodeled_open_flags_rdC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenBmodeled_open_flagsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open;openat_specC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_56C47Corelib7Classes?RelationClasses;reflexivityC4ELinuxProcessSemantics?LinuxProcessSem5State6in_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec:open_readsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes>wa_unsigned_idC56Stdlib5Arith8PeanoNat3Nat9leb_spec0C56Stdlib5Arith8PeanoNat3Nat3lebI47Corelib4Init9Datatypes7reflect00C56Stdlib5Arith8PeanoNat3Nat6leb_leC47Corelib4Init5Logic6eq_symC4ELinuxProcessSemantics?LinuxProcessSem5State=read_cstr_auxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes<bytes_in_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesNread_cstr_aux_toolong_bytes_inC4ELinuxProcessSemantics?LinuxProcessSem5State9read_cstrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecFopenat_toolong_outcomeC56Stdlib5Arith8PeanoNat3Nat6leb_gtC46Stdlib9micromega;ZifyClasses9not_morphK46Stdlib9micromega5Tauto8GFormula07K4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesFread_cstr_aux_bytes_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecDopenat_empty_outcomeC4ELinuxProcessSemantics?LinuxProcessSem2Fs8path_eqbC4ELinuxProcessSemantics?LinuxProcessSem2Fs;path_eqb_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec8open_outC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecBopenat_dot_outcomeC47Corelib4Init9Datatypes3orbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open>path_is_dirrefC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecCopenat_file_outcomeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecEopenat_absent_outcomeC56Stdlib6ZArith6BinInt1Z5ldiffc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA8open_entC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenBopen_ignored_flagsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei;dotdot_pathC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi:AT_FDCWD32C4ELinuxProcessSemantics?LinuxProcessSem5State8path_maxC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi8dot_pathI4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result00I4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00C47Corelib7Classes?RelationClasses=iff_ReflexiveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes=AT_FDCWD32_eqC4ELinuxProcessSemantics?LinuxProcessSem5State<ENAMETOOLONGK4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result02C4ELinuxProcessSemantics?LinuxProcessSem5State6ENOENTc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesABcstr_access_len_leC47Corelib4Init3Nat3addC46Stdlib5Lists4List:length_appC46Stdlib9micromega;ZifyClasses3injC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega8ZifyInst7Inj_Z_Zc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesAAbytes_at_restrictc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA@open_at_transferc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA9open_charc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA>io_eff_copyinsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA@open_reads_avoidC46Stdlib5Lists4List9app_nil_rc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA=nretA_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State8alloc_fdI47Corelib4Init6Specif3sig00I47Corelib4Init9Datatypes3sum00C47Corelib4Init6Specif9proj1_sigK47Corelib4Init6Specif3sig01K47Corelib4Init9Datatypes3sum02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6DecodeCopenat_errnos_rangeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlgArealizes_nonemptyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_emitC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg5t_altC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_alt2K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg=t_emit_nil_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4t_eqK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS4cps2K47Corelib4Init9Datatypes3sum01C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open=openat_errnosC4ELinuxProcessSemantics?LinuxProcessSem5State6ENOMEMC4ELinuxProcessSemantics?LinuxProcessSem5State6EACCESC4ELinuxProcessSemantics?LinuxProcessSem5State6EMFILEC4ELinuxProcessSemantics?LinuxProcessSem5State6ENFILE".
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Transfer.
Variable segs : list Segment.
Variable H : word -> bool.
Hypothesis HH : H_off_segments segs H.

Lemma seg_rom_hidden : forall a, H a = true -> seg_rom segs a = None.
Proof.
  intros a Ha. unfold seg_rom. rewrite (memory_read1_hidden segs H HH a Ha). reflexivity.
Qed.

Lemma mrd_restrict : forall m a b, mrd segs (mrestrict H m) a = Some b -> H a = false /\ mrd segs m a = Some b.
Proof.
  intros m a b E. unfold mrd, mrestrict in *. destruct (H a) eqn:Ha.
  - rewrite (seg_rom_hidden a Ha) in E. discriminate.
  - split; [reflexivity| exact E].
Qed.

Lemma bytes_at_restrict : forall m a bs, bytes_at segs (mrestrict H m) a bs ->
  bytes_at segs m a bs /\ (forall i, (i < length bs)%nat -> H (wa (a + Z.of_nat i)) = false).
Proof.
  intros m a bs (H0 & H1 & H2). split.
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. specialize (H2 i Hi).
    destruct (nth_error bs i) as [b|] eqn:E; [|apply nth_error_None in E; lia].
    exact (proj2 (mrd_restrict m _ b H2)).
  - intros i Hi. specialize (H2 i Hi). destruct (nth_error bs i) as [b|] eqn:E; [|apply nth_error_None in E; lia].
    exact (proj1 (mrd_restrict m _ b H2)).
Qed.

Lemma wview_restrict_some : forall m a, wview segs (mrestrict H m) a <> None -> H a = false /\ wview segs (mrestrict H m) a = wview segs m a.
Proof.
  intros m a E. unfold wview, mrestrict in *. destruct (H a) eqn:Ha.
  - rewrite (HH a Ha) in E. exfalso. apply E. reflexivity.
  - split; reflexivity.
Qed.

Lemma wr_at_restrict : forall m a n, wr_at segs (mrestrict H m) a n ->
  wr_at segs m a n /\ (forall i, 0 <= i < n -> H (wa (a + i)) = false).
Proof.
  intros m a n (H0 & H1 & H2). split.
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. specialize (H2 i Hi).
    destruct (wview_restrict_some m _ H2) as [_ E]. rewrite <- E. exact H2.
  - intros i Hi. exact (proj1 (wview_restrict_some m _ (H2 i Hi))).
Qed.

Lemma range_avoids_of_visible : forall a n, 0 <= a -> a + Z.of_nat n <= 2^64 ->
  (forall i, (i < n)%nat -> H (wa (a + Z.of_nat i)) = false) -> range_avoids H (wa a) n.
Proof.
  intros a n Ha Han Hv k Hk. unfold woff. unfold wa. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 64) with (2^64).
  destruct (Z.eq_dec a (2^64)) as [E|NE]; [subst; cbn in Hk; lia|].
  rewrite (Z.mod_small a (2^64)) by lia. exact (Hv k Hk).
Qed.

End Transfer.

Lemma restrict_areg : forall H ms r, areg (restrict H ms) r = areg ms r.
Proof. reflexivity. Qed.

Lemma restrict_svc : forall H ms, ms_svc_pending (restrict H ms) = ms_svc_pending ms.
Proof. reflexivity. Qed.

Lemma restrict_rom' : forall H ms, ms_rom (restrict H ms) = ms_rom ms.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA ()) [] "h01Hh12msp;1p;2g006lj10Tg007Qj12Tg007oj11Tg009Lj13Tg01F3j15Tg00;2j24Tg00?e#0#0#0R0#0#0#0#2#1R1g00@J[g01Cf%20#1#3\1f0#5'4W1W0o"). Qed.

Lemma vm_same_refl : forall mo, vm_same mo mo.
Proof. intros. repeat split; reflexivity. Qed.

Lemma vm_same_with_fds : forall mo f, vm_same mo (with_fds f mo).
Proof. intros mo f. repeat split; reflexivity. Qed.

Lemma io_eff_mkEffect : forall r ws, io_eff (mkEffect r ws []).
Proof. intros. repeat split; reflexivity. Qed.

Lemma io_eff_copyins : forall R eff, io_eff eff -> io_eff (with_copyins R eff).
Proof. intros R [r ws zs us cs ci] H. exact H. Qed.

Lemma ranges_avoid_nil' : forall H, ranges_avoid H [].
Proof. intros H a n []. Qed.

Lemma accesses_mkEffect_nil : forall r, syscall_effect_accesses (mkEffect r [] []) = [].
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA ()) [] "h01rp;1p;2g006lj10Tg007Qj16Tg007oj12Tg01Ghj21Tg008lj15Tg00T>j14Tg00;2j23Tg00?e#0#0#0#0#0#0#6#2R0g00`6,10R0#5%40'3W0o"). Qed.

Section OpenKit.
Variable segs : list Segment.

Definition open_ent (p : list byte) (fs : Fs) : option FdEntry :=
  if (path_max <=? length p)%nat then None
  else match p with
       | [] => None
       | _ :: _ => if path_eqb p dot_path then Some FdDir
                   else match fs_lookup fs p with None => None | Some _ => Some (FdFile p (Z_to_bv 64 0)) end
       end.

Definition open_at (path : list byte) (ms : machine_state) : Prop :=
  ms_svc_pending ms = Some (Z_to_bv 64 56) /\ areg ms 10 = Z_to_bv 64 (-100) /\
  Z.ldiff (bv_unsigned (areg ms 12)) open_ignored_flags = 0 /\ ~ In (Z_to_bv 8 0) path /\
  path_has_slash path = false /\ path_eqb path dotdot_path = false /\
  ms_rom ms = seg_rom segs /\ bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]).

Lemma cstr_access_len_le : forall str mp a fuel, bytes_in mp a (str ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) str ->
  (cstr_access_len_aux mp (wa a) fuel <= S (length str))%nat.
Proof.
  induction str as [|b str IH]; intros mp a fuel Hin Hnz; destruct fuel as [|fuel]; cbn [cstr_access_len_aux]; try lia.
  - destruct (access_okb (wa a) 1); cbn [negb]; [|lia].
    cbn [app] in Hin. apply bytes_in_cons in Hin as [Hb _]. rewrite Hb. rewrite bv_eqb_refl. cbn. lia.
  - destruct (access_okb (wa a) 1); cbn [negb]; [|lia].
    cbn [app] in Hin. apply bytes_in_cons in Hin as [Hb Hin]. rewrite Hb.
    assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
    { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
    rewrite Hne. rewrite wa_succ. cbn [length]. specialize (IH mp (a + 1) fuel Hin (fun H => Hnz (or_intror H))). lia.
Qed.

Lemma open_char : forall ms mo path,
  open_at path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  let i := sys_input segs ms (Z_to_bv 64 56) in
  let R := open_reads i (areg ms 11) in
  match open_ent path (m_fs mo) with
  | None => exists e, 1 <= e <= 4095 /\
              forall r, syscall_spec i mo r <-> r = Ok (with_copyins R (mkEffect (errno_ret e) [] [])) mo []
  | Some ent => forall r, syscall_spec i mo r <-> open_out R mo (fun fd => with_fds (fd_insert (m_fds mo) fd ent) mo) r
  end.
Proof.
  intros ms mo path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hts. cbv zeta.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hmf : modeled_open_flags (areg ms 12) = true) by (apply modeled_open_flags_rd; exact Hfl).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp |- *.
  unfold open_ent. destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  - replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; lia).
    exists ENAMETOOLONG. split; [unfold ENAMETOOLONG; lia|]. intros r. rewrite Hsp.
    apply (openat_toolong_outcome _ _ _ _ _ Hmf).
    unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong|exact Hnz|intros _; lia|].
    apply bytes_in_app in Hin as [Hin _]. exact Hin.
  - replace (path_max <=? length path)%nat with false by (symmetry; apply Nat.leb_gt; lia).
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|exact Hts|exact Hin]. }
    destruct path as [|c path'].
    + exists ENOENT. split; [unfold ENOENT; lia|]. intros r. rewrite Hsp. apply (openat_empty_outcome _ _ _ _ _ Hmf _ Hc).
    + destruct (path_eqb (c :: path') dot_path) eqn:Hdot.
      * apply path_eqb_eq in Hdot. intros r. rewrite Hsp. rewrite Hdot in Hc.
        apply (openat_dot_outcome _ _ _ _ _ Hmf eq_refl Hfl). exact Hc.
      * assert (Hnd : path_is_dirref (c :: path') = false) by (unfold path_is_dirref; rewrite Hdot, Hdd; reflexivity).
        destruct (fs_lookup (m_fs mo) (c :: path')) as [d|] eqn:Hfs.
        -- intros r. rewrite Hsp. apply (openat_file_outcome _ _ _ _ _ Hmf eq_refl Hfl _ d); [exact Hc| discriminate| exact Hsl| exact Hnd| exact Hfs].
        -- exists ENOENT. split; [unfold ENOENT; lia|]. intros r. rewrite Hsp.
           apply (openat_absent_outcome _ _ _ _ _ Hmf eq_refl Hfl (c :: path')); [exact Hc| discriminate| exact Hsl| exact Hnd| exact Hfs].
Qed.

Lemma open_reads_avoid : forall (H : word -> bool) ms path,
  open_at path ms ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  ranges_avoid H (open_reads (sys_input segs ms (Z_to_bv 64 56)) (areg ms 11)).
Proof.
  intros H ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hvis. unfold open_reads.
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  pose proof (cstr_access_len_le path (in_mem (sys_input segs ms (Z_to_bv 64 56))) (bv_unsigned (areg ms 11)) path_max Hin Hnz) as Hle.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
Qed.

End OpenKit.

(* WAY D: at the run's list and ROM the path's bytes are still read (first match), and the ROM conjunct is the run's. *)
Lemma open_at_run : forall segs tail path ms, open_at segs path ms ->
  open_at (segs ++ tail) path (set_rom (seg_rom (segs ++ tail)) ms).
Proof.
  intros segs tail path ms (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & _ & Hp).
  exact (conj Hsvc (conj Ha0 (conj Hfl (conj Hnz (conj Hsl (conj Hdd
           (conj eq_refl (bytes_at_app_tail segs tail _ _ _ Hp)))))))).
Qed.

Lemma areg_set_rom : forall r ms n, areg (set_rom r ms) n = areg ms n.
Proof. reflexivity. Qed.

Section Rules.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Lemma AST_off : forall A Pm PM c, AST segtop A Pm PM c -> H_off_segments segs (HID A (cfg_model c)).
Proof. intros A Pm PM c (Hmc & _). exact (HID_off segs segtop Hsegs A _ Hmc). Qed.

Lemma ast_exit : forall A Pm PM c code fs,
  AST segtop A Pm PM c ->
  (forall ms, Pm ms -> (ms_svc_pending ms = Some (Z_to_bv 64 93) \/ ms_svc_pending ms = Some (Z_to_bv 64 94))
                       /\ areg ms 10 = code) ->
  (forall mo, PM mo -> m_fs mo = fs) ->
  rz segs c (t_exit (bv_and code (Z_to_bv 64 255)) fs).
Proof using Hwx Hsegs.
  (* WAY D: the conclusion is the run's (`rz`): for every admissible tail, at the run's list and ROM. *)
  intros A Pm PM [ms mo] code fs (Hmc & HPm & HPM & _) Hm HM tail Htail. unfold run_cfg. cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as [Hsvc Ha0]. rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0.
  pose proof Hmc as (_ & _ & Hh & _). rewrite <- (HM mo HPM), <- Ha0.
  destruct Hsvc as [Hsvc|Hsvc]; apply (rz_exit (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) mo _ Hh Hsvc);
    unfold is_exit_no; rewrite unsigned_lit by lia; auto.
Qed.

Lemma ast_node1 : forall A Pm PM K KM,
  mat_stable KM ->
  (forall ms mo, AST segtop A Pm PM (mkCfg ms mo) ->
     exists x8, ms_svc_pending ms = Some x8
       /\ forall tail, tail_ok tail -> exists eff mdl,
            (forall r, syscall_spec (sys_input (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) x8) mo r
                       <-> r = Ok eff mdl [])
            /\ vm_same mo mdl /\ io_eff eff /\ ranges_avoid (HID A mo) (syscall_effect_accesses eff)
            /\ K (nretA (restrict (HID A mo) ms) eff) /\ KM mdl) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  (* WAY D: `cps` speaks of the run (`rz`). For an admissible tail the node is taken by ast_node_core at the run's
     list segs ++ tail and at the state with the run's ROM; the caller's facts over the image's list go through
     at_rom; the call's characterisation is the premise's, at the run's input. *)
  intros A Pm PM K KM HKM Hnode T [ms mo] Hc Hk tail Htail.
  destruct (Hnode ms mo Hc) as (x8 & Hsvc & Hsys).
  destruct (Hsys tail Htail) as (eff & mdl & Hchar & Hvm & Hio & Hav & HK & HKMm).
  unfold run_cfg. cbn [cfg_ms cfg_model].
  set (r := seg_rom (segs ++ tail)) in *.
  assert (Hcr : AST segtop A (at_rom r Pm) PM (mkCfg (set_rom r ms) mo)) by (apply AST_at_rom; exact Hc).
  destruct (ast_node_core (segs ++ tail) segtop A (at_rom r Pm) PM unit (fun _ => []) (fun _ => at_rom r K) (fun _ => KM)
              (set_rom r ms) mo x8 (fun _ => eff) (fun _ => mdl) Hcr Hsvc) as (nx & Hnd & Hnx).
  - intros []. apply Hchar. reflexivity.
  - intros r0 Hr. exists tt. apply Hchar. exact Hr.
  - intros []. exact Hvm.
  - intros []. exact Hio.
  - intros []. exact Hav.
  - intros []. cbv beta. exists (nretA (restrict (HID A mo) ms) eff). split; [exact HK|].
    change (restrict (HID A mo) (set_rom r ms)) with (set_rom r (restrict (HID A mo) ms)). apply nretA_set_rom.
  - intros []. exact HKMm.
  - intros []. exact HKM.
  - intros []. exact (unique_not_spurious _ _ _ _ _ _ Hchar).
  - apply (rz_silent1 (segs ++ tail) _ (nx tt) T).
    + destruct Hnd as [H1 H2]. split; [intros []; exact (H1 tt)|].
      intros e st Hs. destruct (H2 e st Hs) as ([] & -> & ->). exists tt. split; reflexivity.
    + pose proof (Hnx tt) as Hn. cbv beta in Hn. apply AST_of_at_rom in Hn. destruct Hn as (c' & Hc' & Heq). rewrite Heq.
      exact (Hk c' Hc' tail Htail).
Qed.

Lemma ast_close : forall A Pm PM K KM fd,
  3 <= fd < 2^32 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 57) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ K (nretA ms (eff0 (Z_to_bv 64 0)))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> None
                       /\ KM (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo)) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd Hfd HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & HK). destruct (HM _ HPM) as (Hlk & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hl; [|congruence].
  exists (Z_to_bv 64 57). split; [exact Hsvc|]. intros tail _.
  exists (eff0 (Z_to_bv 64 0)), (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo).
  split.
  { intros r. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, areg_set_rom, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia). apply (close_outcome _ _ _ _ _ Hl). }
  split; [apply vm_same_with_fds|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

Lemma ast_ioctl : forall A Pm PM K KM fd,
  0 <= fd <= 2 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 29) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 21523 /\ K (nretA ms (efferr ENOTTY))) ->
  (forall mo, PM mo -> (exists c, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel c)) /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.

  intros A Pm PM K KM fd Hfd HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & HK). destruct (HM _ HPM) as ([ch Hl] & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1.
  exists (Z_to_bv 64 29). split; [exact Hsvc|]. intros tail _.
  exists (efferr ENOTTY), mo.
  split.
  { intros r. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, !areg_set_rom, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hl); [discriminate|]. vm_compute. reflexivity. }
  split; [apply vm_same_refl|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

Lemma ast_read_file : forall A Pm PM K KM fd buf count p off data,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> buf + count <= 0x800000000000 -> mat_stable KM ->
  let bs := file_read data off (Z_to_bv 64 count) in
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count /\ wr_at segs (ms_mem ms) buf count
                       /\ K (nretA ms (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\ fs_lookup (m_fs mo) p = Some data
                       /\ KM (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo)) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count p off data Hfd Hcnt Hbuf HKM bs Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo Hc. pose proof (AST_off A Pm PM _ Hc) as HH. destruct Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & W & HK). destruct (HM _ HPM) as (Hlk & Hfs & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2. rewrite restrict_mem in W.
  destruct (wr_at_restrict segs _ HH _ _ _ W) as [Wf Hvis].
  pose proof Wf as (Hb0 & _ & _).
  assert (Hlen : Z.of_nat (length bs) <= count).
  { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
  exists (Z_to_bv 64 63). split; [exact Hsvc|]. intros tail _.
  (* WAY D: the buffer's writable run is a positive fact over the image's list: it lifts to the run's list by first
     match (wr_at_app_tail), and the run's state holds the same memory. *)
  assert (Wr : wr_at (segs ++ tail) (ms_mem (set_rom (seg_rom (segs ++ tail)) ms)) buf count)
    by exact (wr_at_app_tail segs tail _ _ _ Wf).
  destruct (wr_at_read_bytes_map (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) buf count (len_word bs) Wr) as [w Hw].
  { unfold len_word. rewrite unsigned_lit; lia. }
  exists (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []),
    (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo).
  split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, !areg_set_rom, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
    { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia). apply Z_to_bv_bv_unsigned. }
    pose proof (read_file_outcome (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count)
                  (sys_input (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) (Z_to_bv 64 63)) mo r
                  p off data w Hlk Hacc Hfs) as R.
    rewrite Hcl in R. apply R. rewrite in_wmem_si. exact Hw. }
  split; [apply vm_same_with_fds|]. split; [apply io_eff_mkEffect|]. split; [|split; assumption].

  unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app].
  destruct bs as [|b bs'] eqn:Ebs; cbn [delivered_writes write_accesses]; [apply ranges_avoid_nil'|].
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  apply (range_avoids_of_visible _ buf (length (b :: bs'))); [lia| lia|].
  intros i Hi. apply Hvis. lia.
Qed.

Lemma ast_read_dir : forall A Pm PM K KM fd buf count,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> 0 <= buf -> buf + count <= 0x800000000000 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count
                       /\ K (nretA ms (efferr EISDIR))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some FdDir /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count Hfd Hcnt Hb0 Hbuf HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & HK). destruct (HM _ HPM) as (Hlk & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2.
  exists (Z_to_bv 64 63). split; [exact Hsvc|]. intros tail _.
  exists (efferr EISDIR), mo.
  split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, !areg_set_rom, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    apply (read_dir_outcome _ _ _ _ _ _ Hlk Hacc). }
  split; [apply vm_same_refl|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

Lemma nretA_copyins : forall ms R eff, nretA ms (with_copyins R eff) = nretA ms eff.
Proof. reflexivity. Qed.

Lemma open_at_transfer : forall (H : word -> bool) ms path, H_off_segments segs H ->
  open_at segs path (restrict H ms) ->
  open_at segs path ms /\ (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false).
Proof.
  intros H ms path HH (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp).
  rewrite restrict_mem, restrict_areg in Hp. destruct (bytes_at_restrict segs H HH _ _ _ Hp) as [Hp' Hvis].
  split; [|exact Hvis]. exact (conj Hsvc (conj Ha0 (conj Hfl (conj Hnz (conj Hsl (conj Hdd (conj Hrom Hp'))))))).
Qed.

Lemma open_at_below : forall A mo ms path, open_at segs path ms ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> HID A mo (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE.
Proof.
  intros A mo ms path (_ & _ & _ & _ & _ & _ & _ & Hp) Hvis.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  assert (Hlt : (length path < length (path ++ [Z_to_bv 8 0]))%nat) by (rewrite length_app; cbn [length]; lia).
  specialize (Hvis (length path) Hlt). unfold HID in Hvis.
  apply orb_false_elim in Hvis as [_ Hvis]. apply Z.leb_gt in Hvis.
  unfold wa in Hvis. rewrite Z_to_bv_unsigned in Hvis. unfold bv_wrap in Hvis.
  change (bv_modulus 64) with (2^64) in Hvis.
  rewrite (Z.mod_small (bv_unsigned (areg ms 11) + Z.of_nat (length path)) (2^64)) in Hvis by lia.
  unfold TASK_SIZE. lia.
Qed.

Lemma ast_open_fail : forall A Pm PM (Ke : Z -> machine_state -> Prop) KMe path fs,
  mat_stable KMe -> open_ent path fs = None ->
  (forall ms, Pm ms -> open_at segs path ms /\ forall e, 1 <= e <= 4095 -> Ke e (nretA ms (efferr e))) ->
  (forall mo, PM mo -> m_fs mo = fs /\ KMe mo) ->
  cps segs (AST segtop A Pm PM) (fun c => exists e, 1 <= e <= 4095 /\ AST segtop A (Ke e) KMe c).
Proof using Hwx Hsegs.
  (* WAY D: the path's facts are over the image's list (open_at segs); they lift to the run's list and ROM
     (open_at_run), the SAME characterisation (open_char) is read there, and the node is taken at the run's list. *)
  intros A Pm PM Ke KMe path fs HKM Hcl Hm HM T [ms mo] Hc Hk tail Htail. unfold run_cfg.
  pose proof (AST_off A Pm PM _ Hc) as HH. pose proof Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hat & HK). destruct (HM _ HPM) as (Hfs & HKMm).
  destruct (open_at_transfer _ ms path HH Hat) as [Hat' Hvis].
  pose proof (open_at_below A mo ms path Hat' Hvis) as Hts.
  set (r := seg_rom (segs ++ tail)).
  pose proof (open_at_run segs tail path ms Hat') as Hatr.
  pose proof (open_char (segs ++ tail) (set_rom r ms) mo path Hatr Hts) as Hch. cbv zeta in Hch. rewrite Hfs, Hcl in Hch.
  destruct Hch as (e & He & Hchar).
  set (R := open_reads (sys_input (segs ++ tail) (set_rom r ms) (Z_to_bv 64 56)) (areg (set_rom r ms) 11)) in *.
  assert (Hcr : AST segtop A (at_rom r Pm) PM (mkCfg (set_rom r ms) mo)) by (apply AST_at_rom; exact Hc).
  destruct (ast_node_core (segs ++ tail) segtop A (at_rom r Pm) PM unit (fun _ => []) (fun _ => at_rom r (Ke e)) (fun _ => KMe)
             (set_rom r ms) mo (Z_to_bv 64 56)
             (fun _ => with_copyins R (mkEffect (errno_ret e) [] [])) (fun _ => mo) Hcr) as (nx & Hnd & Hnx).
  - exact (proj1 Hat').
  - intros []. apply Hchar. reflexivity.
  - intros r0 Hr. exists tt. apply Hchar. exact Hr.
  - intros []. apply vm_same_refl.
  - intros []. apply io_eff_copyins, io_eff_mkEffect.
  - intros []. unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
    rewrite app_nil_r. exact (open_reads_avoid (segs ++ tail) _ (set_rom r ms) path Hatr Hvis).
  - intros []. cbv beta. rewrite nretA_copyins. exists (nretA (restrict (HID A mo) ms) (efferr e)). split; [exact (HK e He)|].
    change (restrict (HID A mo) (set_rom r ms)) with (set_rom r (restrict (HID A mo) ms)). apply nretA_set_rom.
  - intros []. exact HKMm.
  - intros []. exact HKM.
  - intros []. exact (unique_not_spurious _ _ _ _ _ _ Hchar).
  - apply (rz_silent1 (segs ++ tail) _ (nx tt) T).
    + destruct Hnd as [H1 H2]. split; [intros []; exact (H1 tt)|].
      intros ev st Hs. destruct (H2 ev st Hs) as ([] & -> & ->). exists tt. split; reflexivity.
    + pose proof (Hnx tt) as Hn. cbv beta in Hn. apply AST_of_at_rom in Hn. destruct Hn as (c' & Hc' & Heq). rewrite Heq.
      exact (Hk c' (ex_intro _ e (conj He Hc')) tail Htail).
Qed.

Lemma ast_open_br : forall A Pm PM (Ke : Z -> machine_state -> Prop) KMe (Ko : word -> machine_state -> Prop)
    (KMo : word -> Model -> Prop) path fs ent,
  mat_stable KMe -> (forall fdw, mat_stable (KMo fdw)) -> open_ent path fs = Some ent ->
  (forall ms, Pm ms -> open_at segs path ms /\ (forall e, 1 <= e <= 4095 -> Ke e (nretA ms (efferr e)))
                       /\ (forall fdw, Ko fdw (nretA ms (eff0 fdw)))) ->
  (forall mo, PM mo -> m_fs mo = fs /\ KMe mo /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None
                       /\ KMo (alloc_fd (m_fds mo)) (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo)) ->
  cps2 segs (AST segtop A Pm PM) (fun c => exists e, In e openat_errnos /\ AST segtop A (Ke e) KMe c)
                                  (fun c => exists fdw, AST segtop A (Ko fdw) (KMo fdw) c).
Proof using Hwx Hsegs.
  (* WAY D: as ast_open_fail: the kit is read at the run's list and ROM, the node is taken there. *)
  intros A Pm PM Ke KMe Ko KMo path fs ent HKMe HKMo Hcl Hm HM T1 T2 [ms mo] Hc Hk1 Hk2 tail Htail. unfold run_cfg.
  pose proof (AST_off A Pm PM _ Hc) as HH. pose proof Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hat & HKe & HKo). destruct (HM _ HPM) as (Hfs & HKMem & Hfree & HKMom).
  destruct (open_at_transfer _ ms path HH Hat) as [Hat' Hvis].
  pose proof (open_at_below A mo ms path Hat' Hvis) as Hts.
  set (r := seg_rom (segs ++ tail)).
  pose proof (open_at_run segs tail path ms Hat') as Hatr.
  pose proof (open_char (segs ++ tail) (set_rom r ms) mo path Hatr Hts) as Hch. cbv zeta in Hch. rewrite Hfs, Hcl in Hch.
  set (R := open_reads (sys_input (segs ++ tail) (set_rom r ms) (Z_to_bv 64 56)) (areg (set_rom r ms) 11)) in *.
  set (fdw := alloc_fd (m_fds mo)) in *.
  set (I := ({e : Z | In e openat_errnos} + unit)%type).
  set (eff := fun i : I => match i with inl e => with_copyins R (mkEffect (errno_ret (proj1_sig e)) [] [])
                                        | inr _ => with_copyins R (mkEffect fdw [] []) end).
  set (mdl := fun i : I => match i with inl _ => mo | inr _ => with_fds (fd_insert (m_fds mo) fdw ent) mo end).
  set (K := fun i : I => match i with inl e => at_rom r (Ke (proj1_sig e)) | inr _ => at_rom r (Ko fdw) end).
  set (KM := fun i : I => match i with inl _ => KMe | inr _ => KMo fdw end).
  assert (Hcr : AST segtop A (at_rom r Pm) PM (mkCfg (set_rom r ms) mo)) by (apply AST_at_rom; exact Hc).
  destruct (ast_node_core (segs ++ tail) segtop A (at_rom r Pm) PM I (fun _ => []) K KM (set_rom r ms) mo (Z_to_bv 64 56)
             eff mdl Hcr) as (nx & Hnd & Hnx).
  - exact (proj1 Hat').
  - intros [[e He]|[]]; apply Hch; [left; exists e; auto| right; auto].
  - intros r0 Hr. apply Hch in Hr. destruct Hr as [(e & He & ->)|(_ & ->)].
    + exists (inl (exist _ e He)). reflexivity.
    + exists (inr tt). reflexivity.
  - intros [e|[]]; [apply vm_same_refl| apply vm_same_with_fds].
  - intros [e|[]]; apply io_eff_copyins, io_eff_mkEffect.
  - intros [e|[]]; unfold syscall_effect_accesses; cbn [eff with_copyins eff_copyins eff_writes app write_accesses];
      rewrite app_nil_r; exact (open_reads_avoid (segs ++ tail) _ (set_rom r ms) path Hatr Hvis).
  - intros [[e He]|[]]; cbn [K eff]; rewrite nretA_copyins.
    + exists (nretA (restrict (HID A mo) ms) (efferr e)). split; [apply HKe; apply openat_errnos_range; exact He|].
      change (restrict (HID A mo) (set_rom r ms)) with (set_rom r (restrict (HID A mo) ms)). apply nretA_set_rom.
    + exists (nretA (restrict (HID A mo) ms) (eff0 fdw)). split; [apply HKo|].
      change (restrict (HID A mo) (set_rom r ms)) with (set_rom r (restrict (HID A mo) ms)). apply nretA_set_rom.
  - intros [e|[]]; [exact HKMem| exact HKMom].
  - intros [e|[]]; [exact HKMe| apply HKMo].
  - intros i. apply no_spurious_sysno. vm_compute. intuition congruence.
  - assert (R1 : realizes (segs ++ tail) (nx (inl (exist _ ENOMEM (or_introl eq_refl)))) T1).
    { pose proof (Hnx (inl (exist _ ENOMEM (or_introl eq_refl)))) as Hn. cbn [K KM] in Hn. apply AST_of_at_rom in Hn.
      destruct Hn as (c' & Hc' & Heq). rewrite Heq.
      exact (Hk1 c' (ex_intro _ ENOMEM (conj (or_introl eq_refl) Hc')) tail Htail). }
    assert (R2 : realizes (segs ++ tail) (nx (inr tt)) T2).
    { pose proof (Hnx (inr tt)) as Hn. cbn [K KM] in Hn. apply AST_of_at_rom in Hn.
      destruct Hn as (c' & Hc' & Heq). rewrite Heq.
      exact (Hk2 c' (ex_intro _ fdw Hc') tail Htail). }
    pose proof (realizes_nonempty (segs ++ tail) _ _ R1) as N1. pose proof (realizes_nonempty (segs ++ tail) _ _ R2) as N2.
    eapply rz_conseq.
    + apply (rz_node (segs ++ tail) _ I (fun _ => []) nx (fun i => match i with inl _ => T1 | inr _ => T2 end) (inr tt) Hnd).
      intros [[e He]|[]].
      * pose proof (Hnx (inl (exist _ e He))) as Hn. cbn [K KM] in Hn. apply AST_of_at_rom in Hn.
        destruct Hn as (c' & Hc' & Heq). rewrite Heq.
        exact (Hk1 c' (ex_intro _ e (conj He Hc')) tail Htail).
      * exact R2.
    + intros tr. unfold t_alt2. split.
      * intros [[e|[]] Hi]; [left; exact (proj1 (t_emit_nil_eq T1 N1 tr) Hi)| right; exact (proj1 (t_emit_nil_eq T2 N2 tr) Hi)].
      * intros [Ht|Ht]; [exists (inl (exist _ ENOMEM (or_introl eq_refl))); exact (proj2 (t_emit_nil_eq T1 N1 tr) Ht)
                        | exists (inr tt); exact (proj2 (t_emit_nil_eq T2 N2 tr) Ht)].
Qed.

End Rules.
