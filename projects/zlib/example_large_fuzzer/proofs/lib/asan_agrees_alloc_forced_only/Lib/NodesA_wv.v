(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import CatSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_NodesA_wv () := "C47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses>flip_ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsGrewrite_relation_eq_domC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes6lengthI46Stdlib5Lists4List7Forall200C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List9app_assocC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib5Lists7ListDef3mapC4ELinuxProcessSemantics?LinuxProcessSem3Run9is_prefixC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg?is_prefix_app_rC47Corelib7Classes9MorphismsBpointwise_relationC4ELinuxProcessSemantics?LinuxProcessSem3Run>is_prefix_reflC4ELinuxProcessSemantics?LinuxProcessSem3Run?is_prefix_transC47Corelib7Classes;EquivalenceEpointwise_equivalenceC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS6CatSimBis_prefix_app_monoC46Stdlib5Lists4List7map_appC46Stdlib5Lists4List:Proper_mapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8wr_indexC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg5t_altK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes01C4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufC47Corelib4Init5Logic6eq_indC46Stdlib5Lists4List<firstn_skipnK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes3nat02K4ELinuxProcessSemantics?LinuxProcessSem5State5event02I47Corelib4Init5Peano2le00C47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_emitK47Corelib4Init6Specif3sig01K47Corelib4Init5Logic3and01C47Corelib5Lists7ListDef5skipnI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2eq00C47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses>eq_equivalenceC47Corelib7Classes?RelationClassesEEquivalence_ReflexiveC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes?RelationClasses8symmetryK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg7wr_fullI47Corelib4Init5Logic3and00C46Stdlib5Lists4List:firstn_allC56Stdlib5Arith8PeanoNat3Nat7le_reflK47Corelib4Init9Datatypes4list01C46Stdlib5Lists4List9skipn_allC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4t_eqC47Corelib4Init6Specif9proj1_sigI47Corelib4Init9Datatypes3nat00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetK47Corelib4Init9Datatypes3nat01I47Corelib4Init6Specif3sig00I47Corelib4Init5Logic2or00C47Corelib7Program6Basics4implC47Corelib7Classes?RelationClasses>impl_ReflexiveC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS=ast_node_coreC47Corelib4Init5Logic3notc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_wv5wnodeC47Corelib4Init5Peano2ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsC46Stdlib5Arith6Wf_nat4ltofC46Stdlib5Arith6Wf_natAwell_founded_ltofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS4cpsEI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib5Arith8PeanoNat3Nat6eq_decI47Corelib4Init6Specif7sumbool00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlgArealizes_nonemptyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg=t_emit_nil_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8t_eq_symK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes03C56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses9not_morphC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega7Formula01C47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib5Lists4List<length_skipnC47Corelib4Init5Logic7f_equalC46Stdlib9micromega;ZifyClasses5mkrelK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_wv;t_alt_wall'C47Corelib4Init2WfFwell_founded_inductionC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C56Stdlib6ZArith4Znat5Nat2Z6inj_ltK46Stdlib9micromega=RingMicromega3Op201C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00K46Stdlib9micromega:ZMicromega;ZArithProof01K45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes6wa_addK47Corelib4Init5Logic4True01I47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init3Nat3mulC4ELinuxProcessSemantics?LinuxProcessSem5StateDcopy_iovecs_accessesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct<ranges_avoidC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesAAranges_avoid_nil'I47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State@read_iovec_entryC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesAGrange_avoids_of_visibleC47Corelib4Init3Nat3addc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_wv8wa_add16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctAranges_avoid_consC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses3injK47Corelib4Init9Datatypes4bool02C46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addI4ELinuxProcessSemantics?LinuxProcessSem5State9iov_entry00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C45stdpp9bitvector;definitions7Z_to_bvC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC4ELinuxProcessSemantics?LinuxProcessSem5State:access_okbC47Corelib4Init9Datatypes4negbK47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z3ltbC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z6to_natc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_wvJcopy_iovecs_accesses_avoidC56Stdlib6ZArith4Znat5Nat2Z2idC4ELinuxProcessSemantics?LinuxProcessSem5StateFimport_iovecs_accessesC4ELinuxProcessSemantics?LinuxProcessSem5State7IOV_MAXC47Corelib4Init9Datatypes3sndC4ELinuxProcessSemantics?LinuxProcessSem6BvBaseCword_to_nat_boundedC56Stdlib5Arith8PeanoNat3Nat3eqbC4ELinuxProcessSemantics?LinuxProcessSem5StateCiov_prefix_accessesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct<range_avoidsC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specC4ELinuxProcessSemantics?LinuxProcessSem6BvBaseJword_to_nat_bounded_eq_minC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes>wa_unsigned_idC46Stdlib5Lists4List;Forall2_indC56Stdlib6ZArith4Znat5Nat2Z7inj_minC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct>H_off_segmentsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct8restrictC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes;iovec_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4aregC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct9mrestrictC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct<restrict_memC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA=restrict_aregC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesAAbytes_at_restrictC46Stdlib5Lists4List<Forall2_implK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes7at_nodeC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC46Stdlib5Lists4List6concatC4ELinuxProcessSemantics?LinuxProcessSem5State<MAX_RW_COUNTI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4eff0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS5nretAC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3ASTK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA7AST_offC4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3HIDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS5macctC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS2HZc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_wvBwritev_at_transferC45stdpp9bitvector;definitions4BvWfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes=iovs_ok_of_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes6iov_okC46Stdlib5Lists4List>Forall2_lengthC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputI4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00C4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specC4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite;writev_specC47Corelib4Init5Logic3iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec?syscall_spec_66C47Corelib7Classes?RelationClasses;reflexivityC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7fd32_idC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a2_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a1_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a0_siC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9mod_smallC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite8iovcnt32C4ELinuxProcessSemantics?LinuxProcessSem5State6in_memC4ELinuxProcessSemantics?LinuxProcessSem5State=import_iovecsK4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes;bytes_at_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8bytes_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesFimport_iovecs_bytes_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes9in_mem_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes=iovs_total_okC4ELinuxProcessSemantics?LinuxProcessSem5State:iovs_totalC4ELinuxProcessSemantics?LinuxProcessSem5State=gather_iovecsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes@gather_iovecs_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpecCwritev_chan_outcomeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesBlength_iovec_bytesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_wvLimport_iovecs_accesses_avoidK46Stdlib5Lists4List7Forall201K46Stdlib5Lists4List7Forall202c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_wvIiov_prefix_accesses_avoidC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA<vm_same_reflC4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesC4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct@ranges_avoid_appC46Stdlib5Lists4List9app_nil_rC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesC4ELinuxProcessSemantics?LinuxProcessSem5State>write_accessesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct7node_okC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01K4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3mrdC46Stdlib5Lists4List9nth_errorI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEC47Corelib7Classes?RelationClasses>iff_TransitiveI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00C47Corelib7Classes?RelationClasses=iff_ReflexiveI4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma length_iovec_bytes : forall iovs, length (iovec_bytes iovs) = (16 * length iovs)%nat.
Proof.
  induction iovs as [|[b l] iovs IH]; [reflexivity|]. cbn [iovec_bytes flat_map fst snd].
  rewrite !length_app, !length_le8. unfold iovec_bytes in IH. rewrite IH. cbn [length]. lia.
Qed.

Lemma t_alt_wall' : forall (ch : word) (rest : list byte) (T : TSet),
  (1 <= length rest)%nat ->
  t_eq (t_alt (fun i : wr_index rest =>
          t_emit (map (WriteEv ch) (firstn (proj1_sig i) rest))
                 (t_emit (map (WriteEv ch) (skipn (proj1_sig i) rest)) T)))
       (t_emit (map (WriteEv ch) rest) T).
Proof.
  intros ch rest T Hnb tr. split.
  - intros [[n [Hn1 Hn2]] Hi]. cbn [proj1_sig] in Hi.
    destruct Hi as [Hp | (tr1 & -> & Hi)].
    + left. eapply is_prefix_trans; [exact Hp|].
      rewrite <- (firstn_skipn n rest) at 2. rewrite map_app.
      apply is_prefix_app_r. apply is_prefix_refl.
    + destruct Hi as [Hp | (tr2 & -> & Ht)].
      * left.
        rewrite <- (firstn_skipn n rest) at 2. rewrite map_app.
        apply is_prefix_app_mono. exact Hp.
      * right. exists tr2. split; [|exact Ht].
        rewrite app_assoc, <- map_app, firstn_skipn. reflexivity.
  - intros [Hp | (tr' & -> & Ht)].
    + exists (wr_full rest Hnb). unfold wr_full. cbn [proj1_sig].
      rewrite firstn_all. left. exact Hp.
    + exists (wr_full rest Hnb). unfold wr_full. cbn [proj1_sig].
      rewrite firstn_all, skipn_all. right.
      exists tr'. split; [reflexivity|].
      cbn [map]. right. exists tr'. split; [reflexivity | exact Ht].
Qed.

Section WriteAll.
Variable segs : list Segment.

Definition wnode (P : config -> Prop) (ch : word) (bs : list byte) (K : nat -> config -> Prop) : Prop :=
  forall (T : nat -> TSet) c, P c ->
    (forall k c', (1 <= k <= length bs)%nat -> K k c' -> rz segs c' (T k)) ->
    rz segs c (t_alt (fun i : wr_index bs => t_emit (map (WriteEv ch) (firstn (proj1_sig i) bs)) (T (proj1_sig i)))).

Lemma cpsE_write_all : forall (P : list byte -> config -> Prop) (R : list byte -> nat -> config -> Prop) Q ch,
  (forall rest, rest <> [] -> wnode (P rest) ch rest (R rest)) ->
  (forall rest k, (1 <= k < length rest)%nat -> cps segs (R rest k) (P (skipn k rest))) ->
  (forall rest, rest <> [] -> cps segs (R rest (length rest)) Q) ->
  forall rest, rest <> [] -> cpsE segs (P rest) (map (WriteEv ch) rest) Q.
Proof.
  (* written in place of the replay (`cps` / `cpsE` and wnode speak of the run's list through RzCPS.rz, and
     the stored term spells `realizes segs`). It is made from an earlier proof of cpsE_write_all in Lib/NodesA_wv.v. Three changes against it, all for that reason: the
     continuation's fact says `rz segs` where it said `realizes segs`, and rz_conseq' / rz_nonempty stand where
     rz_conseq / realizes_nonempty stood (three places). *)
  intros P R Q ch Hnode Hshort Hfull rest.
  induction rest as [rest IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length byte))).
  intros Hne T c HP Hk.
  assert (Hnb : (1 <= length rest)%nat) by (destruct rest; [congruence| cbn; lia]).
  assert (Hcont : forall k c', (1 <= k <= length rest)%nat -> R rest k c' ->
            rz segs c' (t_emit (map (WriteEv ch) (skipn k rest)) T)).
  { intros k c' Hk1 HR. destruct (Nat.eq_dec k (length rest)) as [->|NE].
    - rewrite skipn_all. cbn [map]. pose proof (Hfull rest Hne T c' HR Hk) as R1.
      eapply rz_conseq'; [exact R1|]. apply t_eq_sym. apply t_emit_nil_eq. eapply rz_nonempty. exact R1.
    - apply (Hshort rest k ltac:(lia) _ c' HR). intros c'' HP''.
      apply (IH (skipn k rest)); [unfold ltof; rewrite length_skipn; lia| |exact HP''| exact Hk].
      intros E. apply (f_equal (@length byte)) in E. rewrite length_skipn in E. cbn in E. lia. }
  pose proof (Hnode rest Hne (fun k => t_emit (map (WriteEv ch) (skipn k rest)) T) c HP Hcont) as Rn.
  eapply rz_conseq'; [exact Rn|]. apply t_alt_wall'. exact Hnb.
Qed.
End WriteAll.

Lemma wa_add16 : forall a, (wa a + 16)%bv = wa (a + 16).
Proof. intros a. rewrite wa_add. change (bv_unsigned (16%bv : word)) with 16. reflexivity. Qed.

Lemma copy_iovecs_accesses_avoid : forall (H : word -> bool) mp k a,
  0 <= a -> a + 16 * Z.of_nat k <= 2^64 ->
  (forall i, (i < 16 * k)%nat -> H (wa (a + Z.of_nat i)) = false) ->
  ranges_avoid H (copy_iovecs_accesses mp (wa a) k).
Proof.
  intros H mp. induction k as [|k IH]; intros a Ha Hak Hvis; cbn [copy_iovecs_accesses]; [apply ranges_avoid_nil'|].
  apply ranges_avoid_app.
  - unfold iovec_entry_accesses.
    repeat match goal with |- context [read_u64 ?m ?x] => destruct (read_u64 m x) end;
      try apply ranges_avoid_nil'; (apply ranges_avoid_cons; [|apply ranges_avoid_nil']).
    all: first
      [ apply (range_avoids_of_visible H a 16); [lia| lia|]; intros i Hi; apply Hvis; lia
      | replace (wa a + 8)%bv with (wa (a + 8))
          by (rewrite wa_add; change (bv_unsigned (8%bv : word)) with 8; reflexivity);
        apply (range_avoids_of_visible H (a + 8) 8); [lia| lia|]; intros i Hi;
        replace (a + 8 + Z.of_nat i) with (a + Z.of_nat (8 + i)) by lia; apply Hvis; lia ].
  - destruct (read_iovec_entry mp (wa a)); try apply ranges_avoid_nil'.
    rewrite wa_add16. apply IH; [lia| lia|].
    intros i Hi. replace (a + 16 + Z.of_nat i) with (a + Z.of_nat (16 + i)) by lia. apply Hvis. lia.
Qed.

Lemma import_iovecs_accesses_avoid : forall (H : word -> bool) mp a n,
  0 <= a -> a + 16 * Z.of_nat n <= 2^64 -> (n <= 1024)%nat ->
  (forall i, (i < 16 * n)%nat -> H (wa (a + Z.of_nat i)) = false) ->
  ranges_avoid H (import_iovecs_accesses mp (wa a) (Z_to_bv 64 (Z.of_nat n))).
Proof.
  intros H mp a n Ha Han Hn Hvis. unfold import_iovecs_accesses.
  destruct (bv_eqb (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 1)) eqn:E1.
  - apply bv_eqb_eq in E1. apply (f_equal bv_unsigned) in E1. rewrite !unsigned_lit in E1 by lia.
    destruct (negb _); [apply ranges_avoid_nil'|]. unfold iovec_entry_accesses.
    repeat match goal with |- context [read_u64 ?m ?x] => destruct (read_u64 m x) end;
      try apply ranges_avoid_nil'; (apply ranges_avoid_cons; [|apply ranges_avoid_nil']).
    all: first
      [ apply (range_avoids_of_visible H a 16); [lia| lia|]; intros i Hi; apply Hvis; lia
      | replace (wa a + 8)%bv with (wa (a + 8))
          by (rewrite wa_add; change (bv_unsigned (8%bv : word)) with 8; reflexivity);
        apply (range_avoids_of_visible H (a + 8) 8); [lia| lia|]; intros i Hi;
        replace (a + 8 + Z.of_nat i) with (a + Z.of_nat (8 + i)) by lia; apply Hvis; lia ].
  - destruct (bv_eqb _ (Z_to_bv 64 0)); [apply ranges_avoid_nil'|].
    destruct (IOV_MAX <? _); [apply ranges_avoid_nil'|]. destruct (negb _); [apply ranges_avoid_nil'|].
    unfold word_to_nat. rewrite unsigned_lit by lia. rewrite Nat2Z.id.
    apply copy_iovecs_accesses_avoid; assumption.
Qed.

Lemma iov_prefix_accesses_avoid : forall (H : word -> bool) iovs (bufs : list (list byte)) left,
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
             0 <= bv_unsigned (fst iov) /\ bv_unsigned (fst iov) + Z.of_nat (length bs) <= 2^64 /\
             (forall i, (i < length bs)%nat -> H (wa (bv_unsigned (fst iov) + Z.of_nat i)) = false)) iovs bufs ->
  ranges_avoid H (iov_prefix_accesses iovs left).
Proof.
  intros H iovs bufs left HF. revert left.
  induction HF as [|[b l] bs iovs bufs (Hl & Hlen & Hb0 & Hb1 & Hvis) _ IH]; intros left;
    destruct left as [|left]; cbn [iov_prefix_accesses]; try apply ranges_avoid_nil'.
  cbn [fst snd] in *. subst l.
  destruct (Nat.eqb _ 0); [apply IH|]. apply ranges_avoid_cons; [|apply IH].
  rewrite <- (wa_unsigned_id b). rewrite word_to_nat_bounded_eq_min.
  unfold word_to_nat. rewrite unsigned_lit by lia. rewrite Nat2Z.id.
  apply (range_avoids_of_visible H); [lia| lia|]. intros i Hi. apply Hvis. lia.
Qed.

Section WV.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Lemma writev_at_transfer : forall (H : word -> bool) ms fd bufs, H_off_segments segs H ->
  at_node segs (NWritev fd bufs) (restrict H ms) ->
  at_node segs (NWritev fd bufs) ms /\
  (exists iovs : list (word * word),
     bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (iovec_bytes iovs) /\
     (forall i, (i < length (iovec_bytes iovs))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) /\
     Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                            bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                            bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs /\
                            (forall i, (i < length bs)%nat -> H (wa (bv_unsigned (fst iov) + Z.of_nat i)) = false)) iovs bufs).
Proof.
  intros H ms fd bufs HH (Hsvc & Hfd & Ha0 & Ha2 & Hcnt & Htot & Hrom & Hiotop & iovs & Hiov & Hbufs).
  rewrite restrict_mem, restrict_areg in Hiov. destruct (bytes_at_restrict segs H HH _ _ _ Hiov) as [Hiov' Hvis].
  assert (HF : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                            bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                            bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs /\
                            (forall i, (i < length bs)%nat -> H (wa (bv_unsigned (fst iov) + Z.of_nat i)) = false)) iovs bufs).
  { eapply Forall2_impl; [|exact Hbufs]. intros iov bs (Hl & Ht & Hb). rewrite restrict_mem in Hb.
    destruct (bytes_at_restrict segs H HH _ _ _ Hb) as [Hb' Hv]. auto. }
  split.
  - split; [exact Hsvc|]. split; [exact Hfd|]. split; [exact Ha0|]. split; [exact Ha2|]. split; [exact Hcnt|].
    split; [exact Htot|]. split; [exact Hrom|]. split; [exact Hiotop|]. exists iovs. split; [exact Hiov'|].
    eapply Forall2_impl; [|exact HF]. intros iov bs (Hl & Ht & Hb & _). auto.
  - exists iovs. split; [exact Hiov'|]. split; [exact Hvis| exact HF].
Qed.

(* WAY D. The facts of a writev node over a list L and a state m (as writev_at_transfer gives them over the image's
   own list): the node itself, the iovec array and every buffer readable over L, and all of them visible. *)
Definition wv_facts (L : list Segment) (H : word -> bool) (m : machine_state) fd bufs (iovs : list (word * word)) : Prop :=
  at_node L (NWritev fd bufs) m /\
  bytes_at L (ms_mem m) (bv_unsigned (areg m 11)) (iovec_bytes iovs) /\
  (forall i, (i < length (iovec_bytes iovs))%nat -> H (wa (bv_unsigned (areg m 11) + Z.of_nat i)) = false) /\
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at L (ms_mem m) (bv_unsigned (fst iov)) bs /\
                         (forall i, (i < length bs)%nat -> H (wa (bv_unsigned (fst iov) + Z.of_nat i)) = false)) iovs bufs.

(* They hold over the run's list at the run's ROM: every one is a positive fact (bytes the image's list reads, the
   longer list reads the same: first match), and the node's ROM conjunct is the run's ROM by construction. *)
Lemma wv_facts_lift : forall L tail H m fd bufs iovs,
  wv_facts L H m fd bufs iovs ->
  wv_facts (L ++ tail) H (set_rom (Common.PropExec.seg_rom (L ++ tail)) m) fd bufs iovs.
Proof.
  intros L tail H m fd bufs iovs (Hat & Hiov & Hvis & HF).
  split; [|split; [exact (bytes_at_app_tail L tail _ _ _ Hiov)| split; [exact Hvis|]]].
  - destruct Hat as (Hsvc & Hfd & Ha0 & Ha2 & Hcnt & Htot & Hrom & Hiotop & iovs0 & Hiov0 & Hbufs0).
    split; [exact Hsvc|]. split; [exact Hfd|]. split; [exact Ha0|]. split; [exact Ha2|]. split; [exact Hcnt|].
    split; [exact Htot|]. split; [reflexivity|]. split; [exact Hiotop|]. exists iovs0.
    split; [exact (bytes_at_app_tail L tail _ _ _ Hiov0)|].
    eapply Forall2_impl; [|exact Hbufs0]. intros iov bs (Hl & Ht & Hb). split; [exact Hl|]. split; [exact Ht|].
    exact (bytes_at_app_tail L tail _ _ _ Hb).
  - eapply Forall2_impl; [|exact HF]. intros iov bs (Hl & Ht & Hb & Hv). split; [exact Hl|]. split; [exact Ht|].
    split; [exact (bytes_at_app_tail L tail _ _ _ Hb)| exact Hv].
Qed.

(* The call's outcomes, derived from those facts over ANY list and state that have them: the script is the one
   ast_writev ran over the image's list, with the list and the state as parameters. WHAT THE CALL READS: the iovec
   array (16 bytes per entry at a1) and the buffers' bytes, through the input's read view (`in_mem`): the facts
   above say every one of those bytes is held over L. It writes no user memory. *)
Lemma writev_node_char : forall L (H : word -> bool) m mo fd bufs iovs,
  wv_facts L H m fd bufs iovs ->
  (1 <= length (concat bufs))%nat ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd)) ->
  m_channel_reader mo = true ->
  ms_svc_pending m = Some (Z_to_bv 64 66) /\
  exists CA,
    (forall o, syscall_spec (sys_input L m (Z_to_bv 64 66)) mo o <->
       exists k, (1 <= k <= length (concat bufs))%nat /\
         o = Ok (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k))
                mo (map (WriteEv (Z_to_bv 64 fd)) (firstn k (concat bufs)))) /\
    ranges_avoid H CA /\ (forall k, ranges_avoid H (iov_prefix_accesses iovs k)).
Proof.
  intros L H m mo fd bufs iovs (Hat' & Hiov & Hvisa & HF) Hnb Hfdl Hrd.
  pose proof Hat' as (Hsvc & Hfd & Ha0 & Ha2 & Hcnt & Htot & Hrom & Hiotop & _).
  unfold MAX_RW_COUNT in Htot.
  assert (Hbufs : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                               bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                               bytes_at L (ms_mem m) (bv_unsigned (fst iov)) bs) iovs bufs).
  { eapply Forall2_impl; [|exact HF]. intros iov bs (Hl & Ht & Hb & _). auto. }
  destruct (iovs_ok_of_at L _ _ _ Hrom Hbufs ltac:(lia)) as [Hok HlenT].
  pose proof (Forall2_length Hbufs) as Hleq.
  assert (Hw : w_is0 (Z_to_bv 64 fd) = false) by (destruct Hfd as [-> | ->]; reflexivity).
  set (i := sys_input L m (Z_to_bv 64 66)).
  assert (Hsp : forall o, syscall_spec i mo o <->
            writev_spec (Z_to_bv 64 fd) (areg m 11) (Z_to_bv 64 (Z.of_nat (length iovs))) i mo o).
  { intros o. subst i. rewrite syscall_spec_66 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2, Hleq.
    rewrite fd32_id by (rewrite unsigned_lit; destruct Hfd; lia). reflexivity. }
  assert (Hcnt32 : iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))) = Z_to_bv 64 (Z.of_nat (length iovs))).
  { unfold iovcnt32, abi_low32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. }
  assert (Himp : import_iovecs (in_mem i) (areg m 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs)))) = ImpOk iovs).
  { rewrite Hcnt32. subst i. rewrite in_mem_si. rewrite <- (wa_unsigned_id (areg m 11)).
    pose proof (bytes_at_in _ _ _ _ Hrom Hiov) as Hin.
    apply (import_iovecs_bytes_in iovs bufs); [exact Hin| exact HlenT| lia | unfold TASK_SIZE; lia | unfold MAX_RW_COUNT; lia]. }
  set (bs := concat bufs) in *.
  assert (Htotal : iovs_total iovs = Z.of_nat (length bs)) by (subst bs; eapply iovs_total_ok; exact Hok).
  assert (Hg : gather_iovecs (in_mem i) iovs = Some bs) by (subst i bs; rewrite in_mem_si; apply gather_iovecs_ok; exact Hok).
  set (CA := import_iovecs_accesses (in_mem i) (areg m 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))))).
  assert (Hchar : forall o, syscall_spec i mo o <->
            exists k, (1 <= k <= length bs)%nat /\
              o = Ok (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k))
                     mo (map (WriteEv (Z_to_bv 64 fd)) (firstn k bs))).
  { intros o. rewrite Hsp.
    apply (writev_chan_outcome _ _ _ i mo o (Z_to_bv 64 fd) iovs bs Hfdl Hw Hrd Himp); [|exact Hg| lia].
    rewrite Htotal. unfold MAX_RW_COUNT. subst bs. lia. }
  assert (HavCA : ranges_avoid H CA).
  { subst CA. rewrite Hcnt32. rewrite <- (wa_unsigned_id (areg m 11)). pose proof Hiov as (Hb0 & Hb1 & _).
    rewrite length_iovec_bytes in Hb1, Hvisa.
    apply import_iovecs_accesses_avoid; [lia| lia| lia|]. intros k Hk. apply Hvisa. lia. }
  assert (HavP : forall k, ranges_avoid H (iov_prefix_accesses iovs k)).
  { intros k. apply (iov_prefix_accesses_avoid _ iovs bufs k).
    clear -HF HlenT. induction HF as [|iov bs0 iovs bufs (Hl & Ht & Hb & Hv) _ IH]; [constructor|].
    inversion HlenT as [|? ? ? ? (_ & Hlen63 & _) HT']; subst. constructor; [|apply IH; exact HT'].
    pose proof Hb as (Hb0 & Hb1 & _). split; [exact Hl|]. split; [exact Hlen63|]. split; [exact Hb0|]. split; [lia| exact Hv]. }
  split; [exact Hsvc|]. exists CA. split; [exact Hchar|]. split; [exact HavCA| exact HavP].
Qed.

Theorem ast_writev : forall A Pm PM (K : nat -> machine_state -> Prop) KM fd bufs,
  (1 <= length (concat bufs))%nat -> mat_stable KM ->
  (forall ms, Pm ms -> at_node segs (NWritev fd bufs) ms /\
     forall k, (1 <= k <= length (concat bufs))%nat -> K k (nretA ms (eff0 (Z_to_bv 64 (Z.of_nat k))))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd)) /\ KM mo) ->
  wnode segs (AST segtop A Pm PM) (Z_to_bv 64 fd) (concat bufs) (fun k => AST segtop A (K k) KM).
Proof using Hwx Hsegs.
  (* WAY D: the node's facts are taken over the image's list and ROM (writev_at_transfer), lifted to the run's list
     and ROM by first match (wv_facts_lift), and the call's outcomes are derived THERE (writev_node_char at the
     run's input): RzCPS.ast_node_rz then gives the node for the run. *)
  intros A Pm PM K KM fd bufs Hnb HKM Hm HM T [ms mo] Hc Hkont.
  pose proof (AST_off segs segtop Hsegs A Pm PM _ Hc) as HH. pose proof Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (_ & _ & _ & _ & _ & Hrd).
  destruct (Hm _ HPm) as (Hat & HK). destruct (HM _ HPM) as (Hfdl & HKMm).
  destruct (writev_at_transfer _ ms fd bufs HH Hat) as [Hat' (iovs & Hiov & Hvisa & HF)].
  assert (Hw0 : wv_facts segs (HID A mo) ms fd bufs iovs).
  { split; [exact Hat'|]. split; [exact Hiov|]. split; [exact Hvisa| exact HF]. }
  apply (ast_node_rz segs segtop A Pm PM (wr_index (concat bufs)) (wr_full (concat bufs) Hnb)
           (fun k => map (WriteEv (Z_to_bv 64 fd)) (firstn (proj1_sig k) (concat bufs)))
           (fun k => K (proj1_sig k)) (fun _ => KM) ms mo (Z_to_bv 64 66) (fun k => T (proj1_sig k)) Hc).
  - exact (proj1 (writev_node_char segs (HID A mo) ms mo fd bufs iovs Hw0 Hnb Hfdl Hrd)).
  - intros tail Htail.
    destruct (writev_node_char (segs ++ tail) (HID A mo) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo fd bufs iovs
                (wv_facts_lift segs tail (HID A mo) ms fd bufs iovs Hw0) Hnb Hfdl Hrd) as (_ & CA & Hchar & HavCA & HavP).
    exists (fun k : wr_index (concat bufs) =>
              mkEffectU (Z_to_bv 64 (Z.of_nat (proj1_sig k))) [] [] [] [] (CA ++ iov_prefix_accesses iovs (proj1_sig k))),
           (fun _ => mo).
    split. { intros [k Hk]. apply Hchar. exists k. split; [exact Hk| reflexivity]. }
    split. { intros r Hr. apply Hchar in Hr as (k & Hk & ->). exists (exist _ k Hk). reflexivity. }
    split. { intros k. apply no_spurious_sysno. vm_compute. intuition congruence. }
    split. { intros _. apply vm_same_refl. }
    split. { intros k. repeat split; reflexivity. }
    split. { intros [k Hk]. unfold syscall_effect_accesses. cbn [eff_copyins eff_writes write_accesses proj1_sig]. rewrite app_nil_r.
             apply ranges_avoid_app; [exact HavCA| apply HavP]. }
    split. { intros [k Hk]. cbn [proj1_sig]. exact (HK k Hk). }
    intros _. exact HKMm.
  - intros _. exact HKM.
  - intros [k Hk] c' Hc'. exact (Hkont k c' Hk Hc').
Qed.

End WV.

