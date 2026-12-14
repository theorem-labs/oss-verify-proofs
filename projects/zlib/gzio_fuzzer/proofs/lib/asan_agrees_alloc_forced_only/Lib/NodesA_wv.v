(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (writev's channel-reader flag; walks over the binary's own segments lifted to the run's segment list; the iovec descriptors' access ledger). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/Lib/NodesA_wv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 114 of its 275 lines of code are new or changed and 89 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Lib/NodesA_wv.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import CatSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_c_NodesA_wv () := KReplay.lz_vm "##yHI47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state!smM5State5Model!u1>3na!uP$5stdpp9bitvector;definitions2bv00K!uS=N02!sD=8positive!sKI3!tx25Peano2le!tP/!u:72!sEA1C!sE;6lengthC46Stdlib5Lists4List6concatC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stable!ud3Logic3and00!tDnNodes7at_nodeK!s~r4node01!vCs5nretA!u{s4eff0C!{T@7Z_to_bvC5!y#&6ZArith6BinInt1Z6of_nat!x%82eq!|{>6option!}{S7FdEntry00C!s^P9fd_lookup!s^Q5m_fdsK!u<C1K!u<Y!yAj2AS8ShapeAlg4TSet!vsK3Run6config!|tp!zu$3AST!szs2rz!vQu5t_alt!s~u8wr_index!t%u6t_emit!#7p+!#7Q$7ListDef3map!#;dQevent00K!s\W2!tV;6firstn!#9g16Specif9proj1_sigK!zmV!#6dm6NodesA7AST_off!wtmAsanAcct>H_off_segments!|wtHIDC!vaN9cfg_model!#:Hsmacct!v_u8restrict!u]O6!u]$!w4t2HZ!uWu4A_wfI!s}uMInv!#;rR8m_halted!#;=C2!#I}<bool!#9Ij!uH/=ranges_from_b!#>CQm_vm_lazyK!u-A1!#A#;2le!sB<3pow!#J9=Z!#IlH1!uJQ@m_channel_readerC:!{Uk9!#5m$_wv2WVBwritev_at_transfer!#C|9x!#?0n3Mem8bytes_a!~[L!#PE16ms_mem!#Fi@;bv_unsigned!#H8saregK!#PfC1K!vo74Tru!y+$!se?4BvWf!u,s;iovec_!wD$!#=X1!#QA&t!xXq2wa!|l=add!}mB2I!#Qo57Forall200!#RU;3snd!sC=fst!w_83and01!|}z8wv_fac!#>jt;as!#RZ$_!#Gpv7wr_fullC!vO75proj1!}{Z>ms_svc_pending!#F[KMonad7outcom!#[yS=SyscallEffect!yX4!xv&iff!#7ZLpecs<s!s}%_spec!#C?Osys_inputK!uvY!#Q^Q!uv21!}6=list01!#TzQMemCopy!}P?ap!#T_QCiov_prefix_accesses!#?lt<!#?l%avoid!~az@!#<`%!}c$char!v|K<MemImageType7S!#K;$!#U5t7tail_ok!s~tset_rom!s~i6Common8PropExec7seg!t+$!w{y=!#7^&_lift!#368no!#L5ODspurious_refusal_cfg!{9jFO5RzCfg6rz!s|m!x9-vm_same!s~s6io_e!#6tNtateG!#6t&effect!~|+K!#FE:1!#F_1!#W]%3sig!#kH3!sB/!#CN82eq!#k@3!s@%8eq_ind_r!y+OL!y+4not!s2'!w6m!#Xi%<!x7&_refl!#N3Qeff_zeros!s^Q:eff_unmap!s_Wcopi!#8Gv@!#8G-_app!#p:69app_nil!x@M!u0%;!u0&yin!ujR>write!#;7+!vOU!sg$!#EDm!#5l+5wnode".
Ltac2 kr_t_NodesA_wv () := "C47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses>flip_ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsGrewrite_relation_eq_domC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes6lengthI46Stdlib5Lists4List7Forall200C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List9app_assocC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib5Lists7ListDef3mapC4ELinuxProcessSemantics?LinuxProcessSem3Run9is_prefixC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg?is_prefix_app_rC47Corelib7Classes9MorphismsBpointwise_relationC4ELinuxProcessSemantics?LinuxProcessSem3Run>is_prefix_reflC4ELinuxProcessSemantics?LinuxProcessSem3Run?is_prefix_transC47Corelib7Classes;EquivalenceEpointwise_equivalenceC47Corelib4Init9Datatypes3appC5ARocqVerifyHarness?AgentSubmission2AS6CatSimBis_prefix_app_monoC46Stdlib5Lists4List7map_appC46Stdlib5Lists4List:Proper_mapC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8wr_indexC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg5t_altK5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes01C4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufC47Corelib4Init5Logic6eq_indC46Stdlib5Lists4List<firstn_skipnK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes3nat02K4ELinuxProcessSemantics?LinuxProcessSem5State5event02I47Corelib4Init5Peano2le00C47Corelib5Lists7ListDef6firstnC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg6t_emitK47Corelib4Init6Specif3sig01K47Corelib4Init5Logic3and01C47Corelib5Lists7ListDef5skipnI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2eq00C47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses>eq_equivalenceC47Corelib7Classes?RelationClassesEEquivalence_ReflexiveC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes?RelationClasses8symmetryK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg7wr_fullI47Corelib4Init5Logic3and00C46Stdlib5Lists4List:firstn_allC56Stdlib5Arith8PeanoNat3Nat7le_reflK47Corelib4Init9Datatypes4list01C46Stdlib5Lists4List9skipn_allC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4t_eqC47Corelib4Init6Specif9proj1_sigI47Corelib4Init9Datatypes3nat00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00K47Corelib7Numbers7BinNums8positive03C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4TSetK47Corelib4Init9Datatypes3nat01I47Corelib4Init6Specif3sig00I47Corelib4Init5Logic2or00C47Corelib7Program6Basics4implC47Corelib7Classes?RelationClasses>impl_ReflexiveC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS=ast_node_coreC47Corelib4Init5Logic3notc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wv5wnodeC47Corelib4Init5Peano2ltC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3cpsC46Stdlib5Arith6Wf_nat4ltofC46Stdlib5Arith6Wf_natAwell_founded_ltofC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS4cpsEI5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes00C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib5Arith8PeanoNat3Nat6eq_decI47Corelib4Init6Specif7sumbool00C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlgArealizes_nonemptyC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg=t_emit_nil_eqC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8t_eq_symK5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes03C56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses9not_morphC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega7Formula01C47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib5Lists4List<length_skipnC47Corelib4Init5Logic7f_equalC46Stdlib9micromega;ZifyClasses5mkrelK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wv;t_alt_wall'C47Corelib4Init2WfFwell_founded_inductionC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C56Stdlib6ZArith4Znat5Nat2Z6inj_ltK46Stdlib9micromega=RingMicromega3Op201C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00K46Stdlib9micromega:ZMicromega;ZArithProof01K45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitions;bv_unsignedC5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waC45stdpp9bitvector;definitions6bv_addC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes6wa_addK47Corelib4Init5Logic4True01I47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init3Nat3mulC4ELinuxProcessSemantics?LinuxProcessSem5StateDcopy_iovecs_accessesC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<ranges_avoidC5ARocqVerifyHarness?AgentSubmission3Lib6NodesAAranges_avoid_nil'I47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State@read_iovec_entryC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C5ARocqVerifyHarness?AgentSubmission3Lib6NodesAGrange_avoids_of_visibleC47Corelib4Init3Nat3addc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wv8wa_add16C5ARocqVerifyHarness?AgentSubmission2AS8AsanAcctAranges_avoid_consC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses3injK47Corelib4Init9Datatypes4bool02C46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addI4ELinuxProcessSemantics?LinuxProcessSem5State9iov_entry00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C45stdpp9bitvector;definitions7Z_to_bvC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC4ELinuxProcessSemantics?LinuxProcessSem5State:access_okbC47Corelib4Init9Datatypes4negbK47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z3ltbC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqC5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z6to_natc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wvJcopy_iovecs_accesses_avoidC56Stdlib6ZArith4Znat5Nat2Z2idC4ELinuxProcessSemantics?LinuxProcessSem5StateFimport_iovecs_accessesC4ELinuxProcessSemantics?LinuxProcessSem5State7IOV_MAXC47Corelib4Init9Datatypes3sndC4ELinuxProcessSemantics?LinuxProcessSem6BvBaseCword_to_nat_boundedC56Stdlib5Arith8PeanoNat3Nat3eqbC4ELinuxProcessSemantics?LinuxProcessSem5StateCiov_prefix_accessesC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<range_avoidsC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specC4ELinuxProcessSemantics?LinuxProcessSem6BvBaseJword_to_nat_bounded_eq_minC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes>wa_unsigned_idC46Stdlib5Lists4List;Forall2_indC56Stdlib6ZArith4Znat5Nat2Z7inj_minC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct>H_off_segmentsC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct8restrictC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingK47Corelib4Init9Datatypes6option01C5ARocqVerifyHarness?AgentSubmission6Common8PropExec7seg_romC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes;iovec_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC5ARocqVerifyHarness?AgentSubmission3Lib3Mem8bytes_atC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4aregC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct9mrestrictC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<restrict_memC5ARocqVerifyHarness?AgentSubmission3Lib6NodesA=restrict_aregC5ARocqVerifyHarness?AgentSubmission3Lib6NodesAAbytes_at_restrictC46Stdlib5Lists4List<Forall2_implK5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4node01C5ARocqVerifyHarness?AgentSubmission3Lib5Nodes7at_nodeC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC46Stdlib5Lists4List6concatC4ELinuxProcessSemantics?LinuxProcessSem5State<MAX_RW_COUNTI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS:mat_stableC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4eff0C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS5nretAC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3ASTK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01C5ARocqVerifyHarness?AgentSubmission3Lib6NodesA7AST_offC4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3HIDC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS5macctC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS2HZc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wvBwritev_at_transferC45stdpp9bitvector;definitions4BvWfC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes=iovs_ok_of_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes6iov_okC46Stdlib5Lists4List>Forall2_lengthC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputI4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00C4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specC4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite;writev_specC47Corelib4Init5Logic3iffC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec?syscall_spec_66C47Corelib7Classes?RelationClasses;reflexivityC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7fd32_idC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a2_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a1_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a0_siC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9mod_smallC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite8iovcnt32C4ELinuxProcessSemantics?LinuxProcessSem5State6in_memC4ELinuxProcessSemantics?LinuxProcessSem5State=import_iovecsK4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import01C5ARocqVerifyHarness?AgentSubmission3Lib5Nodes;bytes_at_inC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8bytes_inC5ARocqVerifyHarness?AgentSubmission3Lib5NodesFimport_iovecs_bytes_inC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes9in_mem_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes=iovs_total_okC4ELinuxProcessSemantics?LinuxProcessSem5State:iovs_totalC4ELinuxProcessSemantics?LinuxProcessSem5State=gather_iovecsC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes@gather_iovecs_okC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecCwritev_chan_outcomeC5ARocqVerifyHarness?AgentSubmission3Lib5NodesBlength_iovec_bytesc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wvLimport_iovecs_accesses_avoidK46Stdlib5Lists4List7Forall201K46Stdlib5Lists4List7Forall202c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wvIiov_prefix_accesses_avoidC5ARocqVerifyHarness?AgentSubmission3Lib6NodesA<vm_same_reflC4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesC4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct@ranges_avoid_appC46Stdlib5Lists4List9app_nil_rC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesC4ELinuxProcessSemantics?LinuxProcessSem5State>write_accessesC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct7node_okC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01K4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C5ARocqVerifyHarness?AgentSubmission3Lib3Mem3mrdC46Stdlib5Lists4List9nth_errorI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEC47Corelib7Classes?RelationClasses>iff_TransitiveI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00C47Corelib7Classes?RelationClasses=iff_ReflexiveI4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(*
   Proved here, locally, so that only this text and its readers rebuild. *)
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
     the stored term spells `realizes segs`). The source is an earlier Lib/NodesA_wv.v (cpsE_write_all and its proof). Three changes against it: the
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

(* The facts of a writev node over a list L and a state m (as writev_at_transfer gives them over the image's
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
  (* In the run's form (`rz`): the node's facts are taken over the image's list and ROM (writev_at_transfer), lifted to the run's list
     and ROM by first match (wv_facts_lift), and the call's outcomes are derived THERE (writev_node_char at the
     run's input): RzCPS.ast_node_rz then gives the node for the run. *)
  ltac2:(KReplay.run1z_chk (kr_c_NodesA_wv ()) [] "#%xyp%1p%2p%3p%4p%5p'2g0000S10g000PS11g0010S12Q12O2O!s5$NS13p-0i201xpB1120g002US14p-0!s7+3KS15Q!sP$pB100!s+&Q!sL'!s2$2Q10Q!t;$3jS16g004MS17g004kS18Q!s%$g005PS19O1O1O1S1:!s,%;O1S1<!ta$65S1=g006OS1>g006nS1?!s@$7MS1@Q1;g007mS1AQ1;f0O2O2O2g008Hf3O1Q13f8f0!sV$9cS1Bg00:>S1Cp,4segsg00;VS1Df5f4O2f1O3Q15Q1BQ1=Q1>Q1?O1f0O2S1EQ1=f0Q!t?$Q!t:%5!t:%O2f9f1g00<mS1Ff3g00>Cg00?XS1GQ17Q!ub'Q1:O1S1H!uY%IO1S1Jg00@>S1Kf1O1O2S1LO1S1MO2O2!ve%i211k!w>$1!s9,22ms!s:$2Q14!uU%Q!uP$@^S1Ng00A8S1Og00AZS1P!ur$BRS1Qg00CJS1Rf1O1Q1GQ1Jf6O2S1S!vO$D>S1TQ1Pg00D`S1UQ1SO1O2O3f7!tl%!tM'32mo!tM$3Q15g00EX!s@%g00FoS1VQ1Vg00GdS1Wp,6segtopf=f<f;f0O5!v~$V!w%2!ur$XQ1=f1!w%0:O2S1Y!w+%Q!su/Af>f2O1f=f1O5g00I8S1Z!xB&f2f7f3O1O3!z[/i242c'!u-$4!vo%Q!sX-g00JKS1[g00KcS1\!tN&9O2O1S1]Q1]g00M>S1^g00NWS1_!z7%O3S1`g00OiS1a!vr&;!|[&P_S1b!sM%Q>S1c!up$!ys%!yd6;!yd'i251npB0125f!t-$dQ1YO3O4f5Q1dO1O2i261i!sH$6O2!u\1f0Q13Q14!vK0@f?f>g00Q^S1ef!{7$!wN0!w?6=!t\'!so0DfA!w<$@f1O5!v]/f:!w75!w1/g00RS!sT&!su+p,5H!se$BfAf@Q1ef3f2O2S1ff1O8g00Sl!}\,UMS1gfBg00VaS1hQ1f!z[$2f!tp1CfBfAQ1ef4f3!u\%Bg00WWS1i!u=-Q1hQ1e!~R%S1jO1S1kO3Q1BfCg00XmS1lQ1gfDQ1k!|%$ZHS1mQ1j!tA$1Q1BfBQ1k!xS$[;S1nfDQ1j!vN'!v4'Q1ef6f5O2Q1[Q!yh+?!yh%oQ1oQ1^Q!y^$Q1`Q!yT+A!t1%b!s>$!yJBA!wl'!yE/p!sC&@O2!yL$;Q1p!}u%!yG'f0Q!v,/F!v,&7f6O2O1!v#%FQ!uz%G!sC&8f7O2S1qO1S1rO2Q1mQ1q!v-,EQ1rO1Q1nfGQ1q!v%'BfG!sm&H!sm&9f8O2S1sO1S1t!sm&s!sm,FQ1t!sm%HQ1s!vn5:f9!vn2C!vn%uQ1u!vn9E!vnNE!vn7v!sC&D!vn&?Q1v!vn3fI!u^&J!u^&!#4i%wO1!u[&w!u[,I!sJ&<f;O2S1xO1!ui%KQ1x!vV'!sn'=f<O2S1y!sJ'LQ1y!v33>f=!v32G!v3%zQ1z!v39I!v3NI!v37{!sC&H!v3&CQ1{!v34L!u;&?f>!yo$!u8$OQ1ef@!{n$2f9!zG0Pf@!z;$g00\NS1|fQ!#:w&]eS1}fQfA!v<$Q1NQ1OQ16Q1JO1S1~O1S20g00_>S21fA!}O$`5Q!s?%2!sz$Q1Ng00`WS23g00a7S24g00bWS25fAO1!tS+!~N$cOS26!tY'coS27!sF+g00dKg00dhS2!#=k$9!uP$28g00eFS29Q!s%+!sD+S2:O1S2;!#@t$O2O2S2<Q1NQ!t[$ekS2=fAO1Q26O3!w4'!xR1CfB!xR2LO2S2>O1S2?Q2?!xU9N!xUNN!xU62@!sC&M!xU&HQ2@!#3R4|fS!wo$Q1}fTfD!wj+20Q21fDO1Q!wK,Q23Q24Q25fD!w<0Q!w7&Q!v7'Q2=!sa%!v20!t2$UfE!t22E!t2:E!t2EE!t20!w<1GfF!w<2P!|h$2AQ2A!w99R!w9NR!w97B!sC&Q!w9&LQ2B!w95}fWfG!u{2H!u{:H!u{EH!u{2!s|-I!s|:I!s|EI!s|-!vw1KfJ!vw2T!vw%CQ2C!vw9V!vwNV!vw7D!sC&U!vw&PQ2D!vw5!um'K!um:L!umEL!um0!se1M!seEM!se+!vR1OfN!vR2X!vR%EQ2E!vR9Z!vRNZ!vR7F!sC&Y!vR&TQ2F!vR8!uV'O!uVEP!uV-!s@1Q!s@&!un1SfR!un2\!un%GQ2G!un9^!unN^!un7H!sC&]!un&XQ2H!un4!u1/T!u1&f\!#>G%efUO2fVO2S2I!{S%BQ!#Q+'Q1Df`f_O2Q2IO3!tk>`!tk'fdf1Q1!#Bs&gfWO2fXO2Q!#P:-!#P5&!t94af`O2!sa&ffVO2fWO2!tF@aO2S2J!tI&e!tI/hfXO2fYO2S2K!tL6!x%1XfW!x%+2JO1S2LQ2L!wz9c!wzNc!wz7M!sC&b!wz&]Q2M!zj5!v6/cfbO2Q2K!v%@d!wI+h!u~/kf[O2f\!wI8f`fZfKO!#@9-PO1Q1QQ1RfZO!#T&&eO2S2!~2$TQ1PQ1UQ2NO!#Sx$ffZO1!sg:[!sg+fO2S2O!sg0O!sg&g!sM%!wS/]!t|%!|V-f!|V%PQ2P!wZ9hO2S2Q!w]Lh!w]7R!sC&g!w]&bQ2R!#3I6!u[1]O1Q2Q!uQ0Q!uQ&jf^O1g00fjQ1gfof_O2f`fjfif\f6O6!{d4jfiO2f`O3g00hTS2SQ10Q11Q1~Q1~O2S2TO1S2UQ2U!#Cv$hnS2V!#Q/+jES2Wfa!tA$kCS2XQ1Jg00kmS2Yfag00mBS2ZQ17Q!#Ck$[Q28Q2;O1S2\g00meS2]g00nAQ2[Q2\O2dO3S2^O!#]<$ndS2_f0O1O4!u/$5g010@S2`!vy+2_f!#Db'a!#3w%1gfrfbg010XS2bg011iS2cQ!tj$Q2YfcQ!t/%Q!#\G&O1O3g012FS2d!#TT,126g012fS2eQ2TQ1<!s+&!z5&~g013D!vG%!#^Y$GQ1JQ1K!ti%f0!yV%fO2O3S2gQ1BQ27Q!tW'g013aS2h!sf,O2S2iQ2fO2Q28!#^U,!s%~!s%:I!#HX%!s$q2S2j!u{$!yU'Q2WfcO1Q2if0O4Q15Q!xG,f!xB&k!xB,tfdQ2b!v_+Q!vZ+3!#;t$!x;+S2lO3Q!x93!}2%i272bs!|l$7i283iov!s3$8f0fjO5!sI%94iov!sK%9O2!#9%5kfjO2faO3Q2SQ!|''!uO1bO1!z0,bQ2Z!{G%Q2]O3S2m!s}$!{B1Q!{#/sfc!uc1YfdQ!s]&!zu/!u]4Q!zk5!z:&!wC5d!wC1!w2-ufeQ!vd>!v^%!vW+k!vW%!vO'!#6W0bfa!#6W1k!wk%nQ2n!#6W8m!#;3Mm!#6T6o!sC&l!#6T%gQ2o!#;3@mflO2fc!x@?e!x@/eQ!x2Evff!x23g!x2tg!x2<xfh!x2Nn!x22!u}<f!u}/f!u}Fwfg!u}3h!s]&S2p!v$mh!v$<yfi!v$No!v$/!{21ffe!{22o!{2%qQ2q!{29q!{2Nq!{27r!sC&p!{2&kQ2r!#H;4U!v,9p!w_?!v5$!w_1j!z^tj!w\<{fk!w\Nq!w\%!t-4i!zM/i!zM-1!ul/!#>o/2!#>o$!tX,zfj!v#3k!z`+s!v&mk!v&<|fl!v&L1frO5!#6d2jfi!zX2s!zX%tQ2t!zX9u!zXNu!zX7u!sC&t!zX&oQ2u!zX5!uw4sQ2_f3!wd<5!wd3}fm!wd3n!zetn!wa;p+01@fo!wdL4fu!wd%!uQ66!uQ3~fn!uQ3o!uQto!uQ?Afp!uQL5fv!#u--Q1efnfm!z52w!z5%vQ2v!z59y!z5Ny!z57w!sC&x!z5&sQ2w!#=s4!wB38!wB2!us+!wE1q!~V+x!wHmr!wH?Dfs!wHL8fyO5g014>S2y!#@O0{fzO2fq!#\?%!tL/qO1Q2xQ2_f9O1O4S2z!z[8:!v?6Cfr!v?3s!z^HS2{!v?Os!v??Eft!v?L9fzO5S2|O2S2}O2f=Q2yQ2zQ2}f5!s1${Q2|f1f0O4O4O4g014Y!vc+!y&'O2fqf{fzf9O6g0169!sH&!#}1++01B!sS$!~|$!{c,{O2S2~O1S30g017UQ2~fzO2Q30!{o6}!{oN}!{o1S31!{r$32!sF&|!{r%!sD$1Q30!tf%32O1!s9+f~pB0000frfq!#Qa%!#Pu$29Q!$0D$O1O2S33Q30fw!sb-fpg018o!wZ$0g019JS34!{:$1TQ1~Q33O2S35O3Q!#V;/5O2S36O1S37Q37Q1Bg01:PS38g01;HS39O1g01<FS3:g01<_S3;g01=ZS3<!w6&ftQ33O3fsf0!t'&!vA+!vD9~O2S3!$&z%Q1NQ38Q39O1f1g01>PS3>Q39g01?HS3?!#T\'f0!un%@g01@FS3A!u7'<O2O1S3BQ3AQ2TO1S3CQ3CQ3Ag01@fS3D!u7$A^S3EQ36f2g01B;S3Ff=f0!wU$6ft!xe5!w`$!xh,f0Q3=O3!zM$3!xM&!}>$i2:1!$2f$:!vZ%C=S3G!}N,O2f0O2Q15Q!s<+DfsO2S3HQ3Ff<!$7R$!sg$!sv&;2CA!t-$;O2g01D\S3I!{b1BfqO2frfqf|f{f:f0fzfCfLO;O3Q10g01FDS3J!um$GCf0O1Q3IQ3EQ3J!wx'1O3S3KQ3Hg01H[S3Lg01J3S3MQ3KO1ftO2S3Nfsf~f}f<g01KQ!s`+Q3Hft!s?%f2O8f|fEfNO;!xZ$NQ20Q34Q3NO1Q!z%'!yn'!xU'Q3:Q3;Q3<!ta13O3S3OQ3LQ3MQ3OO1fvO2!yo%u!yoJ!~I$O2S3P!yr%S3Q!yu0Q!yp$Q3?Q3@Q3BQ!y?'Q3DO1Q!y5&Q3Ff?f0O2S3R!y3$v!y39B!y31P!y37!y-+!xk,Eft!y%6FfuO2S3SQ3Ff>!y%3!x{'O2!w'1!vH%!vb/2O3O1!#D_%!wER4O3S3T!s{'TO1fwO2S3U!wH%v!wHNBO2S3V!~<6!wEL@!}O+w!wB9C!wB1V!wBD3S!w94G!yv%R!w07!u`$\!uI,@O2S3WO1Q39!#:w$S3XQ3X!sM&3PO1Q14!s@'YQ3Y!v=$\Q3VO1S3Z!w676O3S3[!w6'[O1fy!{U&S3\fx!vJ%f2f0O1f1!$@j$!v$7D!#:;L!sU&S3]O!#C223^!sI,CO2S3_!vp'i2<1j!v?$<!yZ0;Q3\fx!y++\Q3]O1S3`Q3`!xb/2!u>&4!u>$3!u>=F!#7k$a!uAMFO2S3b!~G'c!uD,!sI,EO2S3d!uA'!sH$<O!$CG'=1r!uO$=!uO$Zg01M6S3eg01MOS3fg01NPS3g!u_%!wO$O4O1!v&-Zg01OfS3hfx!wi%!ya&!sD,Q>S3i!sb&1S3!vg/Z!zH,IfxO2S3kg01RUS3l!sW,m!sx1!um$Q3^!#qv%3kfyO2!sT&!{X'<!sN&E!ta&!u#&!vF%!s$'i2>3mdl!v0$>O2i2?3eff!s5$?O2f0!#3k,U!#3QT7O3S3n!{A'nO1!#B:$3O3fy!#3ND3d!#3A^C!#7`$oO3O6fz!z&,!yp'f0Q!y$,!#35<k!#353JfyO2S3pQ3FfB!#7H:!vCN8O3S3q!vC'qO1f{!vC'z!vC43c!v+YD!#6G'{!},9G!#6G0b!v8Ep!v84K!xM%o!v/5!v,$`!#63,rQ3r!#36&d!#63/sQ3s!#63&bO1S3t!vS7:O3S3u!vS'uO1f}!#63'vf|!#63JH!#63PHO2S3w!#3p&x!#66-y!sL,G!#IQ$!#3p$!#6-6vf|!s[%z!uy'wO1S3{Q3{!#61WJ!#61$|!u?MJO2S3!#Ki%!#6-6IO2S3~!#6-8!#6%,tQ3eQ3fQ3g!uK%!#5r6tQ3hf|!#5m5tQ!#5]/t!y^,Mf|O2S40Q!#5M1t!u1$Q3y!#5M%40f}!#5M6!sN$I!#5M>!#5F&!#5?,!}a5z!}01x!}0YFf0O2S41!}3$}!x/9I!}31w!#DpILf{!#Dp/40Q3FfE!#4B2!#41D;O3S42!|\&42O1f~!#41&}!#7NE~O!#7NX3Q3FfG!#4H'~!#7K,|!v+,~!v+D40f1!#491N!~n$41!u~,Q2SQ3{!#41+43Q4!#@A'~!#41-44Q44!#41&}O1S45!vS7>O3S46!vS'6O1p!#Fq$!#44$47p+01A!#47JL!}y$48!}yMLO2S49!}y3S4:!sI,KO2S4;!#4:?!tu&!#CE,49O1S4<Q4<!#4:WN!#6PPNO2S4=O!#47;MO2S4>!#47B45!#47+!uH'!#4:545Q3h!sD%!#4=345!#4=/4!yb-Qp!#P\%4?!#4@145!u:$Q4:!#4@&?!xs&!#4C3!sQ%M!#4CR!}m@=O3S4@!z@'@!z@%A!z@&p+01@!}sE4;!}sZ5Q3FfI!#53$AO3O6!tK$!y',!{2'f0Q!zB,!#5#AP!u'$O2f4!#5&+?Q4A!}|-!~P&?!$\7$!wl-R!w@&Q3FfJ!#5Y-Q2SQ4<!~W-BQ4B!{S'>!~W0CQ4C!~W&4=O1S4D!w=7BO3S4E!w='E!w=%F!~W+Fp+01E!~WKP!|>QPO2S4G!~T5H!sI,OO2S4I!~TA!tr%!~T/GO1S4JQ4J!~TXR!u<QRO2S4K!u<5L!sI,QO2S4MO3O4S4N!~Z@D!~Z-!uN&!~Z7D!~Z&E!~Z6D!~Z1D!yl,Up!#PL%4O!~Z3D!u@$Q4H!~Z'O!xv&!~Z5!sQ$Q!~ZS!tR'Sp!#T;$f7!{|,OQ3FfM!{M/g01S[S4P!x<$IO1S4Q!{Z-RQ4R!{o$J!{U-SQ4S!{U'MO1S4T!{U7EO3S4U!{U'U!{U%I!{U+Vp+01H!{UKS!y?QSO2S4W!vA%S4X!yB/YQ4K!y5%Z!{N=!tk%!sW%[!{Q'WO1S4\Q4\!{QXU!#=@$]!u;MUO2S4^O2S4_!u>%`!u>%S4a!#;30TO2S4b!#;3CT!{W-!uW&!{W7T!{W&H!{W6T!{W1T!z',Xp!#LV%4c!{W3T!uC$Q4Y!{W'c!xx&!{W5!sQ$T!{WMQ4QQ!#lP,!vt>4M!sf-5S4d!xK%eO1O2!#:I::Q3FfNQ4e!#E?$S4!#X/$1Q4PQ4Q!{w-gQ4g!ua$J!{o7DO3S4h!{o'h!{o%H!{o+ip+01G!#<%+!uC+4L!tk?;Q3FfOQ4L!tk'j!|N&!#5M&!{>7!t:%!#7f-KO1S4kQ4k!{;6!vyK!#_&&4l!|w/m!u4?=Q3FfQQ4m!#I:%!|G>!$]h$4n!|G&4mQ4W!{RDJ!{R-!w#&4j!{O2J!{O&G!{O6JQ3iQ4j!sV3!{T'W!s^$O2S4oQ3l!sO$O2S4p!sT/!u2$Q4L!{\'o!xe'4j!vL%q!{\'!#58$!{\EQ4Qp+01F!#x,$Q2y!{e$!z/5CO3S4r!z/'r!z/%G!z/+s!sk$!xQ&4f!s4%!wA8Q!#6t,4eQ4G!#>\@!t#%!xl%tQ2SQ4TQ4T!yoC4Y!y??<Q3FfPQ4!$^x$6!vb$Q!#7a&!xk5S4u!wD$Q!xn-!uf&4f!xn,S4v!sM'!xq$F!s'$!xp'S4w!sD'iQ4f!s[,x!s='!xv'V!s^&S4y!xv$f!y],S4z!sT%!xK$Q4e!xv'y!wT'4fO!#5Q'S4{!sQ&R!sy%!tB+|O2S4}O2S4~O2S50O2S51O2S52O2Q4Qg01T5S53Q15Q4d!~C-!xN'j!s4%!~t%f0!sN$X!w}+1B!yW7HO3S5!#r~&54!yW%L!#J?,Kf!#r+LWO2S55O2S56!{^$57!y$:!#JR<AQ3FfU!#UG&p+01M!zo9!$fH$5!#Ja+55!#Ja4S5!#@m%!u7JVO2S5:!#5:%5;!#L`S@Q3FfT!u4/L!u49W!u4%<!u4,:!u4%S5=!u7/!wy7IO3S5>!wy'>!wy%M!wy-Lf!%,-'S5?Q59!sl7JO3S5!#P$&5!#P$%N!sl-Mf!%/O'f;f0O1f0n2111000010120!s#%!tx$:!y|+5?!{4$:f0!#9O>5;!#=3%5Ag01TQS5B!s=$Af2f1O4O3S5C!#31>?Q3FfSQ5C!w/,K!w/9V!w/%D!#51%5CQ4^!w0'EQ4P!y+,!x]0!u3@7!u3'FQ!u-&Ff3f2!u-%G!u-?!y6%Q5G!y78!x}'Q5G!x~+Q!x~/f2Q2y!z}$!%7n+2O2Q1=f2Q!#Di$!u:/5E!u=5!$Fg$!vvAf2!vu8!vc'f2!vb-HO3f1g01TmS5I!tH,HO2!}B$2i2@1HpB212@i2A2Hk!u@$!$-2$!#I}$2i2B1si2C1an200112B!yv$112012C!#8I$Q2yQ4uQ52!t1+4t!#50-!#I1%!x:'4l!#4#S>Q3FfR!}q/J!#WP,]!#WP+!#HL%S5J!}_/!|}'K!tV1X!#3IS!#Ae$!tV/I!tV-n!tV,!#AP%S5L!#37BFO3S5M!~I'M!~I%J!~I-If1O3S5N!#6&%5N!u;1!#}</3!u;G!y^&0!y^A0!y^+!vh5!%BB$f1!#3yFK!#3y&f2f!#fE%!wH:3Q!vL2!yK=4Q!xO/!#Gj&bO1S5OQ5O!sQ/5!#34;5Af0O3S5P!#4{FP!vL@Q5P!vM-!#AG&!#=|$!#4l2f6!#3=%!#;4&!%?U%!#=,$!sO/7!u1-L!#=&A1!#=&7!#<p'1!#<p,!vM&!#<F'!#=C%QQ5!$5{/9!#KCO!st+ZO2S5R!#GU,!#KM$5S!w+?CQ3FfWQ5S!u<,O!#9%8!$~A-5S!tE,YO2S5T!wH7!#77/!w=$=f3!u+&5T!tw%!un/:!#7>54!u3?DQ3FfXf4!u2,P!u29[!#s,,4Q5R!t|'g01UGS5U!#:~<!$Sj$!tO;EQ3FfYf5!tO,Q!tO9!%#O$5V!tR&5!v],[O2S5!#4c%!tU+!y>2\O2S5XO1S5YQ5Y!#6:9!yAO!%$965Z!u`?GQ3Ff[Q5Z!ua,S!ua9!%%i-5Z!tB,]O2S5[!#Qn4012=Q!#_d$5WO1S5\Q5\!#?Z?!$Us$!tx;FQ3FfZf6!tw,R!tw9]!wZ%!#:b&6Q5X!wM'!vrN5[!vh5^!tnEQ5^!to8!t]'Q5^!t^+!vL'!#B5%!tT8X!tT/S5_f5f1O4S5`Q!#?f,!#76;_Q5`O3S5a!{SEQ5a!{T8!{B'Q5aQ!{6'O2O4f;f0O6!tf$@!s+$!#sI$2n20!#:`+1!#:`,!sL%1!sL7!#;1$i2D2HrpB212D!#Ay$!sX$D!ya&2yQ4vQ51!#P%$Ue!#R`0Q5IQ23Q2dO2O5!#:c&yQ4wQ50!sX%Vn!sR$O1i2E2_H!sJ$E!sJ$xQ4~Q4QQ2yQ1NQ2Ug01XLQ4fO1Q3C!%7G+Ug01YD!s>,S5bQ1NQ10!vk$g01Z=!sC&!v}%O3S5cO2!th$UQ3CO2S5dQ2yQ5bQ5cQ5dQ5I!sd'!sZ+2O4!$Qz'2yQ4zQ4}Q4QQ!#Rf'4p!#RI'5UQ37!#CV01O2S5eO3S5f!sB$!#T}&[p!#{D$!#EW$F1!#]f$Fg01[6!sI&Zp!$/,%5gf>Q5ef6!z&$1O5!t1%Q5f!tt$6!$~i%\Y!s;%O2O6Q3GQ5g!sN%g01]7!zK64a!{N&4a!xr$4O3S5h!zW?!uJ%Q5h!zW%S5i!w,$^!s'$nQ5iO1O1O3O2e!tN'l!s;%2e!zP%!z02!#H;>{Q4|!w-1q!w-'f_!sh%p+01WQ5h!#X=%5!$7H$O2Q5iO2!tBS4QfV!zA%!|_$!s$0i2G4HavP!sF$Gi2H5Hav!$Qo%H!t$-!|t8i2I5Hchar!s5$I!sU'10!}K>;!}K=!sL-E!sr+!~?6212Ci2J5Htai!ys%Ji2K4!s4+KQ30fz!sn%Q30!w-&31Q1V!%YU-p+01Ep+01B!#7A=3!#of&5j!sw$5f1O3!#~&%!%a7$!%[~'1fz!so,3Q!sU&2O!%\:0124!x[%5j!t^6H!tc$!t^?_!#7K0k!#S-&k!#U6&!tk%Df0O5fvf3f1f2f0O4i2L3Hc'!s^$L!s+$!~Y%!y[JOCi2M3Hw!wE%Mi2N2HF!sA$Ni2O5Hvisa!s5$O!x$?!yK%P4H!%+6&P!#7oG9!yJCi2Q4Hat!uT%Q!sz?!yR%R4HKMm!sT$Ri2S4Hf!$Gl%S!{Y?!sb%T2HK!sR$Ti2U3Hat!s3$U!tCEV3Hrd!sS$Vi2W3_H!#=%$W!|tEX3_H!x`%X!sSEY3_H!$b%$Y!sSEZ3_H!s3%Z!wPHE!u]B@!$nn0Af@O!$nn0!$@|$5lQ5l!$nn8L!#zBG2>!#Ah4m!t1&KO2O3O4fFQ5mO!$ng/!#65$Ei2[3HPM!s3$[!vBE\3HP!yB%\!sSE]3Hm!$Q{$]!yaB@i2^2H!#Z_$^i2_5Hkon!yc%_i2`2H!sm%!#zM$!yA%2!sy%i2a1ci2b6cfg_msi2c9!s0$odeln0112a!|0'b12!sl%ai2d1T!s1$dg01_g!wk+!%h=,:f9f8O4!wO&5O!$id&!$2-%!sQ/;!#VC%7!#?#&O5ei2e2H!vt%ei2f2H!vS%fi2g3HK!s?%gi2h3Hnb!s3$hi2i4buf!%7a$ii2j2f!|/%ji2k2!sY&ki2l1!}$%li2m2!x#&mi2n2!w^&ni2o1!#4w$oo").
Qed.

End WV.

