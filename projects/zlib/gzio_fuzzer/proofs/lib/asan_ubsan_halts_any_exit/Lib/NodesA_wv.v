(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (writev's channel-reader flag; walks over the binary's own segments lifted to the run's segment list; the iovec descriptors' access ledger). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/Lib/NodesA_wv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 114 of its 275 lines of code are new or changed and 89 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import CatSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_c_NodesA_wv () := KReplay.lz_vm "#$GXI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4bool00!sF<6option!sH/!tx4Z!sf>3nat00C56Stdlib6ZArith6BinInt1Z2le!uy>Z01!s`<3add!sC=mul!s~@2!sa<6of_nat!t%=pow!ud25Peano2le!x>/!u~72!sEA1C!s~9t!s>23Nat3mul!tU3Logic2eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waK!yRA2C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC!{z@7Z_to_bvK!uP;1!uPe2AS8AsanAcct<ranges_avoid!|2=list!{J>4prod00C!sF<negb!vD;?!s<25State:access_okbK!teA1!t#QDiovec_entry_!t3%es!{S=lt!u/R7IOV_MAX!xVA;bv_unsigned!u6Rcopy_!u;$s!u6,!siJ6BvBase;word_to_nat!{CB1!|r83an!x^$!tDI2Fs9!{c%_eqC!sv77f_equal!sC86eq_ind!~1i6M!vd$<!wC'_litC4!xl&9micromega;ZifyClasses7rew_iff!sMB5mkrel!y`34Znat5Nat2Z6inj_le!sH>9is_nonneg!zO<>pow_po!sND2lt!x$84True!#:-=:pow!t&&!~M<:comparison!sp>7!sL%eI!vU5:ZM!v`,!s\$!x>$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!#6&=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#=[<!ur%1!sF<!#B&&2!utF5!t~I5!t~E7!x9<8B!t<&C!zb@CZ!sT$Checker_sound!sXA=!sX0C!zv<4find!{[@1!#5MiNodesAA!#>,-_nil'!#9sP8read_u64!#:|@6bv_addK!#IuC1K!#4R<1!#>6A!zE>prod!#A`r!vY1cons!w`pG!t,$!t+%s_of_visible!#9kA;!#::%_rev!#<'78!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#;qDappK!|Q@!#8g/2!~kD5Psatz06!sOK4!#3>=3Pol!z=/!#MU53!t6K2!u\N1!~h@3!#5gH!#8YE!#82E5!#@VC!#P/+5!sG$8PeanoNa!#N['!sh>7inj_mu!#Cu88!#Cu$_r!|ni5!|n$6wa_add!#MSv!}j&!#QY6!#TP-!vD7!#Tp5!vD3!#U;>6!#I8$!vFi9!#46$_wvJ!#K$6!u\%!t|>2i!#L7QFimport!t73I!skJ>Riscv!sE+=machine_state00I!tZP5Model!#Qx=6length!#5-'5Lists4List6conc!wLk5RzCPS:mat_stable!{ko7at_nodeK!szn4node!#@4j!ut%5nretA!uoo4eff!y$R7FdEntry!#RDL!s^%9fd_lookup!s^Q5m_fds!#G`C1K!u<Y!#ACiShapeAlg4TSet!voK3Run6config!#`#j!y?%3AST!svo2rz!vEq5t_alt!szq8wr_index!s}q6t_emi!#e?,!#58$7ListDef3map!#6QQevent00K!s\W2!tV;6firstn!#7N16Specif9proj1_sigK!zYV!#N$p7AST_off!#?Xp>H_off_segments!|[pHIDC!vUN9cfg_model!#8Jomacct!vSq8restrict!uUO6!uU$!w$p2HZ!uOq4A_wfI!syqMInv!#;:R8m!sx$e!#H,q=!#Sx%from_!#kLQ9m_vm_lazy!#xlF!#mYQ@m_channel_readerC:!y<g!#HP+2WVBwritev_at_transfer!#uD9x!#uDn8bytes_a!|:L!#HU16ms_mem!#CCoareg!#\^@4BvWf!tBo;!#s'$!v'$I!#Ij57Forall2!#JP=3snd!sC=fst!#^973and01!yfv8wv_fac!#9&p;as!#Jp$_!#Apr7wr_ful!#Ux85proj1!z`Z>ms_svc_pending!#@cKMonad7outcom!#PnS=SyscallEffect!yL4!xj&iff!#47Lpecs<s!s}%_spec!#=SOsys_inputK!uvY!#KNQ!uv21!#NJQMemCopy!||?ap!#N/QCiov_prefix!#|5+!}-u@!#7n%!|4$char!uqK<MemImageType7S!#Cx$!#MVp7tail_ok!szpset_ro!#8Pe6Common8PropExec7seg!t$$!wku=!#5s&_lift!}S9no!#DnODspurious_refusal_cfg!#5zeFO5RzCfg6rz!sxi!x%-vm_same!szo6io_e!#5,NtateG!#5,&effect!}U+!$5'9x!$,{3!#Ov%3sig!$9H3!sB/1!x@OL!x@4not!s2'!vRi!#PJ%<!wO&!#qn%!#FvOeff_zeros!s^Q:eff_unmap!s_Wcopies!#Itp@!#vn/app!#eR69app_nil_r!u+Q;!u+&yin!ufR>write!$67S!vK-!sg$!#Bei!#4t+5wnode".
Ltac2 kr_t_NodesA_wv () := "C47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses>flip_ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsGrewrite_relation_eq_domC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes6lengthI46Stdlib5Lists4List7Forall200C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List9app_assocC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib5Lists7ListDef3mapC4ELinuxProcessSemantics?LinuxProcessSem3Run9is_prefixC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg?is_prefix_app_rC47Corelib7Classes9MorphismsBpointwise_relationC4ELinuxProcessSemantics?LinuxProcessSem3Run>is_prefix_reflC4ELinuxProcessSemantics?LinuxProcessSem3Run?is_prefix_transC47Corelib7Classes;EquivalenceEpointwise_equivalenceC47Corelib4Init9Datatypes3appC5ARocqVerifyHarness?AgentSubmission2AS6CatSimBis_prefix_app_monoC46Stdlib5Lists4List7map_appC46Stdlib5Lists4List:Proper_mapC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8wr_indexC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg5t_altK5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes01C4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufC47Corelib4Init5Logic6eq_indC46Stdlib5Lists4List<firstn_skipnK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes3nat02K4ELinuxProcessSemantics?LinuxProcessSem5State5event02I47Corelib4Init5Peano2le00C47Corelib5Lists7ListDef6firstnC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg6t_emitK47Corelib4Init6Specif3sig01K47Corelib4Init5Logic3and01C47Corelib5Lists7ListDef5skipnI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2eq00C47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses>eq_equivalenceC47Corelib7Classes?RelationClassesEEquivalence_ReflexiveC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib7Classes?RelationClasses8symmetryK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg7wr_fullI47Corelib4Init5Logic3and00C46Stdlib5Lists4List:firstn_allC56Stdlib5Arith8PeanoNat3Nat7le_reflK47Corelib4Init9Datatypes4list01C46Stdlib5Lists4List9skipn_allC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4t_eqC47Corelib4Init6Specif9proj1_sigI47Corelib4Init9Datatypes3nat00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00K47Corelib7Numbers7BinNums8positive03C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4TSetK47Corelib4Init9Datatypes3nat01I47Corelib4Init6Specif3sig00I47Corelib4Init5Logic2or00C47Corelib7Program6Basics4implC47Corelib7Classes?RelationClasses>impl_ReflexiveC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS=ast_node_coreC47Corelib4Init5Logic3notc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wv5wnodeC47Corelib4Init5Peano2ltC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3cpsC46Stdlib5Arith6Wf_nat4ltofC46Stdlib5Arith6Wf_natAwell_founded_ltofC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS4cpsEI5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes00C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib5Arith8PeanoNat3Nat6eq_decI47Corelib4Init6Specif7sumbool00C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlgArealizes_nonemptyC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg=t_emit_nil_eqC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8t_eq_symK5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes03C56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses9not_morphC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega7Formula01C47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib5Lists4List<length_skipnC47Corelib4Init5Logic7f_equalC46Stdlib9micromega;ZifyClasses5mkrelK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wv;t_alt_wall'C47Corelib4Init2WfFwell_founded_inductionC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C56Stdlib6ZArith4Znat5Nat2Z6inj_ltK46Stdlib9micromega=RingMicromega3Op201C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00K46Stdlib9micromega:ZMicromega;ZArithProof01K45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitions;bv_unsignedC5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waC45stdpp9bitvector;definitions6bv_addC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes6wa_addK47Corelib4Init5Logic4True01I47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z3powC47Corelib4Init3Nat3mulC4ELinuxProcessSemantics?LinuxProcessSem5StateDcopy_iovecs_accessesC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<ranges_avoidC5ARocqVerifyHarness?AgentSubmission3Lib6NodesAAranges_avoid_nil'I47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State@read_iovec_entryC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C5ARocqVerifyHarness?AgentSubmission3Lib6NodesAGrange_avoids_of_visibleC47Corelib4Init3Nat3addc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wv8wa_add16C5ARocqVerifyHarness?AgentSubmission2AS8AsanAcctAranges_avoid_consC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses3injK47Corelib4Init9Datatypes4bool02C46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addI4ELinuxProcessSemantics?LinuxProcessSem5State9iov_entry00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C45stdpp9bitvector;definitions7Z_to_bvC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC4ELinuxProcessSemantics?LinuxProcessSem5State:access_okbC47Corelib4Init9Datatypes4negbK47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z3ltbC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqC5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z6to_natc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wvJcopy_iovecs_accesses_avoidC56Stdlib6ZArith4Znat5Nat2Z2idC4ELinuxProcessSemantics?LinuxProcessSem5StateFimport_iovecs_accessesC4ELinuxProcessSemantics?LinuxProcessSem5State7IOV_MAXC47Corelib4Init9Datatypes3sndC4ELinuxProcessSemantics?LinuxProcessSem6BvBaseCword_to_nat_boundedC56Stdlib5Arith8PeanoNat3Nat3eqbC4ELinuxProcessSemantics?LinuxProcessSem5StateCiov_prefix_accessesC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<range_avoidsC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specC4ELinuxProcessSemantics?LinuxProcessSem6BvBaseJword_to_nat_bounded_eq_minC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes>wa_unsigned_idC46Stdlib5Lists4List;Forall2_indC56Stdlib6ZArith4Znat5Nat2Z7inj_minC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct>H_off_segmentsC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct8restrictC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingK47Corelib4Init9Datatypes6option01C5ARocqVerifyHarness?AgentSubmission6Common8PropExec7seg_romC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes;iovec_bytesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC5ARocqVerifyHarness?AgentSubmission3Lib3Mem8bytes_atC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4aregC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct9mrestrictC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<restrict_memC5ARocqVerifyHarness?AgentSubmission3Lib6NodesA=restrict_aregC5ARocqVerifyHarness?AgentSubmission3Lib6NodesAAbytes_at_restrictC46Stdlib5Lists4List<Forall2_implK5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4node01C5ARocqVerifyHarness?AgentSubmission3Lib5Nodes7at_nodeC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC46Stdlib5Lists4List6concatC4ELinuxProcessSemantics?LinuxProcessSem5State<MAX_RW_COUNTI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS:mat_stableC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4eff0C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS5nretAC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3ASTK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01C5ARocqVerifyHarness?AgentSubmission3Lib6NodesA7AST_offC4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3HIDC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS5macctC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS2HZc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wvBwritev_at_transferC45stdpp9bitvector;definitions4BvWfC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes=iovs_ok_of_atC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes6iov_okC46Stdlib5Lists4List>Forall2_lengthC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputI4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00C4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specC4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite;writev_specC47Corelib4Init5Logic3iffC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec?syscall_spec_66C47Corelib7Classes?RelationClasses;reflexivityC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7fd32_idC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a2_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a1_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a0_siC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9mod_smallC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite8iovcnt32C4ELinuxProcessSemantics?LinuxProcessSem5State6in_memC4ELinuxProcessSemantics?LinuxProcessSem5State=import_iovecsK4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import01C5ARocqVerifyHarness?AgentSubmission3Lib5Nodes;bytes_at_inC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8bytes_inC5ARocqVerifyHarness?AgentSubmission3Lib5NodesFimport_iovecs_bytes_inC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes9in_mem_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes=iovs_total_okC4ELinuxProcessSemantics?LinuxProcessSem5State:iovs_totalC4ELinuxProcessSemantics?LinuxProcessSem5State=gather_iovecsC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes@gather_iovecs_okC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecCwritev_chan_outcomeC5ARocqVerifyHarness?AgentSubmission3Lib5NodesBlength_iovec_bytesc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wvLimport_iovecs_accesses_avoidK46Stdlib5Lists4List7Forall201K46Stdlib5Lists4List7Forall202c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_wvIiov_prefix_accesses_avoidC5ARocqVerifyHarness?AgentSubmission3Lib6NodesA<vm_same_reflC4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesC4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct@ranges_avoid_appC46Stdlib5Lists4List9app_nil_rC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesC4ELinuxProcessSemantics?LinuxProcessSem5State>write_accessesC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct7node_okC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01K4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C5ARocqVerifyHarness?AgentSubmission3Lib3Mem3mrdC46Stdlib5Lists4List9nth_errorI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEC47Corelib7Classes?RelationClasses>iff_TransitiveI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00C47Corelib7Classes?RelationClasses=iff_ReflexiveI4ELinuxProcessSemantics?LinuxProcessSem5State:iov_import00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* this library's Lib/Nodes does not carry this lemma, so it is
   proved here, locally, so that only this text and its readers rebuild. *)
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
  ltac2:(KReplay.run1z (kr_c_NodesA_wv ()) [] "#$w?p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14O1S15!s2%6O1S17O1S18g002;S19pB1000Q!s7%[S1:Q10Q11Q14!sg%!sF%g003=S1;g003[S1<g004:S1=g004VS1>f1O2S1?Q!s8$54S1@f2g005QS1Ag005nS1BQ15O1S1Cg006LS1Df1O1O2O2g006lQ1B!u5$!u,$S1E!s6$!t}$FO2S1G!sM$7IS1H!t#$7cS1IQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg008BS1J!#JN$K!#Ks$!#Lb&L!s5/!s9%M!s93!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$|S1NO2Q1<g008aS1Of0g0099S1PQ1Mf4!#bH%9PS1QQ19f8g009jS1RQ1@f6Q!#bm'1O1g00;7S1SO3!#d'$i201ipB1120g00;WS1TQ17g00<DS1UQ17Q1Df4O1O2S1VQ!s8&B!#cR$2S1WO3Q19g00<jS1XQ19f0O2Q!tT$Q!sp$!sY'Df5O1O2Q1WO3f0!s\$!sM97!t#%Y!sP+g00=DS1Zf;!t8%>_S1[g00??Q18Q1<O2S1\O1S1]f1!sv$]g00?_S1^g00@=S1_Q1Rf9O1Q1CO2!ux$A6S1`Q!s\%ag00AVS1bf:!sN&O2n010!s#$20000!s{%!tv38!tv%c!s8'>O2S1dO3Q1a!tT+BYS1eg00C6S1fg00ClS1g!sT$cO2S1hO2S1i!sW+Q1^Q!t{-AQ1CQ1hO2O2O1Q!tv$DVS1j!tv+g00EYS1kQ1cO1O3!u'1!s401!s4<101O2i212E1!xs$1f1!w]96!x++S1lg00FTS1mO3!wI$8g00G4S1n!sa/f1!xU%!sK$QQ18f2f1!z4'S1o!s;&!sL&!s^-!sM$!s^$S1p!#l0&p!sU&3f2!sj'g00GO!t7+f1n20!uN'1!uy$!{D$21bpB0122i231a!s1$!u'&Q1o!ui$2!s+$3f0Q1cQ1W!tL%Q!sG$c!ug$g00HD!s6$;Q!x,$O1!v6,!yF$S1qQ1Wf0O6!s`$!sM&Q1qO2S1r!s4'WO2S1s!sv%aS1t!sO-!st':!st%uO2S1v!sF$QQ1;f0Q1sO3i241z!u8$4f0!sT&g00I=S1w!s5,JWS1xQ1Hf:Q!#3;$=!sB&!#nD&!s%+6!#3f-yO2S1zg00K>S1{Q1<!tL$HQ1D!#o^$KcS1|f:!sr+X!sF$!u$&Q1NQ1y!s;'!sq$}O<f7O4Q!sz$LES1~f;O1!t\$>Q1Df;O1O2g00LjQ1EQ1FO2S20g00MRS21!sJ$EO2S22!sX'FO2Q!s?&GO2!y\&2!ye'24!sN'!s\$5g00MnS26g00NJ!t/%!z;%!y'%52H!xy%5S27Q25Q26!sf'!t'+!y+$5S28f1Q1Xg00Nng00OT!t4'O2Q22eO1S29Q23!uo$`g00P5S2!v?$[Q2!wW%PaS2;Q1;f1O2S2<g00Q?S2=Q1;!sE$Q]S2>g00RAS2?!s;'RlS2@g00SKS2AQ2Ag00SkS2Bg00TKS2CQ!sQ&Q2@Q!sG$Q!sB%oS2DQ1;g00UZS2E!td$>O2S2Fg00V=S2Gg00VdS2H!sA$3O2S2IO4g00WGS2JO7S2Kg00WgS2LQ2AO1Q2>!t:7Q!tQ9Q!tL$Q2IQ2GQ!tM&yO2O4Q2JO7Q!sz&g00XIS2M!sh9K!t&Cg00XmS2Ng00YT!s9$!t7%EO2Q17O3S2O!t?&O7O8O8g00Z7!sx,BO2S2Pg00ZYf0f2!zs$9Q1m!#:U&g00[Kf0f2O2Q1mO3dg00\7!vh%f1O3O4S2Qi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!z2$9!sr$=Q1>f0O2S2RQ1=f1!vG$Q1n!s@&!yu$1f2!zO$!zQ-!zW'9!~`%@O1f4f5O3i2:7__arith!tA$:i2;6__sat3!s6$;i2<!s6%2!s6$<!s<'=4cstr!s4$=i2>3Hn0!s3$!yL$S!#5#+!~U&sO3Q!#4h%s!#4N'Q1Df<O1f0!|p$!#4M%!#>b$Q1w!s1,xQ1Hf;!#4E-!~q$yO2S2TQ!#3|3Q1|f;!sL+!#3w&;!#3w-}O<f8O4Q2TQ1~f<!#3g-<!sN$20Q24Q27Q28Q!}_&`Q!}W2\VS2U!y4&!}M%Q!z[;!zX@F!{\-!#AX'2V!{d+!sc@VQ2NQ!zx-Q2PQ2Q!yv%!yj%!ya%!y9+!t2,Q21!w&,!yE$f!x2%:!xS%!x_/!xW%!xP'!xM/;O!sl+O3!#?q+=O!#An&!|5$9Q1ZfA!#@>$f0Q1aQ1bf@Q1Rf?!#Ao4O2f0g00]4S2Wf@!w2$^SS2Xf?g00_JS2YQ17Q1Rf>!sB$_o!s5$BQ14O1S2Zg00`RO3S2[O3O2Q1:Q18O1S2\!s1%Q1ZfB!s1'!t[$!s1&Q2XfBQ1RfA!wH%]g00`nS2^Q1\g00aNS2_!#Di$Q1RfBO1Q1MO4Q1aO3Q!sK$Q!sF+!tp+AO1Q2[O3Q1L!sQ&i2?1xn10112?00021112201Q1a!s;4!v#$Q18Q2]Q!u4/E!u4/!tH21RfD!thHC!th&S2`!tk,!tf5!tQ&g00anS2afF!t0,!#E2$cNS2bfFfD!s8$!}a$C!}a/C!}a+c!}a9C!sL+!}a'C!}a3@O4S2dQ2cQ1~!tK%!}d'D!wq%e!}g7;!}j3Q2<!}`,>!#9=;!#:`&KO8!|\;!#77+2RQ1?!#6_0fJfHO2!|XGg00e3S2f!uF$@fD!v3$MO1S2gO2S2h!}M$!sC,CO2S2i!s;&{!uW$!#8`$;f0!t`$?!s4%!#=`$e^S2jQ1=f1f0O2O1i2@1y!sM$@!sS%S2kQ2hQ2ig00f<S2l!sx'!s%/@!t+0!s19@!sS'X!tH%fb!tS+gEQ1@!tP&4O2i2A1m!s]$Ai2B1n!s1$BS2mfDfD!sf%fDO2Q2gQ1Cg00giS2n!yJ'!s%%!vC%!tW9<!yZ,0O1O2!u^'o!zZ$C!sD'!vf$pO<OBQ1G!s%$!s>%GO2S2qO<Q!z&0!ys<;Q2^Q2:g00hNS2rg00i:S2s!uo%icS2t!s1%jL!s-&mQ15!zn%ug00kKS2!#Hz$KO2S2wO3Q!sc$Q!s<&IQ1J!sT%x!s9'JO2S2yO3O3g00l4S2zO2!{K'O3S2{!#:<,l`!sr$;Q1;f2O2f1Q!#:K%O4S2|!{nD!#9k?!#D4$2!#:J'}g00m>S2~Q!#:U'S30Q!#D:]g00meS31Q!#CA&n!tB$!#;l%CO2S32Q2}O3S33O3Q2G!#;J+S34!tH,!u=?!t+'Q32!si2O8!~YCi2C4__x!yx%C!x}&!#N3$!#;U,S35!}t&!#TF%f2O2O!#B{$S3!#JZ$@f2!uG$!#Ja0!#3U'!s+$C!#C<$IO1fJf=fGO4!#3dFO4!{x$Of0Q1MO2fAf1Q2fQ1Of1Q!#[G$EO2S37!#>H%Df1O!#V='DfE!xI$38!#3r%!}9%OQ1DQ21g00nkS39f!s],!}-'1!s]%:Q37Q38Q2l!sa$<!}z/g00oM!~#'DQ1Ag00om!}Y&2pfE!tM&!s{,!tZ&;OBS3<O<Q1x!u<&M!u21!y-$=!t~5Q!ty/3:!t9+O<f0O4Q3=!#:W%F!#:W-F!#:W&3>!#:W8F!sL+!tv'F!#:W2CO4S3?Q3>Q1~f3!#:W-!|H%3@Q1~fH!s?/H!s?%A!#3{@Q2r!#34&w!s/'t!s+$uQ2xO3Q!#3,$Q!#3$13B!#;R+!~bbIQ2NQ3!#Nb2!sr;!~l/!s}F3!}?L!}7021f0!|[&!}A$2!}A/C!#M/%!}>$3O2S3D!}#CMO!yL$9O1f7fA!}+=i2D5cstr!#Ge$D!};/i2E3Hi!s?%E!#;I$F2Hi!u,$F!s+$0O6Q2W!yR$6i2G2b!#:m$Gf0O1Q2afD!#C:+BO!#C:%3EQ1LQ1ag010PS3FQ18Q!#f4$B!#[a%2[!#a7&8!#]+&!sF$CQ2ZO2S3GO1S3H!#N9'!#R-$!sk,2ZO2O1S3IO2Q3Eg010nfB!s{%!#Ir$8Q3IQ3E!#O=%8Q3HQ18g012AfFf0Q1L!t#+2bfEQ3G!u#$!|t$B!|t/B!|t+J!|t9B!sL+!|t'B!|t3?O4S3KQ3JQ1~!#Dx$!|['C!|[%L!#DMv!#O:D!#9W'!#:U$!w?%MO3S3N!{F+!#E8H!uF%@f1!w_%2!#EG1IfG!#EGHQ!#EB&!wW$DQ1LO1S3OO2S3P!#EC,Q3G!t|&Q!#EDB2kQ3PQ3QQ!#Dm^2mQ3G!ta$!xR$3GO2Q3OQ2ZQ!#D+M2oQ1LQ2Z!sk&!u6%R!#Cl,2qO<Q!y>0!y/<;Q!#B&+!#6$E!#@zD!#?zP3NQ3M!#?zS!#5a/35Q!#?G&!#?J$2ZO!s'&!#?ODHO1fIf<fF!#?OTLO2!y{$!#Uu$@fEQ1Dg013\S3SQ1Lf!}F$TO1S3UO2S3V!tn&E!ti&!#?#'WO3S3X!sn0@!xK$!sH+YO2S3ZQ3WO3!z^-Q!vx%!y9/!s9+!xF$j!#C,&f0O3O!#_A$!#M#%Q3VQ3Z!{0bfEfE!#L8%EO2Q3UQ3Y!{,R3T!sZ$!#Aq7143S3[!#At,@g014SS3\!{d&3R!#@y-OB!{g$3WQ3W!|l'WO2!#Az-L!#Az/!|E%]!#AzE!t<&!#Az&]!#8+%E!#8+-E!#8+'^!#8+8!#Cr'3;!#7x-BO4Q3^!#Ak&!#A\$G!#8#-GO!#`49!vG%!#8#2!}x-!#J0H!}=%MQ2}!#A}$~!}P,!s9$!#A+&!}FL!{/+0!{/%f1!#J$$!{d$0!w=$!s9$3!}D59O1fM!#8-A!#?Z/!s+$EO4Q3X!#eK&@fFQ1DQ!}:%2O2S3_!#<4$!th%9fIQ1Rf0O1O1Q!#}{$0124fAQ3_!#JR$Q3_Q!#JI'!}@'2!}@%`Q!#JE8Q39!s]$`!{28Q!{,1Q!{$/2!t+&!#>3+!t9&aOB!#Jx%!#J#,2!{'/2!{'+b!{'9!t&+3a!{'/1O4Q3bQ!#H|'4!z,/4!vK%!#Hy$!#Hj=!#H-sM!#H-q!{?,IO3!#H9c2ZO2Q3C!y&+f2O2Q!#G}K:!#G}B!{@=!|H+F!#9-'!y7$f0O6i2H2H!#H?$H!u%$!#H5,`f0O!uP%HQ2WfD!#HB$I1o!#d#$I01!#d#'!sL$I!sa$2!#HY$WfAO1!sO4!t8%IQ1Zf@Q1bf?!#hg%O2O2en0!sJ%!$%v$!sP$!}~%1!s+:!u$%!$&&'l!}C$!$&2&YQ!$+W$!#jn&<!#jn/!$+9$eQ1fQ1rO2!$+M5:O!#U6'r!#J<$S3c!sN$jf;!sG+kQ1q!$+FPO2f0Q2W!#ly$i!tn,=!tn6!tZ';!tZ,v!$-%'Q1jf<!sD+kQ1u!#Ny$d!tZ?!tL'<O1Q3c!tL,>!tL0jf=Q1R!#rI$k!$%o+;!wo$!ud4!sz'=O1Q3F!#41%:!#?'%!t%$!sv,g0156S3ef0O1O3!#bS%4!s]$<f:Q1<!sX4f0!sN+Bg015Vf=f<f:f;f9f8f6O7Q3e!t?&!t,$7A!s1$6Q1vQ!#vZ$Zf=Q3d!yw,1!yw/!s:K!z%%!s@-101f0O!zM/2Q1Zf7g017_f6Q1Rf5O1Q1VO3O2ei2J4Hvis!sm$Ji2K2H!#fN$Ki2L3Ha!s3%L!s+$5!uc%!s+$3i2M2mp!s2$Mi2N1!{Z%No").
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
  ltac2:(KReplay.run1z_chk (kr_c_NodesA_wv ()) [] "#%xyp%1p%2p%3p%4p%5p'2g00>_S10g00??S11g003=S12Q12O2O1g018dS13p-0i201xpB1120g019kS14p-0!s7'03[S15Q!sP$pB100!s+&Q!sL'!s2$2Q10Q!t;$00S16g000SS17g0011S18Q!s%$g001VS19O1O1O1S1:!s,%;O1S1<O1g007IS1=g007cS1>g008BS1?!t{$:aS1@Q1;g01;AS1AQ1;f0O2O2O2g01;\f3O1Q13f8f0!sp$G4S1Bg01=3S1Cp,4segsg01>GS1Df5f4O2f1O3Q15Q1BQ1=Q1>Q1?O1f0O2S1EQ1=f0Q!t?$Q!t:%5!t:%O2f9f1g01?ZS1Ff3g01@lg00<DS1GQ17Q!ub'Q1:O1S1H!uY%IO1S1Jg006LS1Kf1O1O2S1LO1S1MO2O2!ve%i211k!w>$1!s9,22ms!s:$2Q14!uU%Q1Bg009PS1Ng002[S1Og01B=S1P!vJ$C5S1Qg01CmS1Rf1O1Q1GQ1Jf6O2S1S!vO$DaS1TQ1Pg01ECS1UQ1SO1O2O3f7!tl%!tM'32mo!tM$3Q15g01F;!s@%g01GNS1VQ1Vg01HCS1Wp,6segtopf=f<f;f0O5!v~$V!w%2!ur$XQ1=f1!w%0:O2S1Y!w+%Q!su/Af>f2O1f=f1O5g01ISS1Z!xB&f2f7f3O1O3!z[/i242c'!u-$4!vo%Q!sX-g01JbS1[g01L6S1\!tN&9O2O1S1]Q1]g01MMS1^g01NbS1_!z7%O>S1`g01P4S1a!vr&;!|[&PjS1b!sM%QIS1c!up$!ys%!yd6;!yd'i251npB0125f0O3S1dQ1YO3O4f5Q1dO1O2i261i!sH$6O2!u\1f0Q13Q14!vK0@f?f>g01QiS1ef!{7$!wN0!w?6=!t\'!so0DfA!w<$@f1O5!v]/f:!w75!w1/g01R^!sT&!su+p,5H!se$BfAf@Q1ef3f2O2S1ff1O8g01T3!}\,UPS1gfBg01V`S1hQ1f!z[$2f!tp1CfBfAQ1ef4f3!u\%Bg01WVS1i!u=-Q1hQ1e!~R%S1jO1S1kO3Q1BfCg01XhS1lQ1gfDQ1k!|%$Z?S1mQ1j!tA$1Q1BfBQ1k!xS$[2S1nfDQ1j!vN'!v4'Q1ef6f5O2Q1[Q!yh+?!yh%oQ1oQ1^Q!y^$Q1`Q!yT+A!t1%b!s>$!yJBA!wl'!yE/p!sC&@O2!yL$;Q1p!}u%!yG'f0Q!v,/F!v,&7f6O2O1!v#%FQ!uz%G!sC&8f7O2S1qO1S1rO2Q1mQ1q!v-,EQ1rO1Q1nfGQ1q!v%'BfG!sm&H!sm&9f8O2S1sO1S1t!sm&s!sm,FQ1t!sm%HQ1s!vn5:f9!vn2C!vn%uQ1u!vn9E!vnNE!vn7v!sC&D!vn&?Q1v!vn3fI!u^&J!u^&!#4i%wO1!u[&w!u[,I!sJ&<f;O2S1xO1!ui%KQ1x!vV'!sn'=f<O2S1y!sJ'LQ1y!v33>f=!v32G!v3%zQ1z!v39I!v3NI!v37{!sC&H!v3&CQ1{!v34L!u;&?f>!yo$!u8$OQ1ef@!{n$2f9!zG0Pf@!z;$g01\AS1|fQ!#:w%1]TS1}fQfA!v<$Q1NQ1OQ16Q1JO1S1~O1S20g01^iS21fAO1g00WgQ!s?%2!sz$Q!#;_$;S23g01_`S24g01a<S25fAO1!tS+O2g00FTS26!tY&04:S27!sF+g006lg005nS2!#=k$9!uP$28g01b4S29Q!s%+!sD+S2:O1S2;!#@t$O2O2S2<Q1NQ!t[$bYS2=fAO1Q26O3!w4'!xR1CfB!xR2LO2S2>O1S2?Q2?!xU9N!xUNN!xU62@!sC&M!xU&HQ2@!#3R4|fS!wo$Q1}fTfD!wj+20Q21fDO1Q!wK,Q23Q24Q25fD!w<0Q!w7&Q!v7'Q2=!sa%!v20!t2$UfE!t22E!t2:E!t2EE!t20!w<1GfF!w<2P!|h$2AQ2A!w99R!w9NR!w97B!sC&Q!w9&LQ2B!w95}fWfG!u{2H!u{:H!u{EH!u{2!s|-I!s|:I!s|EI!s|-!vw1KfJ!vw2T!vw%CQ2C!vw9V!vwNV!vw7D!sC&U!vw&PQ2D!vw5!um'K!um:L!umEL!um0!se1M!seEM!se+!vR1OfN!vR2X!vR%EQ2E!vR9Z!vRNZ!vR7F!sC&Y!vR&TQ2F!vR8!uV'O!uVEP!uV-!s@1Q!s@&!un1SfR!un2\!un%GQ2G!un9^!unN^!un7H!sC&]!un&XQ2H!un4!u1/T!u1&f\!#>G%efUO2fVO2S2I!{S%BQ!#Q+'Q1Df`f_O2Q2IO3!tk>`!tk'fdf1Q1!#Bs&gfWO2fXO2Q!#P:-!#P5&!t94af`O2!sa&ffVO2fWO2!tF@aO2S2J!tI&e!tI/hfXO2fYO2S2K!tL6!x%1XfW!x%+2JO1S2LQ2L!wz9c!wzNc!wz7M!sC&b!wz&]Q2M!zj5!v6/cfbO2Q2K!v%@d!wI+h!u~/kf[O2f\!wI8f`fZfKO!#@9-PO1Q1QQ1RfZO!#T&&eO2S2!~2$TQ1PQ1UQ2NO!#Sx$ffZO1!sg:[!sg+fO2S2O!sg0O!sg&g!sM%!wS/]!t|%!|V-f!|V%PQ2P!wZ9hO2S2Q!w]Lh!w]7R!sC&g!w]&bQ2R!#3I6!u[1]O1Q2Q!uQ0Q!uQ&jf^O1g01cXQ1gfof_O2f`fjfif\f6O6!{d4jfiO2f`O3g01e>S2SQ10Q11Q1~Q1~O2S2TO1S2UQ2U!#EB$eXS2V!#Q/+fkS2WfaO1g00ClS2XQ1Jg01giS2Yfag00_oS2ZQ17Q!#Ck$[Q28Q2;O1S2\g00`RS2]g01i:Q2[Q2\O2dO3S2^O!#]<$i]S2_f0O1O4!u/$5g008aS2`!vy+2_f!#Db'a!#3w%1gfrfbg009jS2bg0054S2cQ!tj$Q2YfcQ!t/%Q!#\G&O1O3g00;7S2d!#TT,126g01k5S2eQ2TQ1<!s+&!z5&~g01kS!vG%!#^Y$GQ1JQ1K!ti%f0!yV%fO2O3S2gQ1BQ27Q!tW'g01l0S2h!sf,O2S2iQ2fO2Q28!#^U,!s%~!s%:I!#HX%!s$q2S2j!u{$!yU'Q2WfcO1Q2if0O4Q15Q!xG,f!xB&k!xB,tfdQ2b!v_+Q!vZ+3!#;t$!x;+S2lO3Q!x93!}2%i272bs!|l$7i283iov!s3$8f0fjO5!sI%94iov!sK%9O2!#9%5kfjO2faO3Q2SQ!|''!uO1bO1!z0,bQ2Z!{G%Q2]O3S2m!s}$!{B1Q!{#/sfc!uc1YfdQ!s]&!zu/!u]4Q!zk5!z:&!wC5d!wC1!w2-ufeQ!vd>!v^%!vW+k!vW%!vO'!#6W0bfa!#6W1k!wk%nQ2n!#6W8m!#;3Mm!#6T6o!sC&l!#6T%gQ2o!#;3@mflO2fc!x@?e!x@/eQ!x2Evff!x23g!x2tg!x2<xfh!x2Nn!x22!u}<f!u}/f!u}Fwfg!u}3h!s]&S2p!v$mh!v$<yfi!v$No!v$/!{21ffe!{22o!{2%qQ2q!{29q!{2Nq!{27r!sC&p!{2&kQ2r!#H;4U!v,9p!w_?!v5$!w_1j!z^tj!w\<{fk!w\Nq!w\%!t-4i!zM/i!zM-1!ul/!#>o/2!#>o$!tX,zfj!v#3k!z`+s!v&mk!v&<|fl!v&L1frO5!#6d2jfi!zX2s!zX%tQ2t!zX9u!zXNu!zX7u!sC&t!zX&oQ2u!zX5!uw4sQ2_f3!wd<5!wd3}fm!wd3n!zetn!wa;p+01@fo!wdL4fu!wd%!uQ66!uQ3~fn!uQ3o!uQto!uQ?Afp!uQL5fv!#u--Q1efnfm!z52w!z5%vQ2v!z59y!z5Ny!z57w!sC&x!z5&sQ2w!#=s4!wB38!wB2!us+!wE1q!~V+x!wHmr!wH?Dfs!wHL8fyO5g01lMS2y!#@O0{fzO2fq!#\?%!tL/qO1Q2xQ2_f9O1O4S2z!z[8:!v?6Cfr!v?3s!z^HS2{!v?Os!v??Eft!v?L9fzO5S2|O2S2}O2f=Q2yQ2zQ2}f5!s1${Q2|f1f0O4O4O4g01lh!vc+!y&'O2fqf{fzf9O6g01nD!sH&!#}1++01B!sS$!~|$!{c,{O2S2~O1S30g01o\Q2~fzO2Q30!{o6}!{oN}!{o1S31!{r$32!sF&|!{r%!sD$1Q30!tf%32O1!s9+f~pB0000frfq!#Qa%!#Pu$29Q!$0D$O1O2S33Q30fw!sb-fpg021!y/%0g021MS34!{:$1TQ1~Q33O2S35O3Q!#V;/5O2S36O1S37Q37Q1Bg022SS38g023KS39O1g024IS3:g024bS3;g025]S3<!w6&ftQ33O3fsf0!t'&!vA+!vD9~O2S3!$&z%Q1NQ38Q39O1f1g026SS3>Q39g027KS3?!#T\'f0!un%@g00A6S3A!u7'<O2O1S3BQ3AQ2TO1S3CQ3CQ3Ag028IS3D!u7$9AS3EQ36f2g029^S3Ff=f0!wU$6ft!xe5!w`$!xh,f0Q3=O3!zM$3!xM&!}>$i2:1!$2f$:!#vg$=DS3G!}N,O2f0O2Q15Q!s<+DfsO2S3HQ3Ff<!$7R$!sg$!sv&;2CA!t-$;O2g02:`S3I!{b1BfqO2frfqf|f{f:f0fzfCfLO;O3Q10g02<DS3J!um$=Cf0O1Q3IQ3EQ3J!wx'1O3S3KQ3Hg02>WS3Lg02?kS3MQ3KO1ftO2S3Nfsf~f}f<g02AE!s`+Q3Hft!s?%f2O8f|fEfNO;!xZ$NQ20Q34Q3NO1Q!z%'!yn'!xU'Q3:Q3;Q3<!ta13O3S3OQ3LQ3MQ3OO1fvO2!yo%u!yoJ!~I$O2S3P!yr%S3Q!yu0Q!yp$Q3?Q3@Q3BQ!y?'Q3DO1Q!y5&Q3Ff?f0O2S3R!y3$v!y39B!y31P!y37!y-+!xk,Eft!y%6FfuO2S3SQ3Ff>!y%3!x{'O2!w'1!vH%!vb/2O3O1!#D_%!wER4O3S3T!s{'TO1fwO2S3U!wH%v!wHNBO2S3V!~<6!wEL@!}O+w!wB9C!wB1V!wBD3S!w94G!yv%R!w07!u`$\!uI,@O2S3WO1Q39!#:w$S3XQ3X!sM&3PO1Q14!s@'YQ3Y!v=$\Q3VO1S3Z!w676O3S3[!w6'[O1fy!{U&S3\fx!vJ%f2f0O1f1!$@j$!v$7D!#:;L!sU&S3]O!#C223^!sI,CO2S3_!vp'i2<1j!v?$<!yZ0;Q3\fx!y++\Q3]O1S3`Q3`!xb/2!u>&4!u>$3!u>=F!#7k$a!uAMFO2S3b!~G'c!uD,!sI,EO2S3d!uA'!sH$<O!$CG'=1r!uO$=!uO$Zg02BfS3eg02C?S3fg02D@S3g!u_%!wO$O4O1!v&-Zg02ERS3hfx!wi%!ya&!sD,FfS3i!sb&1S3!vg/Z!zH,IfxO2S3kg02H9S3l!sW,m!sx1!um$Q3^!#qv%3kfyO2!sT&!{X'<!sN&E!ta&!u#&!vF%!s$'i2>3mdl!v0$>O2i2?3eff!s5$?O2f0!#3k,U!#3QT7O3S3n!{A'nO1!#B:$3O3fy!#3ND3d!#3A^C!#7`$oO3O6fz!z&,!yp'f0Q!y$,!#35<k!#353JfyO2S3pQ3FfB!#7H:!vCN8O3S3q!vC'qO1f{!vC'z!vC43c!v+YD!#6G'{!},9G!#6G0b!v8Ep!v84K!xM%o!v/5!v,$`!#63,rQ3r!#36&d!#63/sQ3s!#63&bO1S3t!vS7:O3S3u!vS'uO1f}!#63'vf|!#63JH!#63PHO2S3w!#3p&x!#66-y!sL,G!#IQ$!#3p$!#6-6vf|!s[%z!uy'wO1S3{Q3{!#61WJ!#61$|!u?MJO2S3!#Ki%!#6-6IO2S3~!#6-8!#6%,tQ3eQ3fQ3g!uK%!#5r6tQ3hf|!#5m5tQ!#5]/t!y^,Mf|O2S40Q!#5M1t!u1$Q3y!#5M%40f}!#5M6!sN$I!#5M>!#5F&!#5?,!}a5z!}01x!}0YFf0O2S41!}3$}!x/9I!}31w!#DpILf{!#Dp/40Q3FfE!#4B2!#41D;O3S42!|\&42O1f~!#41&}!#7NE~O!#7NX3Q3FfG!#4H'~!#7K,|!v+,~!v+D40f1!#491N!~n$41!u~,Q2SQ3{!#41+43Q4!#@A'~!#41-44Q44!#41&}O1S45!vS7>O3S46!vS'6O1p!#Fq$!#44$47p+01A!#47JL!}y$48!}yMLO2S49!}y3S4:!sI,KO2S4;!#4:?!tu&!#CE,49O1S4<Q4<!#4:WN!#6PPNO2S4=O!#47;MO2S4>!#47B45!#47+!uH'!#4:545Q3h!sD%!#4=345!#4=/4!yb-Qp!#P\%4?!#4@145!u:$Q4:!#4@&?!xs&!#4C3!sQ%M!#4CR!}m@=O3S4@!z@'@!z@%A!z@&p+01@!}sE4;!}sZ5Q3FfI!#53$AO3O6!tK$!y',!{2'f0Q!zB,!#5#AP!u'$O2f4!#5&+?Q4A!}|-!~P&?!$\7$!wl-R!w@&Q3FfJ!#5Y-Q2SQ4<!~W-BQ4B!{S'>!~W0CQ4C!~W&4=O1S4D!w=7BO3S4E!w='E!w=%F!~W+Fp+01E!~WKP!|>QPO2S4G!~T5H!sI,OO2S4I!~TA!tr%!~T/GO1S4JQ4J!~TXR!u<QRO2S4K!u<5L!sI,QO2S4MO3O4S4N!~Z@D!~Z-!uN&!~Z7D!~Z&E!~Z6D!~Z1D!yl,Up!#PL%4O!~Z3D!u@$Q4H!~Z'O!xv&!~Z5!sQ$Q!~ZS!tR'Sp!#T;$f7!{|,OQ3FfM!{M/g02I?S4P!x<$IO1S4Q!{Z-RQ4R!{o$J!{U-SQ4S!{U'MO1S4T!{U7EO3S4U!{U'U!{U%I!{U+Vp+01H!{UKS!y?QSO2S4W!vA%S4X!yB/YQ4K!y5%Z!{N=!tk%!sW%[!{Q'WO1S4\Q4\!{QXU!#=@$]!u;MUO2S4^O2S4_!u>%`!u>%S4a!#;30TO2S4b!#;3CT!{W-!uW&!{W7T!{W&H!{W6T!{W1T!z',Xp!#LV%4c!{W3T!uC$Q4Y!{W'c!xx&!{W5!sQ$T!{WMQ4QQ!#lP,!vt>4M!sf-5S4d!xK%eO1O2!#:I::Q3FfNQ4e!#E?$S4!#X/$1Q4PQ4Q!{w-gQ4g!ua$J!{o7DO3S4h!{o'h!{o%H!{o+ip+01G!#<%+!uC+4L!tk?;Q3FfOQ4L!tk'j!|N&!#5M&!{>7!t:%!#7f-KO1S4kQ4k!{;6!vyK!#_&&4l!|w/m!u4?=Q3FfQQ4m!#I:%!|G>!$]h$4n!|G&4mQ4W!{RDJ!{R-!w#&4j!{O2J!{O&G!{O6JQ3iQ4j!sV3!{T'W!s^$O2S4oQ3l!sO$O2S4p!sT/!u2$Q4L!{\'o!xe'4j!vL%q!{\'!#58$!{\EQ4Qp+01F!#x,$Q2y!{e$!z/5CO3S4r!z/'r!z/%G!z/+s!sk$!xQ&4f!s4%!wA8Q!#6t,4eQ4G!#>\@!t#%!xl%tQ2SQ4TQ4T!yoC4Y!y??<Q3FfPQ4!$^x$6!vb$Q!#7a&!xk5S4u!wD$Q!xn-!uf&4f!xn,S4v!sM'!xq$F!s'$!xp'S4w!sD'iQ4f!s[,x!s='!xv'V!s^&S4y!xv$f!y],S4z!sT%!xK$Q4e!xv'y!wT'4fO!#5Q'S4{!sQ&R!sy%!tB+|O2S4}O2S4~O2S50O2S51O2S52O2Q4Qg02IYS53Q15Q4d!~C-!xN'j!s4%!~t%f0!sN$X!w}+1B!yW7HO3S5!#r~&54!yW%L!#J?,Kf!#r+LWO2S55O2S56!{^$57!y$:!#JR<AQ3FfU!#UG&p+01M!zo9!$fH$5!#Ja+55!#Ja4S5!#@m%!u7JVO2S5:!#5:%5;!#L`S@Q3FfT!u4/L!u49W!u4%<!u4,:!u4%S5=!u7/!wy7IO3S5>!wy'>!wy%M!wy-Lf!%,-'S5?Q59!sl7JO3S5!#P$&5!#P$%N!sl-Mf!%/O'f;f0O1f0n2111000010120!s#%!tx$:!y|+5?!{4$:f0!#9O>5;!#=3%5Ag02J5S5B!s=$Af2f1O4O3S5C!#31>?Q3FfSQ5C!w/,K!w/9V!w/%D!#51%5CQ4^!w0'EQ4P!y+,!x]0!u3@7!u3'FQ!u-&Ff3f2!u-%G!u-?!y6%Q5G!y78!x}'Q5G!x~+Q!x~/f2Q2y!z}$!%7n+2O2Q1=f2Q!#Di$!u:/5E!u=5!$Fg$!vvAf2!vu8!vc'f2!vb-HO3f1g00<jS5I!tH,HO2!}B$2i2@1HpB212@i2A2Hk!u@$!$-2$!#I}$2i2B1si2C1an200112B!yv$112012C!#8I$Q2yQ4uQ52!t1+4t!#50-!#I1%!x:'4l!#4#S>Q3FfR!}q/J!#WP,]!#WP+!#HL%S5J!}_/!|}'K!tV1X!#3IS!#Ae$!tV/I!tV-n!tV,!#AP%S5L!#37BFO3S5M!~I'M!~I%J!~I-If1O3S5N!#6&%5N!u;1!#}</3!u;G!y^&0!y^A0!y^+!vh5!%BB$f1!#3yFK!#3y&f2f!#fE%!wH:3Q!vL2!yK=4Q!xO/!#Gj&bO1S5OQ5O!sQ/5!#34;5Af0O3S5P!#4{FP!vL@Q5P!vM-!#AG&!#=|$!#4l2f6!#3=%!#;4&!%?U%!#=,$!sO/7!u1-L!#=&A1!#=&7!#<p'1!#<p,!vM&!#<F'!#=C%QQ5!$5{/9!#KCO!st+ZO2S5R!#GU,!#KM$5S!w+?CQ3FfWQ5S!u<,O!#9%8!$~A-5S!tE,YO2S5T!wH7!#77/!w=$=f3!u+&5T!tw%!un/:!#7>54!u3?DQ3FfXf4!u2,P!u29[!#s,,4Q5R!t|'g010PS5U!#:~<!$Sj$!tO;EQ3FfYf5!tO,Q!tO9!%#O$5V!tR&5!v],[O2S5!#4c%!tU+!y>2\O2S5XO1S5YQ5Y!#6:9!yAO!%$965Z!u`?GQ3Ff[Q5Z!ua,S!ua9!%%i-5Z!tB,]O2S5[!#Qn4012=Q!#_d$5WO1S5\Q5\!#?Z?!$Us$!tx;FQ3FfZf6!tw,R!tw9]!wZ%!#:b&6Q5X!wM'!vrN5[!vh5^!tnEQ5^!to8!t]'Q5^!t^+!vL'!#B5%!tT8X!tT/S5_f5f1O4S5`Q!#?f,!#76;_Q5`O3S5a!{SEQ5a!{T8!{B'Q5aQ!{6'O2O4f;f0O6!tf$@!s+$!#sI$2n20!#:`+1!#:`,!sL%1!sL7!#;1$i2D2HrpB212D!#Ay$!sX$D!ya&2yQ4vQ51!#P%$JQ!#R`0Q5IQ23Q2dO2O5!#:c&yQ4wQ50!sX%K!$82$O1i2E2_H!sJ$E!sJ$xQ4~Q4QQ2yQ1NQ2Ug02M4Q4fO1Q3C!%7G+!s>$l!s>,S5bQ1NQ10!vk$g02Ne!sC&!v}%O3S5cO2!th$UQ3CO2S5dQ2yQ5bQ5cQ5dQ5I!sd'!sZ+2O4!$Qz'2yQ4zQ4}Q4QQ!#Rf'4p!#RI'5UQ37!#CV01O2S5eO3S5f!sB$!#T}&[p!#{D$!#EW$F1!#]f$Fg02O^!sI&!v=$JO2S5gf>Q5ef6!z&$1O5!t1%Q5f!tt$6!$~i$2Q=!s;%O2O6Q3GQ5g!sN%g02Q[!zK64a!{N&4a!xr$4O3S5h!zW?!uJ%Q5h!zW%S5i!w,$RUg02SRQ5iO1O1O3O2e!tN'l!s;%2e!zP%!z02!#H;>{Q4|!w-1q!w-'f_!sh%p+01WQ5h!#X=%5!$7H$O2Q5iO2!tBS4QfV!zA%!|_$!s$0i2G4HavP!sF$Gi2H5Hav!$Qo%H!t$-!|t8i2I5Hchar!s5$I!sU'10!}K>;!}K=!sL-E!sr+!~?6212Ci2J5Htai!ys%Ji2K4!s4+KQ30fz!sn%Q30!w-&31Q1V!%YU-p+01Ep+01B!#7A=3!#of&5j!sw$5f1O3!#~&%!%a7$!%[~'1fz!so,3Q!sU&2O!%\:0124!x[%5j!t^6H!tc$!t^?_!#7K0k!#S-&k!#U6&!tk%Df0O5fvf3f1f2f0O4i2L3Hc'!s^$L!s+$!~Y%!y[JOCi2M3Hw!wE%Mi2N2HF!sA$Ni2O5Hvisa!s5$O!x$?!yK%P4H!%+6&P!#7oG9!yJCi2Q4Hat!uT%Q!sz?!yR%R4HKMm!sT$Ri2S4Hf!$Gl%S!{Y?!sb%T2HK!sR$Ti2U3Hat!s3$U!tCEV3Hrd!sS$Vi2W3_H!#=%$W!|tEX3_H!x`%X!sSEY3_H!$b%$Y!sSEZ3_H!s3%Z!wPHE!u]B@!$nn0Af@O!$nn0!$@|$5lQ5l!$nn8L!#zBG2>!#Ah4m!t1&KO2O3O4fFQ5mO!$ng/!#65$Ei2[3HPM!s3$[!vBE\3HP!yB%\!sSE]3Hm!$Q{$]!yaB@i2^2H!#Z_$^i2_5Hkon!yc%_i2`2H!sm%!#zM$!yA%2!sy%i2a1ci2b6cfg_msi2c9!s0$odeln0112a!|0'b12!sl%ai2d1T!s1$dg02TK!wk+!%h=,:f9f8O4!wO&5O!$id&!$2-%!sQ/;!#VC%7!#?#&O5ei2e2H!vt%ei2f2H!vS%fi2g3HK!s?%gi2h3Hnb!s3$hi2i4buf!%7a$ii2j2f!|/%ji2k2!sY&ki2l1!}$%li2m2!x#&mi2n2!w^&ni2o1!#4w$oo").
Qed.

End WV.

