(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the node lemmas take the RomBase.sys_rob premise, proved for the close, ioctl, write and openat nodes; open_at now requires the path to end below TASK_SIZE, which read_cstr enforces; imports RomBase and RomWrite). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/Lib/NodesA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 289 of its 509 lines of code are new or changed and 219 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import CatSim ExitSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_c_NodesA () := KReplay.lz_vm "#$$=I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state!smM5State5Model00I45stdpp9bitvector;definitions2bv00K!u4=N02!sD=8positive!sKI3C!u7J2Fs2FsC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:mat_stable!x925Logic2eq!xS>6option!wHS7FdEntry00!uAi6NodesA8open_entK!t~C2!ub83and!tar7!ta$atC56Stdlib6ZArith6BinInt1Z2le!y{>Z!yVI1!y$o5nretA!sxj!u|$6efferrC!y:P4m_f!{Pf2AS8ShapeAlg4TSet!zhK3Run6config!y&k!v~%3AST!|y:x!t8q2rzK!udV1!vAK<MemImageType7Segment!u9q7tail_okC:!}Kn5Rules7AST_off!yziAsanAcct>H_off_s!v'%!#7Qo3HIDC!x>N9cfg_model!~}pmacct!vSq8restrict!uUO6!uU$!w$p2HZI!#3xo8realizes00C!#:2:3app!|Apset_rom!sze6Common8PropExec7seg!t$$!}Cu@!#;n%_transfer!#?Y;3nat!vl45Peano2lt!w+<6length!#>X;!#FM$2C!#DB?7Z_to_bv!#=H?1!t2B1!#GY<bool!#6>j3Mem2wa!#?_;3add!udA;bv_unsigned!#>Mn4aregK!#HKC!vf3!#;k$4True01!u0A4BvWf!up<6of_na!#DS<!wM%2!{Lv=!{L'below!#DB=t!#AbP9TASK_SIZE!#F;o;!t}'run!t#p9!t#$char!#:nOsys_input!#K4P<SyscallInpu!#@,k7RelSpec:!uA$reads!tdLMonad7outcom!#QtS=!uD&Effec!#5`5!#L8$iff!yYMpecs<s!s}%_spec!vAq!#NU$ou!{;R8with_fds!{rRfd_inser!t=R5m_fdsK!x2Y1!t:Q<!uQ$copyin!tAM!xm7!tGR9errno_re!|QR7MemCopy!#YaSev!#J1$!zc76eq_ind!#A2n:AST_a!#A5i!s},6!syu=ast_node_core!#>Q<uni!v^;5proj!xoL!#_%1>ms_svc_pending!#Y$C1!#A&?3!#:j;5ldiffC6!#85ISys2Fs4OpenBopen_ignored_flags!#5B8notC4!tM&5Lists4List2In!tER5Namei>path_has_slash!#`%M8!s`$eqb!tFX;dotdot_path!xCZ6ms!zfm3Mem8bytes_at!t_^mem!#CP72eq!#Cj92ex!#Gl>!{y$!#^1o7vm_same!#@so<!s{&_ref!#T0o6io_e!#W^f!t{->!sz%!#:2&!t&p?!t&&mk!#:S$!t'e!#V:-<ranges_avoid!#;TPG!#A&&e!tf$_accesse!#3m88!#:L$_r!v:p@!#Dm+!u8'!#4x49app_nil_!#dqQ;!x@/!s`P>write!v/-!scO:eff_!sg$s!~=83and!}vq=nretA_!#XG&!#Nwu!t/%!vjR3RunDspurious_refusal_cfg!{hfFO5RzCfg6rz!sxi!vl,Cunique_not_!u4'!}jq7node_ok!s|i!#_S&:rz_silent1!#lSN9sstep_cfg00!#jMN7!s]$to0!t<P!s\+0!usq!vqm!|e-!#j@$!#Gwu7run!zus3cps".
Ltac2 kr_t_NodesA () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8nil_consC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes6option01K47Corelib4Init5Logic2eq01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics;memory_readC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcctCmemory_read1_hiddenC5ARocqVerifyHarness?AgentSubmission6Common8PropExec7seg_romK47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct9mrestrictC5ARocqVerifyHarness?AgentSubmission3Lib3Mem3mrdI47Corelib4Init5Logic3and00c5ARocqVerifyHarness?AgentSubmission3Lib6NodesA>seg_rom_hiddenC47Corelib4Init5Logic9False_indK47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C5ARocqVerifyHarness?AgentSubmission3Lib3Mem8bytes_atC47Corelib4Init9Datatypes6lengthK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib5Lists4List9nth_errorc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA<mrd_restrictC47Corelib4Init5Logic5proj2I47Corelib4Init5Peano2le00C46Stdlib5Lists4List>nth_error_NoneC56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z3addC5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C46Stdlib5Lists4List6nth_okI47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic3notC45stdpp9bitvector;definitions;bv_unsignedC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<find_segmentC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType<seg_writableC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType9seg_bytesC4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8seg_baseC56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z4to_NC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics?segment_byte_atI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C5ARocqVerifyHarness?AgentSubmission3Lib3Mem5wr_atc5ARocqVerifyHarness?AgentSubmission3Lib6NodesACwview_restrict_someC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula05C56Stdlib6ZArith6BinInt1Z9mod_smallC45stdpp9bitvector;definitions@Z_to_bv_unsignedC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct4woffC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<range_avoidsK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4aregI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsI47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedC4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00C4ELinuxProcessSemantics?LinuxProcessSem5State8with_fdsI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00K4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesI4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS6io_effC4ELinuxProcessSemantics?LinuxProcessSem5State<with_copyinsI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<ranges_avoidC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3ASTC4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS5macctC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3HIDC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct8restrictC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS2HZC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct>H_off_segmentsC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS7HID_offI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I47Corelib4Init5Logic2or00K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01c5ARocqVerifyHarness?AgentSubmission3Lib6NodesA<restrict_svcc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA=restrict_aregC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct4A_wfI5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct4MInv00C5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct=ranges_from_bK47Corelib4Init5Logic2or01C5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litC5ARocqVerifyHarness?AgentSubmission2AS7ExitSim:is_exit_noC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg7rz_exitK47Corelib4Init5Logic2or02C45stdpp9bitvector;definitions6bv_andC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg6t_exitI5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes00C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS:mat_stableI4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00C4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesI47Corelib4Init5Logic2ex00C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS7vm_sameC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputC4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specK47Corelib4Init5Logic2ex01C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS=ast_node_coreC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct7node_okK4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to01I4ELinuxProcessSemantics?LinuxProcessSem3Run5sstep00C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg7node_okC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg:rz_silent1C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3cpsK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C47Corelib4Init5Logic3iffC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS5nretAI4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4TSetC45stdpp9bitvector;definitions4BvWfC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4eff0C4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_removeC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupC4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open:close_specC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec?syscall_spec_57C5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec=close_outcomeC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7fd32_idC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a0_sic5ARocqVerifyHarness?AgentSubmission3Lib6NodesA@vm_same_with_fdsc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA?io_eff_mkEffectc5ARocqVerifyHarness?AgentSubmission3Lib6NodesAAranges_avoid_nil'c5ARocqVerifyHarness?AgentSubmission3Lib6NodesA9ast_node1C47Corelib7Classes?RelationClasses>iff_TransitiveC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes6efferrK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5cmd32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Ioctl:ioctl_specC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec?syscall_spec_29C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Ioctl@tty_only_requestC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecAioctl_tty_outcomeC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a1_sic5ARocqVerifyHarness?AgentSubmission3Lib6NodesA<vm_same_reflC4ELinuxProcessSemantics?LinuxProcessSem5State9errno_retC4ELinuxProcessSemantics?LinuxProcessSem5State6ENOTTYK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry0:C4ELinuxProcessSemantics?LinuxProcessSem2Fs9file_readC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Uaccess@delivered_writesK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry02C4ELinuxProcessSemantics?LinuxProcessSem2Fs9fs_lookupC4ELinuxProcessSemantics?LinuxProcessSem6BvBase8len_wordc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA7AST_offC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct<restrict_memc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA>wr_at_restrictC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;word_to_natC47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnC47Corelib4Init3Nat3minC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3minC47Corelib4Init5Logic8iff_reflC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z8min_specC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List=length_firstnC4ELinuxProcessSemantics?LinuxProcessSem2FsCfile_read_unguardedC5ARocqVerifyHarness?AgentSubmission3Lib5NodesDwr_at_read_bytes_mapC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics@ms_writable_byteC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs9ReadWrite9read_specC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec?syscall_spec_63C5ARocqVerifyHarness?AgentSubmission3Lib5Nodes=access_okb_wrC4ELinuxProcessSemantics?LinuxProcessSem5State:access_okbC5ARocqVerifyHarness?AgentSubmission3Lib6MStateCZ_to_bv_bv_unsignedC4ELinuxProcessSemantics?LinuxProcessSem5State>rw_count_clampC4ELinuxProcessSemantics?LinuxProcessSem5StateDrw_count_clamp_smallC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecAread_file_outcomeC4ELinuxProcessSemantics?LinuxProcessSem5State7in_wmemC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes:in_wmem_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a2_siC4ELinuxProcessSemantics?LinuxProcessSem5State>write_accessesc5ARocqVerifyHarness?AgentSubmission3Lib6NodesAGrange_avoids_of_visibleC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcctAranges_avoid_consC4ELinuxProcessSemantics?LinuxProcessSem5State;eff_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesC47Corelib4Init9Datatypes3appC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem5State9fd_insertC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula06C4ELinuxProcessSemantics?LinuxProcessSem5State>read_bytes_mapC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minK46Stdlib9micromega=RingMicromega3Op201C4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEC4ELinuxProcessSemantics?LinuxProcessSem5State<MAX_RW_COUNTC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec@read_dir_outcomeC4ELinuxProcessSemantics?LinuxProcessSem5State6EISDIRK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry06C5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8bytes_inC4ELinuxProcessSemantics?LinuxProcessSem5StateCcstr_access_len_auxC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes=bytes_in_consC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec;bv_eqb_reflC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqC5ARocqVerifyHarness?AgentSubmission3Lib3Mem7wa_succC47Corelib4Init9Datatypes8list_indC56Stdlib6ZArith4Znat5Nat2Z8inj_succc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA7open_atK47Corelib7Numbers7BinNums1Z03C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei>path_has_slashC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes;bytes_at_inC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<ms_read_byteC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenEmodeled_open_flags_rdC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenBmodeled_open_flagsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open;openat_specC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec?syscall_spec_56C47Corelib7Classes?RelationClasses;reflexivityC4ELinuxProcessSemantics?LinuxProcessSem5State6in_memC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec:open_readsC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes>wa_unsigned_idC56Stdlib5Arith8PeanoNat3Nat9leb_spec0C56Stdlib5Arith8PeanoNat3Nat3lebI47Corelib4Init9Datatypes7reflect00C56Stdlib5Arith8PeanoNat3Nat6leb_leC47Corelib4Init5Logic6eq_symC4ELinuxProcessSemantics?LinuxProcessSem5State=read_cstr_auxC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes<bytes_in_appC5ARocqVerifyHarness?AgentSubmission3Lib5NodesNread_cstr_aux_toolong_bytes_inC4ELinuxProcessSemantics?LinuxProcessSem5State9read_cstrC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecFopenat_toolong_outcomeC56Stdlib5Arith8PeanoNat3Nat6leb_gtC46Stdlib9micromega;ZifyClasses9not_morphK46Stdlib9micromega5Tauto8GFormula07K4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result01C5ARocqVerifyHarness?AgentSubmission3Lib5NodesFread_cstr_aux_bytes_inC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecDopenat_empty_outcomeC4ELinuxProcessSemantics?LinuxProcessSem2Fs8path_eqbC4ELinuxProcessSemantics?LinuxProcessSem2Fs;path_eqb_eqC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec8open_outC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecBopenat_dot_outcomeC47Corelib4Init9Datatypes3orbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open>path_is_dirrefC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecCopenat_file_outcomeC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecEopenat_absent_outcomeC56Stdlib6ZArith6BinInt1Z5ldiffc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA8open_entC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4OpenBopen_ignored_flagsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs5Namei;dotdot_pathC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi:AT_FDCWD32C4ELinuxProcessSemantics?LinuxProcessSem5State8path_maxC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi8dot_pathI4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result00I4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00C47Corelib7Classes?RelationClasses=iff_ReflexiveC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes=AT_FDCWD32_eqC4ELinuxProcessSemantics?LinuxProcessSem5State<ENAMETOOLONGK4ELinuxProcessSemantics?LinuxProcessSem5State;cstr_result02C4ELinuxProcessSemantics?LinuxProcessSem5State6ENOENTc5ARocqVerifyHarness?AgentSubmission3Lib6NodesABcstr_access_len_leC47Corelib4Init3Nat3addC46Stdlib5Lists4List:length_appC46Stdlib9micromega;ZifyClasses3injC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega8ZifyInst7Inj_Z_Zc5ARocqVerifyHarness?AgentSubmission3Lib6NodesAAbytes_at_restrictc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA@open_at_transferc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA9open_charc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA>io_eff_copyinsc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA@open_reads_avoidC46Stdlib5Lists4List9app_nil_rc5ARocqVerifyHarness?AgentSubmission3Lib6NodesA=nretA_copyinsC4ELinuxProcessSemantics?LinuxProcessSem5State8alloc_fdI47Corelib4Init6Specif3sig00I47Corelib4Init9Datatypes3sum00C47Corelib4Init6Specif9proj1_sigK47Corelib4Init6Specif3sig01K47Corelib4Init9Datatypes3sum02C5ARocqVerifyHarness?AgentSubmission3Lib6DecodeCopenat_errnos_rangeC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlgArealizes_nonemptyC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg6t_emitC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg5t_altC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg6t_alt2K5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes01C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg=t_emit_nil_eqC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4t_eqK5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes03C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS4cps2K47Corelib4Init9Datatypes3sum01C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Fs4Open=openat_errnosC4ELinuxProcessSemantics?LinuxProcessSem5State6ENOMEMC4ELinuxProcessSemantics?LinuxProcessSem5State6EACCESC4ELinuxProcessSemantics?LinuxProcessSem5State6EMFILEC4ELinuxProcessSemantics?LinuxProcessSem5State6ENFILE".
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import RzCfg.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Open.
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
ltac2:(KReplay.run1 (kr_t_NodesA ()) [] "h01Hh12msp;1p;2g006lj10Tg007Qj12Tg007oj11Tg009Lj13Tg01=Dj15Tg00;2j24Tg00>O#0#0#0R0#0#0#0#2#1R1g00?4[g01;7%20#1#3\1f0#5'4W1W0o"). Qed.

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
ltac2:(KReplay.run1 (kr_t_NodesA ()) [] "h01rp;1p;2g006lj10Tg007Qj16Tg007oj12Tg01?9j21Tg008lj15Tg00OQj14Tg00;2j23Tg00>O#0#0#0#0#0#0#6#2R0g00Z^,10R0#5%40'3W0o"). Qed.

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

(* In the run's form (`rz`): at the run's list and ROM the path's bytes are still read (first match), and the ROM conjunct is the run's. *)
Lemma open_at_run : forall segs tail path ms, open_at segs path ms ->
  open_at (segs ++ tail) path (set_rom (seg_rom (segs ++ tail)) ms).
Proof.
  intros segs tail path ms (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & _ & Hp).
  exact (conj Hsvc (conj Ha0 (conj Hfl (conj Hnz (conj Hsl (conj Hdd
           (conj eq_refl (bytes_at_app_tail segs tail _ _ _ Hp)))))))).
Qed.

Lemma areg_set_rom : forall r ms n, areg (set_rom r ms) n = areg ms n.
Proof. reflexivity. Qed.

Section IONodeFO.
Variable segs : list Segment.
Variable segtop : Z.

Theorem ast_node_core_fo : forall A Pm PM (I : Type) (evs : I -> list event)
    (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop) ms mo x8
    (eff : I -> SyscallEffect) (mdl : I -> Model),
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall i, syscall_spec (sys_input segs ms x8) mo (Ok (eff i) (mdl i) (evs i))) ->
  (forall e m' ev, syscall_spec (sys_input segs ms x8) mo (Ok e m' ev) ->
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e -> exists i, e = eff i /\ m' = mdl i /\ ev = evs i) ->
  (forall e m' ev, syscall_spec (sys_input segs ms x8) mo (Ok e m' ev) -> m_halted m' = None) ->
  ~ syscall_spec (sys_input segs ms x8) mo Unmodeled ->
  (forall i, vm_same mo (mdl i)) ->
  (forall i, io_eff (eff i)) ->
  (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i))) ->
  (forall i, K i (nretA (restrict (HID A mo) ms) (eff i))) ->
  (forall i, KM i (mdl i)) ->
  (forall i, mat_stable (KM i)) ->
  (forall i, ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo (eff i)) ->
  exists nx : I -> config, node_ok segs (mkCfg ms mo) I evs nx /\ (forall i, AST segtop A (K i) (KM i) (nx i)).
Proof.
  intros A Pm PM I evs K KM ms mo x8 eff mdl Hc Hsvc Hsound Hcompl Hnoh Hnoun Hvm Hio Hav HK HKM Hms Hns.
  destruct Hc as (Hmc & HPm & HPMmo & HZ0). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  set (H := HID A mo) in *.
  assert (Hcov : forall i, lazy_cover H (m_vm_lazy (mdl i)) A).
  { intros i. destruct (Hvm i) as (_ & Hlz & _). rewrite Hlz. apply HID_cover. }
  assert (Hinv : forall i, MInv A (mdl i)) by (intros i; exact (proj1 (proj2 (macct_vm_same segtop A mo (mdl i) (Hvm i) Hmc)))).
  assert (Hnh : forall i, m_halted (mdl i) = None) by (intros i; destruct (Hvm i) as (_ & _ & _ & -> & _); exact Hh).
  destruct (node_syscall_restricted_fo segs H A ms mo x8 I eff mdl evs HAwf Hh Hsvc Hsound Hcompl Hnoh Hnoun Hnh Hcov Hinv Hav Hns)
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

End IONodeFO.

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
  (* The conclusion is the run's (`rz`): for every admissible tail, at the run's list and ROM. *)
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
  (* `cps` speaks of the run (`rz`). For an admissible tail the node is taken by ast_node_core at the run's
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
  rw_pos_einvalb off count = false ->
  let bs := file_read data off (Z_to_bv 64 count) in
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count /\ wr_at segs (ms_mem ms) buf count
                       /\ K (nretA ms (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\ fs_lookup (m_fs mo) p = Some data
                       /\ KM (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo)) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count p off data Hfd Hcnt Hbuf HKM Hpos bs Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo Hc. pose proof (AST_off A Pm PM _ Hc) as HH. destruct Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & W & HK). destruct (HM _ HPM) as (Hlk & Hfs & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2. rewrite restrict_mem in W.
  destruct (wr_at_restrict segs _ HH _ _ _ W) as [Wf Hvis].
  pose proof Wf as (Hb0 & _ & _).
  assert (Hlen : Z.of_nat (length bs) <= count).
  { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
  exists (Z_to_bv 64 63). split; [exact Hsvc|]. intros tail _.
  (* The buffer's writable run is a positive fact over the image's list: it lifts to the run's list (`rz`) by first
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
                  p off data w Hlk Hacc ltac:(rewrite unsigned_lit by lia; exact Hpos) Hfs) as R.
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
  (* In the run's form (`rz`): the path's facts are over the image's list (open_at segs); they lift to the run's list and ROM
     (open_at_run), the SAME characterisation (open_char) is read there, and the node is taken at the run's list. *)
  ltac2:(KReplay.run1z (kr_c_NodesA ()) [] "#$TMp%1p%2p%3p'2g0000S10g000PS11g0010S12Q12O2O!s5$NS13p-0i201xpB1120g002US14p-0!s7%Q12Q!sK$pB100!s+&Q!sG'!s2$0g003KS15g003nS16g004LS17Q!s%$g0051S18O1O1O1S19O1S1:O1S1;O1S1<g005VS1=g006DS1>f!tk%7[S1?g0085S1@g008WS1A!s@$9OS1Bf2f1O2g00:eS1CQ1AO1O3Q13f8f0!sL$;GS1Dg00;bS1Ep,4segsf5f!sL$2Q!sA$=7S1Fg00=SS1GQ18O1f0O2Q1Ff0Q1Gg00>1S1HQ!s%B!uO$S1I!uV%!s$1S1JO2O2S1Kf9f1g00>VS1Lf3g00?hS1Mf1O1O2O2!vi%i211e!w=$1!s9,22ms!s:$2Q14!uT%Q1DQ1?Q!vQ$A;S1Nf1O1f5O3f7!sw%!sb'32mo!sb$3g00Ang00CAS1OQ1Og00D6S1Pp,6segtopf=f<f;f0O5!sD%EFS1Q!vH$2!t=$KQ!sS/@f=f0O1f<f1O5O2pB0!u&$g00E`S1R!w5'!tc$!t['42c'!t[$4Q!sH,2f4!sH'!s+%f0Q13Q14!t=2?f>g00FoS1Sf!wl$!tv$Q!tq>Cf@!tq$?!tq1!tJ-1f8!tJ-!tf$0g00GdS1T!yY$Hc!yb&J7fDfCfBQ1Sf5f4O2S1Uf3O5g00K!su'g00LoS1VfDg00N?S1WQ1U!xL%f!uD1EfDfCQ1Sf6f5!u?%Dg00O5S1X!sK,FQ1WQ1Sf7f6O2S1YO1S1ZO3Q1DfEg00PGS1[Q1VfFQ1Z!w?$Q^S1\Q1Y!tA$1Q1DfDQ1Z!u5$RQS1]fFQ1YO2O2!sT$S`S1^g00U9S1_Q1T!v2'4O3S1`Q1Sg00UVS1ag00VjS1bQ1`O1Q1\Q1Sf8f7O2S1cO!vn$WQ!s0%f<O3f0Q!u;/H!u;&9f8O2!}W%DfHQ!u0%I!sC&:f9O2S1dO1S1eO2!t2$d!u<,GQ1eO1Q1]fIQ1d!u7%Q1DfI!sm&J!sm&;f:O2S1fO1S1g!sm&f!sm,HQ1g!sm%JQ1f!sk%^Q!ur08O3S1hQ1SQ1aQ1bQ1h!uh+<f;O2S1i!uh+!s0$f@O3f0fK!tX&L!tX&=f<O2S1j!sS%\Q!s0%!tU%K!sJ&>f=O2S1kO1!tc%MQ1k!uP'!sn'?f>O2S1l!sJ'NQ1l!u,6<O3S1m!u,-m!u,+@f?O2S1n!u,+!s0$fD!u,$N!t5&Af@!wc$!t2$QQ1SfBfA!zu$!w%'RfBO2fCO2S1of5!ts$Q!#6R+MQ1o!#6S%KfQf1Q1L!s^&TfDO2fEO2Q!#5@2!#5;&!sp1N!s^&SfC!tt$2!s}+R!s}/UfEO2fFO2S1p!t$:!vC4AO3S1q!vC-qO1!sm$DO2fI!zw%!tV+PQ1p!tI+U!tI/XfH!sV$!uH;fMfGf6!uN&?Q1=Q1NfGO1fQO3fSfGO1!sB2HO1fRO3fTfHO!u+5FO3S1r!u+-rO1fJ!tP%fN!u+%!sp'JO1fTO3fWfK!~S$XDQ1Vf\fLO2fMfW!tf$5!w61WfMO3g00YhS1sg00ZGS1tf0g00Z_S1uQ1;!t]$;fXg00[?Q1;g00[_S1vQ1:g00\ES1wO2S1xg00\cS1yQ1;O1O3S1zO3!{5%?g00]CS1{Q1Vf^fNg00]cS1|g00_0S1}g00_MS1~Q16Q!#>p&Q19!#</'20g00`7S21fOg00aHS22!sR$H!sO$!#<k$23O1S24Q1GQ1HQ23!s;%5g00akS26g00bGS27Q24Q25O2dO3S28!#5`%bjS29!x:&1!v,$cJS2:!#:V+51i!xK$!{_4XfNO3Q1sQ1tf0Q!vN/YQ!uw-Q!ur%_fOQ1|Q1}Q1~Q20Q21fPQ22!tb%Q26O3S2;!sY$!t]/Q!tX,!tS%!y:4KO3S2<!y:,2<O1fO!y6$2fS!{@2ZfP!u%:\!u%6bfR!u%3SQ!tsGg00cjfafQfRf\f1f0O6g00eK!sq0RQ!wJ%Q29!tX%f\!su$2g00egO2!{W$!u`/OO3O1Q15Q20O1S2=Q1@!z-$!tH%S2>g00f_!}{+f^fTf3O5Q1E!sn1PO3S2?f^!vO'?!|H$2!xj$h8!sR1QO3S2@Q1af1fUO2S2AfTf_f0f2!uI$iOS2BQ2@Q2AQ1vQ20!zA$!{,+!#DB+2S2C!t/$jEg00kBS2Df0Q21Q1af2fVO2!v''10Q11Q2=Q1sO2S2EO1S2F!u`$Ap-0Q1BfaQ1NfV!vG&l[S2Gg00mSS2H!~V$nQS2Ig00njS2Jf3fXf0O3S2Kg00oeS2Lf2fXQ2=g011<S2Mg0123S2Ng012kS2OfYO1!uU$3fYO2i262fdpB0126S2Pf0O4O2i271r!xW$7!#B_22GQ2HO1Q2IQ2KQ1?!s7'f0g013_S2QQ2Hg014WS2Rf2g015RS2Sg016PS2Tf1O1Q1y!ux'<O2O1S2U!s9,2=!s9%VQ2VQ1yg017HS2W!s\%!vK%XO6S2YO2fX!sG%8@S2ZO1O4O3O2!u+%!#D<+i283entn10112000021012801i291RpB2129!s+$5g0196S2[!#6l%UO1!s0$!w^/f0O2!ux0JQ2B!ye1UO3S2\Q1af5fYO2S2]Q2CO3S2^!wn'_Q2LQ2DQ2^Q21Q2]!|~&S2`fXQ!wH'!wCE_!wC0Q!w>$Q2RQ2`Q!v;+Q!v6=S2a!v2/1!v2&:1f!sH$:f0f_f:O6!uw0`f_!uwDTO3Q1af4fXO2S2b!ut&cfW!ut%d!ut'c!ut$b!ut+efW!xn$MQ2NQ2OfX!zd+X!u+&6!v9Kd!v9;e!v9%W!v9A!v65Q2[!u~%O1!xv%`O2!s7,!v?&f0!v8BV!v8%6fZO2S2f!v8&gfY!v8%h!v8'g!v8$f!v8+ifY!v80Z!v8+Z!v8Sh!v8;i!v8%Y!v8?S2j!v;7i2;1o!sH$;f0Q!#TX%f^O6Q2a!tZ&2jQ1^Q2\Q1SQ2]fXO2f]!#:V$!ts7!vX5X!vX%8f\O2S2k!vX&lf[f0O3!uI;DQ2l!vh$k!#:p'YO2f[!uY9!tV$DQ1FQ!#V#&1O2Q1Ff1Q!#U8$!tqBYO3S2mQ1af9f]O2S2n!tt&of\!ttBo!tt$n!tt+SQ2Tf2O1Q2UQ!#5^&Q2WO1Q2XO6O2f\!u97!w$$m!w$$nf\O2fa!w$%!uJ03!uJ%3!uJI\!w=%<f`O2S2p!uG&qf_!uGBq!uG$p!{#+r!uJ&5!uJ>_!uJ82rQ2Fg019R!#Q%+pfofnf=faf`f_O8!#T#/pg01:iS2sf=foO2fn!#Al$f=faO2f`O2O5g01<<!u^1^O3!si,qQ2sf>fpO2fog01=VS2tQ2t!tm'pB0000S2uQ2tQ2sf?fof8O1!|2$000Q2tfn!s1&1af>fbO2faQ2C!sU$Rf!xM'8!v%;S2vO2S2w!su,b!s1%f0g01>6Q1?Q1@Q2=O1g01>Qfb!s/$?!#6;$C!#Mh$D!wc$=Q21fb!#EX%!#@D$!#G_&xQ26Q!#GU%xO2dO!y/$vQ20g01@9!#@l&H!s/-!#`l&2y!#A%+!t:+12g01@W!#D%+!tE-2yO1S2z!t@-z!t@&O2g01A6O2Q1w!sq$g01B=S2{g01BVQ1;Q1xfl!#DB$!t5%!s@$mflO1Q2:!tL,{g01D1flg01DeO2!sB/2>g01EffbO1Q1b!x`&!#I}$1Fd!s6&g01H7!sI%!u7-!#C5%_Q1;fl!#Gc$4O2!s$,fAO3!xE$t!|K7`O3S2|Q1af@fdO2S2}!|N&~fc!|=+f3!x~&9!x~<30O2S31fc!|/,S32!~:$!}t'1D!tO$~fc!}O31!t8,4!t8&:!};>d!t2/3O3S34!#g%&!~K/32O3!ui7a!#36$Af!wJ$CO3S35fdf1!#JY&S36Q34!s`7bO3S37Q1afBffO2S38!sf&9fef2!sf'f4f0O1f0n2111000010!#:%$000pB0127!v1+36!#3H$!t|$g01I5S3:!sD,!x-$i2<1HpB212<i2=1un0112=010101!su$5!#5v+!u%5_O3S3;Q1af?fcO2S3<!u%&=fbf0!yv$IOS3>!y8&!v_-2Q33O3!t0%g01IiS3?!x:2!vV$!x:=5!x:&;!x:>e!#6O-!wF'@!x723!x7%!w,$1O3S3A!x^&3A!u$1!tI+6!tI&<!tI>f!tI5f5!x%$1!x%G@!x%'!#lp$!wh%O4i2>2Hr!sS$>i2?2r!s_%?!w#%g01JIfcfcO2f0g01K]fbO1!xA&001!t5&5!sT+M7Q31!#K~%NJf2Q2vg01Of!#7D+O2O3!y&7!sg&QCS3BQ1Vfs!xn%Cg01R^S3D!s~$!tU&SdS3EQ2Ff2Q2FQ3BQ3Cf0O2i2@1l!sv$@g01TBQ3;Q1VfrfbO2S3FQ3<fmf>fAO6Q1_Q2Ef2Q2X!yj$U`!s5$O2O6!su$F!sG%g01V>Q2wO1g01W8g01X5!s5$O1O3O2e!sR&3D!s;%2e!uO;Q2sf@fpf9O!#^S&3CQ2}O2S3GQ31O!#4$$3EQ13!sF'FQ3<O2S3HQ2vO2S3IQ13!sm-f0O3i2A1m!t5$AQ3>!sb$3Q1Dfpf9!#qG$?!sv&3GQ3!s7$af@f0O2O3O2i2B3ms!x-%B!tC+!w;%JQ1M!#<n$S3Kg01XnS3Lfof8Q3K!s~+3I!}]$!s9$O3fKf8f4O2g01YIf?Q!sj,3O4O4!tT$HQ2wO2S3Mg01ZcQ3H!y6$O3O6!#>2,Q3MO3!vg<fofcO1f0fF!zC;Q1>fo!sI$k!sI<2{g01\Dg01]ES3NQ2~fcQ31O4!zx&^WQ3NQ3=fbQ2wfb!}/'f3O7!tg5OIQ1Q!tG$O!~E&!s2/1Dg01`7S3O!zL$SQ3<fbO2!tT$uf0O!ta$!#BK-s!yE&Afqf:!wI%P!#@:&O1Q2tfp!s5,f1f0O1O5!#_O&i2C2nx!tf$CO2!tfAQ3OQ2|Q1SQ2}!xe%Q!td=tQ3Pfp!t=3!t7%Q1^Q2|Q3Qfh!#</$!t5437!up$8!#:a$!t2;vQ2sfCfsf<!~G$r!t<3!ss&!#8~/cO3!#Ec%CfgO2ff!t/+1!t/5wQ2sfDftf=!t/$sf2!t//!#aX3d!t&+DfhO2!t-$l!}_%!tT2e!sP+EfiO2fh!tT+3!tT5zQ2sfGfwf@!xL%Rfv!#7n$!tW'g01aM!t/1g!t/+GfkO2fjO2f5Q3?O1foQ1D!#69$bfS3S!s^1hO3S3TQ3N!sd&HflO2fkO2S3U!{<'g01c^S3Vf6!tS$!v--0!sF'dTS3WQ!t'3iO3!t$,Ifm!v=$2!w|$5!z9&2t!#D{&!sr%f3!#:c'3S3XQ1?Q3Wf2Q3Vf9!tL&3!ym&!yu$1000i2D2st!tb$D!s+$1g01eJQ3TQ3U!w,%Q2tf7!v,$!|%%O5f1Q2t!u$4jO3S3Y!u',JfnO2fmO2!td'Q3V!#~i$!u}5Q!ux6lO3S3Z!sv,L!#LO$O2S3[!u~6!ug1<!ug;!ua/Q3L!u?&!t6%3[!ty/:!uj$!tzImO3S3\!tz,MfqO2fpO2S3]!tz%S3^!t}>=!t:'!t~A!sd%3SQ!t:%3]!t~/;!t~+f0f2!s3$!#7J5!u;/^f3f!yi%3!tj?!vi5!z?;4!z?,!sh&3Q3Vf>!sh3!sf;5!sf44Q3Vf?!v<6!#5a$!sh47!{i/_!sk&6Q3VfA!tS,!tM;9!sc/`!sc&8Q3VfC!tP6S3a!#DW%0!sn26!u=45Q3Vf@!sk-!w,$!tn1!sD+Q3af0Q3`Q3E!wu+!xV'!x,+!z?2w!#35-Wf{O2fzO2f0f:O5!t4&;Q3VfF!t4&S3b!xc;=Q3VfH!sN+c!#3;6E2H!$1v$Ei2F2ev!sF$F!td4v!td/V!t`$y!~n,f9!tj+:Q3VfE!ux-E!z_$b!|z7y!s{/Yf}O2f|!s{-!#5v<!vc,!xT,d!{P/I!}<912E!s4$D!tY4x!tY/Xf|O2f{!#5F-bO5Q!#Me+DQ!t='Q3cQ!vw/Q3?Q3L!sE-VfG!wG+eQ3eO3Q3:!u>3O2Q3:!sU$eO2O4O4!ss$Ef;f0f1O7!s4$<!s:&:f0f8!s:'!$3s$n2!~v$0000121!#LF,<!#3=,!#Be$0!sX7!#L{$i2G2e0pB212G!t:%!vJ%!y$%O4i2H2H!u]%Hi2I2H!sx%I!tR=f0!uq$!#=m1!#=`$!v3%5g01f`!sD,{fxfAO1fwfHf6!sI$f0O!#g{$O!s%$D!ss0|fyfBO1fx!yB%?Q1O!#;#%!#<]&Q1\f0!w#$1W!s/%!wr+4!#3E$!t#8}fzfCO1fy!t#-8!t#/J!t#?Q1^Q3Y!sW&fr!#d9$!t23p+01@f|fEO1f{!t5-:!t5/L!t59!sq6Af}fFO1f|f1!sq+;!sq/MQ1\!#|B$Q1W!#|K%3!#CS3nO3f<!u-%v!u-%!t51C!u,%HO1f~!#{D$!t8$>!t8/PQ1\f4!t8'4!t8&3E!uz$!sH$QQ1\f5!sH'!s/&O!t[4!vX$fzO3i2J1c!vz$Jfrf!}@$!$<F9p+01F!tw$f0O1p+01Bf6!$<O+fJQ3L!s\$!#he+JO2Q1FfJ!#he&!st2E!sk%J!st%Af5O5fFf1O4O4fqfpO4!#:s%f0O6i2K3Heq!t:$Ki2L3Hc'!s3$L!}_C!yO%!}S?M2Hn!}S$M!s+%O6i2N3H!#L5%Ni2O3Hn!#|:$O!t<HC!t<=!~c%i2P3Hcr!s3$P!#zK$i2Q5Hcha!#XX$Qi2R2He!s2$R!st+1!tB>1!sL7!uX'S3Hch!t6$S!s+/i2T4Hat!tV%T!s+$7i2U3Hts!s3$Ui2V4Hvis!t0$Vi2W4Hat!w>%W!td=i2X1a!sg$Xi2Y4HKM!#Uz$Yi2Z3Hf!st%Z!vh?!sa%[2HK!sR$[i2\3Hat!s3$\!s_C!{S4?O3S3f!|/%Q1bQ3fO!$;n&CfBO2S3g!|?&Q!s0%fGO3ei2]2_H!tA$]i2^3HPM!s3$^!xqCi2_3HP!ui%_!sSE`3Hm!}8%`!uPB<i2a2H!#ca$a!u\4!#ir$h:!s6+Q1UO3f9!uA$b5Htai!#]1$bi2c4!s4+c!$G>+Q1Sf3f2O2f7!s[$d2Hk!sJ$di2e2H!ts%!zR%!#cm$!#G>$2i2f6cfg_msi2g9!s0$odeln0112J01!zG%f12g!s[$Ji2h1T!s1$hg01iN!tL+!#8t,:f9f8O4!$I`A<!#Nr$f8!$I`0!t5%!u9$i2H!w|%ii2j2H!w[%ji2k3Hc!uv%ki2l3HK!sL%li2m2!z_&mi2n4path!s4$ni2o3KM!ut%oi2p2K!s2%pi2q2!y1&qi2r2!xh&ri2s1A!s1$so").
Qed.

Lemma open_ret_not_errno : forall fds, ret_in_errnos openat_errnos (alloc_fd fds) = false.
Proof.
  intros fds. pose proof (Open.alloc_fd_le fds) as Hle. unfold ret_in_errnos.
  apply Bool.not_true_iff_false. intros Hx. apply existsb_exists in Hx as (e & Hin & Heq).
  pose proof (openat_errnos_range e Hin) as He. apply bv_eqb_eq in Heq.
  assert (Hu : bv_unsigned (alloc_fd fds) = bv_unsigned (errno_ret e)) by (rewrite Heq; reflexivity).
  unfold errno_ret in Hu. rewrite Z_to_bv_unsigned in Hu. unfold bv_wrap, bv_modulus in Hu.
  change (Z.of_N 64) with 64%Z in Hu.
  replace ((- e) mod 2 ^ 64)%Z with (2 ^ 64 - e)%Z in Hu by (apply Z.mod_unique with (-1)%Z; lia).
  lia.
Qed.

(** openat's refusal test at an abstract input and answer (a closed computation on the table, done once; at the
    walk's concrete input [exact] spent minutes unfolding it, and the kernel more at Qed). *)
Lemma refusal_b_openat : forall i m r, in_sysno i = Z_to_bv 64 56 -> refusal_b i m r = ret_in_errnos openat_errnos r.
Proof. intros i m r H. unfold refusal_b. rewrite H. reflexivity. Qed.

Lemma ast_open_ok : forall A Pm PM (Ko : word -> machine_state -> Prop) (KMo : word -> Model -> Prop) path fs ent,
  (forall fdw, mat_stable (KMo fdw)) -> open_ent path fs = Some ent ->
  (forall ms, Pm ms -> open_at segs path ms /\ (forall fdw, Ko fdw (nretA ms (eff0 fdw)))) ->
  (forall mo, PM mo -> m_fs mo = fs /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None
                       /\ KMo (alloc_fd (m_fds mo)) (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo)) ->
  cps segs (AST segtop A Pm PM) (fun c => exists fdw, AST segtop A (Ko fdw) (KMo fdw) c).
Proof using Hwx Hsegs.
  intros A Pm PM Ko KMo path fs ent HKMo Hcl Hm HM T [ms mo] Hc Hk tail Htail. unfold run_cfg.
  pose proof (AST_off A Pm PM _ Hc) as HH. pose proof Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (_ & _ & Hh & _).
  destruct (Hm _ HPm) as (Hat & HKo). destruct (HM _ HPM) as (Hfs & Hfree & HKMom).
  destruct (open_at_transfer _ ms path HH Hat) as [Hat' Hvis].
  pose proof (open_at_below A mo ms path Hat' Hvis) as Hts.
  set (r := seg_rom (segs ++ tail)).
  pose proof (open_at_run segs tail path ms Hat') as Hatr.
  pose proof (open_char (segs ++ tail) (set_rom r ms) mo path Hatr Hts) as Hch. cbv zeta in Hch. rewrite Hfs, Hcl in Hch.
  set (R := open_reads (sys_input (segs ++ tail) (set_rom r ms) (Z_to_bv 64 56)) (areg (set_rom r ms) 11)) in *.
  set (fdw := alloc_fd (m_fds mo)) in *.
  assert (Hok : refusal_b (sys_input (segs ++ tail) (set_rom r ms) (Z_to_bv 64 56)) mo fdw = false)
    by (rewrite refusal_b_openat by reflexivity; exact (open_ret_not_errno (m_fds mo))).
  assert (Hcr : AST segtop A (at_rom r Pm) PM (mkCfg (set_rom r ms) mo)) by (apply AST_at_rom; exact Hc).
  destruct (ast_node_core_fo (segs ++ tail) segtop A (at_rom r Pm) PM unit (fun _ => []) (fun _ => at_rom r (Ko fdw))
             (fun _ => KMo fdw) (set_rom r ms) mo (Z_to_bv 64 56) (fun _ => with_copyins R (mkEffect fdw [] []))
             (fun _ => with_fds (fd_insert (m_fds mo) fdw ent) mo) Hcr) as (nx & Hnd & Hnx).
  - exact (proj1 Hat').
  - intros []. apply Hch. right. split; [exact Hfree| reflexivity].
  - intros e m' ev Hs Hns. apply Hch in Hs.
    destruct Hs as [(e0 & He0 & E)|(_ & E)]; injection E as -> -> ->.
    + exfalso. apply Hns. split; [reflexivity|]. split.
      * change (ret_in_errnos openat_errnos (errno_ret e0) = true). unfold ret_in_errnos.
        apply existsb_exists. exists e0. split; [exact He0| apply bv_eqb_refl].
      * exists (with_copyins R (mkEffect fdw [] [])), (with_fds (fd_insert (m_fds mo) fdw ent) mo), [].
        split; [apply Hch; right; split; [exact Hfree| reflexivity]| exact Hok].
    + exists tt. repeat split.
  - intros e m' ev Hs. apply Hch in Hs.
    destruct Hs as [(e0 & He0 & E)|(_ & E)]; injection E as -> -> ->; exact Hh.
  - intros Hs. apply Hch in Hs. destruct Hs as [(e0 & _ & E)|(_ & E)]; discriminate E.
  - intros []. apply vm_same_with_fds.
  - intros []. apply io_eff_copyins, io_eff_mkEffect.
  - intros []. unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
    rewrite app_nil_r. exact (open_reads_avoid (segs ++ tail) _ (set_rom r ms) path Hatr Hvis).
  - intros []. cbv beta. rewrite nretA_copyins. exists (nretA (restrict (HID A mo) ms) (eff0 fdw)). split; [apply HKo|].
    change (restrict (HID A mo) (set_rom r ms)) with (set_rom r (restrict (HID A mo) ms)). apply nretA_set_rom.
  - intros []. exact HKMom.
  - intros []. apply HKMo.
  - intros []. apply spurious_refusal_not_refusal. exact Hok.
  - apply (rz_silent1 (segs ++ tail) _ (nx tt) T).
    + destruct Hnd as [H1 H2]. split; [intros []; exact (H1 tt)|].
      intros ev st Hs. destruct (H2 ev st Hs) as ([] & -> & ->). exists tt. split; reflexivity.
    + pose proof (Hnx tt) as Hn. cbv beta in Hn. apply AST_of_at_rom in Hn. destruct Hn as (c' & Hc' & Heq). rewrite Heq.
      exact (Hk c' (ex_intro _ fdw Hc') tail Htail).
Qed.

End Rules.
