(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import CatSim ShapeAlg AsanAcct AsanAcctShape AsanCeil BackingAlgebra.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes RelSpec RzCPS NodesA NodesA_mm.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_NodesA_madv () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC4ELinuxProcessSemantics?LinuxProcessSem5Monad4bindC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3addC4ELinuxProcessSemantics?LinuxProcessSem5StateBpage_outside_rangeC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedC46Stdlib5Lists4List6filterC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctDwith_vm_backing_samec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madv;mdl_madviseC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctEsame_but_materializedK47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC4ELinuxProcessSemantics?LinuxProcessSem5State4m_ioC4ELinuxProcessSemantics?LinuxProcessSem5State6m_fsysC4ELinuxProcessSemantics?LinuxProcessSem5State6m_procC4ELinuxProcessSemantics?LinuxProcessSem5State5m_limC4ELinuxProcessSemantics?LinuxProcessSem5State6m_timeC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State7m_pipesC4ELinuxProcessSemantics?LinuxProcessSem5State7m_stdinC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsI47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedC4ELinuxProcessSemantics?LinuxProcessSem5State5m_tidC4ELinuxProcessSemantics?LinuxProcessSem5State=m_rlimit_coreC4ELinuxProcessSemantics?LinuxProcessSem5State7m_clockC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct:eager_usedC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fdI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctKsame_but_materialized_frameC47Corelib4Init5Logic5proj2C47Corelib4Init5Logic5proj1I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00I4ELinuxProcessSemantics?LinuxProcessSem5State7IoState00I4ELinuxProcessSemantics?LinuxProcessSem5State7FsState00I4ELinuxProcessSemantics?LinuxProcessSem5State9ProcState00I4ELinuxProcessSemantics?LinuxProcessSem5State8LimState00I4ELinuxProcessSemantics?LinuxProcessSem5State9TimeState00I4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00I4ELinuxProcessSemantics?LinuxProcessSem5State;InputStream00I47Corelib7Numbers7BinNums1Z00I4ELinuxProcessSemantics?LinuxProcessSem5State7FdState00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madv@mdl_madvise_sameK4ELinuxProcessSemantics?LinuxProcessSem5State5Model01K4ELinuxProcessSemantics?LinuxProcessSem5State7VmState01K47Corelib4Init5Logic2eq01I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem5State7VmState00C4ELinuxProcessSemantics?LinuxProcessSem5State>vm_backed_mapsC4ELinuxProcessSemantics?LinuxProcessSem5StateAmaps_subtract_allC4ELinuxProcessSemantics?LinuxProcessSem5State:live_bytesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madv@mdl_madvise_lazyc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madvBmdl_madvise_vmmapsC46Stdlib5Lists4List4inclC46Stdlib5Lists4List2InC46Stdlib5Lists4List9filter_InI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib5Lists4List7existsbc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madv?mdl_madvise_matC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_backing_usedC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra@filter_length_leI47Corelib4Init5Peano2le00C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K47Corelib7Numbers7BinNums1Z02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcctEvm_backing_used_splitC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04I47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeK47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op203c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madvAmdl_madvise_eagerC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra<model_ivs_wfC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra6ivs_wfC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanCeil:init_sp_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mm<lazy_in_mapsC47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init9Datatypes3fstI47Corelib4Init5Logic2ex00I4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00C4ELinuxProcessSemantics?LinuxProcessSem5State8in_sysnoC5ELinuxProcessSemantics?LinuxProcessSem3Sys8Dispatch:lookup_armC5ELinuxProcessSemantics?LinuxProcessSem3Sys8Dispatch7sa_specC4ELinuxProcessSemantics?LinuxProcessSem5Monad9unmodeledC4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5int32C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm7Madvise<madvise_specC47Corelib4Init5Logic3iffC47Corelib7Classes?RelationClasses;reflexivityC4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specI4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00I4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I5ELinuxProcessSemantics?LinuxProcessSem3Sys8Dispatch7SpecArm00C5ELinuxProcessSemantics?LinuxProcessSem3Sys<SyscallTable:spec_tableC47Corelib7Classes?RelationClasses=iff_ReflexiveC56Stdlib6ZArith6BinInt1Z3powC4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZC45stdpp9bitvector;definitions4BvWfK45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4aregC45stdpp9bitvector;definitions7Z_to_bvC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm7MadviseCmadvise_dontneed_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanCeilFpage_round_up_Z_ge_allC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputK47Corelib4Init9Datatypes4prod01C47Corelib7Classes9Morphisms?eq_proper_proxyc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madv@syscall_spec_233C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm7MadviseBmadvise_dontneed_bC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK46Stdlib9micromega5Tauto8GFormula07C5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes9w_is0_litC4ELinuxProcessSemantics?LinuxProcessSem5Monad3SysC47Corelib4Init9Datatypes4negbC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7err_retC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall8ret_onlyC56Stdlib6ZArith6BinInt1Z3lebC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm7MadviseEmadvise_dontneed_nextC4ELinuxProcessSemantics?LinuxProcessSem5Monad6modifyC4ELinuxProcessSemantics?LinuxProcessSem5Monad4pureC4ELinuxProcessSemantics?LinuxProcessSem5Monad>bind_get_modelK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome02I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec6Ok_injC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib7RelSpec<Unmodeled_OkC47Corelib4Init5Logic9False_indK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C56Stdlib6ZArith6BinInt1Z6leb_gtC56Stdlib6ZArith6BinInt1Z6eqb_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a2_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a1_siC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes8in_a0_siC56Stdlib6ZArith6BinInt1Z6moduloK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01K4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05C47Corelib4Init9Datatypes3appC47Corelib7Classes?RelationClasses>iff_TransitiveK46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem5Monad9get_modelI4ELinuxProcessSemantics?LinuxProcessSem5State5event00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K47Corelib4Init5Logic4True01I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C4ELinuxProcessSemantics?LinuxProcessSem5State6EINVALC4ELinuxProcessSemantics?LinuxProcessSem5State:two_pow_64C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanCeilHpage_round_up_Z_aligned'C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K47Corelib4Init9Datatypes:comparison02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct=page_allowedbC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3ASTI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8realizes00K4ELinuxProcessSemantics?LinuxProcessSem3Run6config01C4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS5macctC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS2HZC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct4A_wfI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct4MInv00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3HIDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct8restrictC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA<restrict_svcC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6NodesA=restrict_aregc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madv>madv_req_factsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madvEmadvise_dontneed_charC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mmHpage_of_byte_in_aligned'C4ELinuxProcessSemantics?LinuxProcessSem5State9page_baseC4ELinuxProcessSemantics?LinuxProcessSem5State>page_in_rangesC47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes3orbC46Stdlib4Bool4Bool<andb_false_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct7A_bytesC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct;minv_budgetC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mm8MInv_cutc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madvBmdl_madvise_haltedC4ELinuxProcessSemantics?LinuxProcessSem3Run;zeros_coverC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mm?zeros_cover_oneC47Corelib4Init9Datatypes9andb_propC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct3mkHC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS5nretAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mm;ast_node_mmC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3cpsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanAcct=ranges_from_bC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madvBmat_stable_madvisec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madvDast_madvise_dontneedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mmEpage_allowedb_cons_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mmIpage_of_byte_out_aligned'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mmFpage_allowedb_cons_outK47Corelib5Lists7ListDef6Forall02C46Stdlib4Bool4Bool:orb_true_rK46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subC46Stdlib4Bool4Bool>andb_false_iffC56Stdlib6ZArith6BinInt1Z6ltb_geK46Stdlib9micromega5Tauto8GFormula06C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State;region_freeC4ELinuxProcessSemantics?LinuxProcessSem5State<map_containsC46Stdlib5Lists4List>existsb_existsC47Corelib4Init9Datatypes?andb_true_introC46Stdlib4Bool4Bool;andb_true_rI47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra7coveredC46Stdlib5Lists4List?Forall_cons_iffC4ELinuxProcessSemantics?LinuxProcessSem5State:iv_overlapC46Stdlib4Bool4Bool=negb_true_iffC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specC46Stdlib4Bool4Bool=orb_false_iffC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra5in_ivC47Corelib4Init9Datatypes8list_indI46Stdlib5Lists4List6Exists00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madv<noaccess_posC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec9u64_rangec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madvHregion_free_of_uncoveredC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra5iv_wfC4ELinuxProcessSemantics?LinuxProcessSem5State;iv_subtractC46Stdlib5Lists4List:in_app_iffC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8min_specC46Stdlib5Lists4List8nil_consC4ELinuxProcessSemantics?LinuxProcessSem5State=maps_subtractK47Corelib5Lists7ListDef6Forall01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS>BackingAlgebra?ivs_wf_cons_invC46Stdlib5Lists4List:Forall_appC46Stdlib5Lists4List=Forall_forallc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madv@iv_subtract_pos'C4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spK4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mm;mdl_mmap_rwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mmBmdl_mmap_rw_vmmapsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mm9mdl_fixedC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_fixed_rw_nextc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib;NodesA_madvBmaps_subtract_pos'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mm@mdl_fixed_vmmapsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mm:mdl_munmapC4ELinuxProcessSemantics?LinuxProcessSem5State:map_removeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib9NodesA_mmAmdl_munmap_vmmaps".
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition mdl_madvise (mo : Model) (addr n : word) : Model := madvise_dontneed_next mo addr n.

Section Proj.
Variables (mo : Model) (a n : word).

Lemma mdl_madvise_same : same_but_materialized mo (mdl_madvise mo a n).
Proof. unfold mdl_madvise, madvise_dontneed_next. apply with_vm_backing_same. Qed.

Lemma mdl_madvise_vmmaps : m_vmmaps (mdl_madvise mo a n) = m_vmmaps mo.
Proof. exact (proj1 (proj2 (same_but_materialized_frame _ _ mdl_madvise_same))). Qed.
Lemma mdl_madvise_lazy : m_vm_lazy (mdl_madvise mo a n) = m_vm_lazy mo.
Proof. exact (proj1 (proj2 (proj2 (same_but_materialized_frame _ _ mdl_madvise_same)))). Qed.
Lemma mdl_madvise_mat : m_vm_materialized (mdl_madvise mo a n)
  = List.filter (page_outside_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n)) (m_vm_materialized mo).
Proof. destruct mo as [fd [maps lazy mat] io fs proc lim tm]. reflexivity. Qed.
Lemma mdl_madvise_fds : m_fds (mdl_madvise mo a n) = m_fds mo.
Proof. destruct mo as [fd [maps lazy mat] io fs proc lim tm]. reflexivity. Qed.
Lemma mdl_madvise_fs : m_fs (mdl_madvise mo a n) = m_fs mo.
Proof. destruct mo as [fd [maps lazy mat] io fs proc lim tm]. reflexivity. Qed.
Lemma mdl_madvise_halted : m_halted (mdl_madvise mo a n) = m_halted mo.
Proof. destruct mo as [fd [maps lazy mat] io fs proc lim tm]. reflexivity. Qed.
Lemma mdl_madvise_eager : eager_used (mdl_madvise mo a n) = eager_used mo.
Proof. unfold eager_used. rewrite mdl_madvise_vmmaps, mdl_madvise_lazy. reflexivity. Qed.

Lemma mdl_madvise_mat_incl : incl (m_vm_materialized (mdl_madvise mo a n)) (m_vm_materialized mo).
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_madv ()) ["Proj"] "h01lh11Ah22Hph31fh41xh51Hh61pp;1p;2p;3p;4p;6g006:j11Tg006_j1BTg007=j1:Tg00Bej15Tg007`j29Tg008Jj2<Tg008gj2;j38Tg009hj16Tg00:hj34Tg00iRj37Tg00ikj30Tg00QnR0j23Tg00jBj4ATg00T[j3@Tg00=3j3=Tg0048j6>Tg00Akj3?Tg00j`R1f0R2g00k@3?p=2g00@O#1#1#1#1#1#1#BR3#:R4#5R5p,1aR6,93R7p,1nR8,93,<7R3';R9p,2moR:#6R;544R<A742;X05A042<g00k`p4p710R5P1\2R1f1R=f2R>#5R?P0f3R0A40>270=f4R@?0>=P0P>O1#2'3[RAA00=2P>P=O1#2'3A4@0=90@>RB[f5?00>P@P0O1#2'3\BP0P>P=P2CAP=n2001000000120000000W0W4W3W1PA^0?^4=^31^15P2P4P9P>P;P=O5A04>;A873>#2'3A040;A8730#2;@2b2b5W2X64A74<;eA=:68#6g00l<E>o"). Qed.

Lemma mdl_madvise_backing_le : vm_backing_used (mdl_madvise mo a n) <= vm_backing_used mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_madv ()) ["Proj"] "h01zh14__x1h24__x2h34__x3h41Hh52H0h67__arithh74__ffh88__varmaph95__with:4cstrh;5cstr0h<1lp;3p;1p;2p;4p;8p;6p;<p;7g00=3j3dTg00OUj1GTg006:j14Tg006_j1cTg007=j1XTg009hj1=Tg00mkj27Tg00nKR0j15Tg00nkj22Tg008Jj21Tg00oHj1ETg010FR1j20Tg00Bej1FTg007`j2CTg008gj2YTg00:hj3WTg010bj3VTg012TR2j2UTg00a2j29Tg012nj4RTg013Uj1<Tg014:j2;Tg014cj1DTg015Bj3QTg015kj2PTg016Wj2OTg017Cj1MTg017cj3LTg018Cj2:Tg018aj4KTg019?j1JTg019]j1NTg01:Hj28Tg01:kj1ITg01;Pj4@Tg01<;j1HTg01<]j1TTg01=;j2bTg01=^j3>Tg01>Aj3?Tg01>dj8aTg01?Hj2`Tg01?jj2]Tg00Akj3ZTg01@Vj3[Tg01A5j4\Tg0048j66Tg01Agj1BTg01CXl<^Tg01D=j7_Tf0R3#4#4p=3g01Dag00\>R4P2P0P1g01E@f5f4f3R1f2R0f1R2P3M<^p=SP2g01EbR5g01FAR6P6g01FaR7P3g01GAF_p=AP4p,2moR8p,1aR9p,1nR:3dR;#GR<g00@OR=#4R>#4#3#3R?#cR@#XRA%=;RB'7#5g01GaRC'2RD'1RE%E8RF,03X04P4%G8RG%=8RH,7ARI#5RJ/2C'1RK10E3X04P4PG113D/0KX04%FARD1C@9R91C@:,19'YR9=WAHR@17A3#5/2C,1G/0KX<DAVA9H17A@R@/UIRAPA%5@RA/0JR9P@PA194APIPJ194JESP3CRP9%<Ig01HYRI/0J%<@10IAg01I7R@g01IcR9,;4RH%D9#D,;49Q4Hg01JB'P'O%M@3L%F@P41:40P21:41CK%J4%N4R@P5P6P6P7P4184>R>g01JnR5%I=,84RHC@,A@%H6P4184=R=%3?#3#3#TR?,b4R69>4>5?4P5A>4H69?4=C@,A@Ga1`@7P3P0g00j`R@g00k@R7'91]30=Z@7dA[4I2C\b7b8b9X14X24X341020120?,12121?,12'0[^14^24^34P3PJPAPGP1O4b6b;b:b512AC,1G/0Keb4PBg00l<E6P<g01KUE6PF%B8E6%E;%B;E6o"). Qed.
End Proj.

Lemma mat_stable_madvise : forall (KM : Model -> Prop) mo a n, mat_stable KM -> KM mo -> KM (mdl_madvise mo a n).
Proof. intros KM mo a n HKM H. exact (HKM mo _ (mdl_madvise_same mo a n) H). Qed.

Lemma model_ivs_wf_madvise : forall mo a n, model_ivs_wf mo -> model_ivs_wf (mdl_madvise mo a n).
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_madv ()) [] "h01Hh11ah21lh32moh41nh51vp;1p;3p;2p;6g006:j10Tg006_j1@Tg007=j1<Tg01Njj18Tg00A4j14Tg01PXj19Tg01QNj11Tg01S6j17Tg00=3j36Tg00CEj13Tg01T0j15Tg00Qnj22Tg00BEj2;Tg00Bej1?Tg00f0j3>Tg0048j6:Tg00g`j3=Tg00aLg00@O#0#0#0#0#0#0#@#<R0f2R1#8g00U6R2f3R3#4f0R4#9#1%74#1f4R5?631#3#1%54'2'2'2X521;00#?R2%33%45R5#9#1%75#1%14%55'2'2'2X22P4f1R49631R2#3A>314E:%42A=314E:%82eW0X40W1W3o"). Qed.

Lemma lazy_in_maps_madvise : forall mo a n, lazy_in_maps mo -> lazy_in_maps (mdl_madvise mo a n).
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_madv ()) [] "h01eh12ivh21Hh31ah41lh52moh61nh71vp;1p;2p;3p;6g006:j10Tg006_j1ETg007=j1@Tg01UVj17Tg00A4j16Tg00BEj2DTg00=3j3:Tg00CEj13Tg00ikj32Tg01W@j34Tg007`j21Tg01W]j2?Tg01PXj19Tg01X9j3>Tg010Fj2=Tg008Jj2<Tg00Qnj25Tg01XVj2;Tg00Bej1CTg00f0j3ATg0048j68Tg00g`j3BTg00aLg00@O#0#0#0#0#0#0#ER0#@R1f2R2#7g00U6R3f3R4#61D11R5f0R6f5f4R7;:4#3525g01HYf1R89411,10'?R9%979256A>116,10R7A>114,10R:'=A4114,10,<:A4116,10,<7'='5R7'5X05,;5[[]1X73%C5R3%34A2568f8#6#99256/57X05,;5\9[^15X43P6A:428R6#3AA428E8%66AB428E8%76eW2X61W3W5o"). Qed.

Lemma syscall_spec_233 : forall i m o,
  bv_unsigned (in_sysno i) = 233%Z ->
  syscall_spec i m o <-> madvise_spec (in_arg i 0) (in_arg i 1) (int32 (in_arg i 2)) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma madvise_dontneed_char : forall segs ms mo addr len o,
  0 < len < 2^64 -> 0 <= addr -> addr mod page_size = 0 -> addr + page_round_up_Z len < 2^64 ->
  areg ms 10 = Z_to_bv 64 addr -> areg ms 11 = Z_to_bv 64 len -> areg ms 12 = Z_to_bv 64 4 ->
  madvise_dontneed_ok (m_vmmaps mo) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 233)) mo o <->
  o = Ok (mkEffect (Z_to_bv 64 0) [] [(Z_to_bv 64 addr, Z_to_bv 64 (page_round_up_Z len))])
         (mdl_madvise mo (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len))) [].
Proof.
  intros segs ms mo addr len o Hlen Hpos Hal Hend H10 H11 H12 Hok.
  pose proof (page_round_up_Z_ge_all len) as HnZ.
  rewrite syscall_spec_233 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, H10, H11, H12.
  unfold madvise_spec.
  assert (E0 : bv_unsigned (Z_to_bv 64 addr) = addr) by (apply unsigned_lit; lia).
  assert (E1 : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  assert (E2 : madvise_dontneed_b (int32 (Z_to_bv 64 4)) = true) by (vm_compute; reflexivity).
  assert (E3 : w_is0 (Z_to_bv 64 len) = false) by (rewrite w_is0_lit by lia; apply Z.eqb_neq; lia).
  rewrite E0, E1, E2, E3, (proj2 (Z.eqb_eq _ _) Hal). cbn [negb].
  rewrite (proj2 (Z.leb_gt _ _)) by (unfold two_pow_64; lia).
  rewrite bind_get_model. cbv zeta. rewrite Hok.
  unfold mdl_madvise. sys_unfold. split.
  - intros H. destruct o as [y m2 evs|]; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
Qed.

Section RuleMadvise.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Lemma madv_req_facts : forall addr len, 0 < len < 2^64 -> 0 <= addr -> addr mod page_size = 0 ->
  addr + page_round_up_Z len <= 2^47 ->
  bv_unsigned (Z_to_bv 64 addr) = addr /\ bv_unsigned (Z_to_bv 64 (page_round_up_Z len)) = page_round_up_Z len
  /\ 0 < page_round_up_Z len /\ page_round_up_Z len mod 4096 = 0 /\ addr mod 4096 = 0 /\ (addr + page_round_up_Z len) mod 4096 = 0.
Proof.
  intros addr len Hlen Hpos Hal Htop.
  pose proof (page_round_up_Z_ge_all len). pose proof (page_round_up_Z_aligned' len) as Hnl. unfold page_size in Hnl, Hal.
  repeat split; try (apply unsigned_lit); try lia.
Qed.

Theorem ast_madvise_dontneed : forall A Pm PM K KM addr len,
  0 < len < 2^64 -> 0 <= addr -> addr mod page_size = 0 -> addr + page_round_up_Z len <= 2^47 ->
  (forall p : word, addr <= bv_unsigned p -> bv_unsigned p + 4096 <= addr + page_round_up_Z len -> page_allowedb A p = true) ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 233) /\ areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
       /\ areg ms 12 = Z_to_bv 64 4
       /\ K (nretA ms (mkEffect (Z_to_bv 64 0) [] [(Z_to_bv 64 addr, Z_to_bv 64 (page_round_up_Z len))]))) ->
  (forall mo, PM mo ->
       madvise_dontneed_ok (m_vmmaps mo) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true
       /\ KM (mdl_madvise mo (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)))) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM addr len Hlen Hpos Hal Htop Hvis Hm HM T [ms mo] Hc Hk.
  pose proof Hc as (Hmc & HPm & HPMmo & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  destruct (Hm _ HPm) as (Hsvc & H10 & H11 & H12 & HK). rewrite restrict_svc in Hsvc. rewrite restrict_areg in H10, H11, H12.
  destruct (HM _ HPMmo) as (Hok & HKM).
  destruct (madv_req_facts addr len Hlen Hpos Hal Htop) as (Ea & En & HnP & Hnl & Hlo & Hhi).
  set (nZ := page_round_up_Z len) in *. set (a := Z_to_bv 64 addr) in *. set (n := Z_to_bv 64 nZ) in *.
  (* WAY D: the call's characterisation at the RUN's input, for every tail: the same lemma, at the run's list and at
     the state with the run's ROM (its registers are the same). *)
  assert (Hchar : forall tail o,
            syscall_spec (sys_input (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) (Z_to_bv 64 233)) mo o <->
            o = Ok (mkEffect (Z_to_bv 64 0) [] [(a, n)]) (mdl_madvise mo a n) []).
  { intros tail o. apply (madvise_dontneed_char (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) mo addr len o
                            Hlen Hpos Hal ltac:(fold nZ; lia) H10 H11 H12 Hok). }
  assert (HID_in : forall x, addr <= bv_unsigned x < addr + nZ -> HID A (mdl_madvise mo a n) x = false).
  { intros x Hx. unfold HID, mkH. destruct (page_of_byte_in_aligned' x addr (addr + nZ) Hlo Hhi Hx) as [P1 P2].
    rewrite (Hvis (page_base x) P1 P2). rewrite andb_false_r. cbn [orb]. apply Z.leb_gt. lia. }
  apply (ast_node_mm segs segtop A A Pm PM unit tt (fun _ => K) (fun _ => KM) ms mo (Z_to_bv 64 233)
           (fun _ => Z_to_bv 64 0) (fun _ => [(a, n)]) (fun _ => []) (fun _ => mdl_madvise mo a n) T Hc Hsvc).
  - intros tail _ []. apply Hchar. reflexivity.
  - intros tail _ o Ho. left. exists tt. exact (proj1 (Hchar tail o) Ho).
  - intros tail _ []. apply FOStep.no_spurious_sysno. vm_compute. intuition congruence.
  - intros []. split; [exact HAwf|]. split; [|split; [rewrite mdl_madvise_halted; exact Hh|]].
    + apply (MInv_cut A A mo _ addr (addr + nZ) HMInv (fun p H => H) Hlo Hhi); [rewrite mdl_madvise_mat, Ea, En; reflexivity| |].
      * intros p _ Hin. rewrite mdl_madvise_lazy. exact Hin.
      * rewrite mdl_madvise_eager, mdl_madvise_vmmaps. exact (minv_budget _ _ HMInv).
    + split; [rewrite mdl_madvise_lazy; exact Hr| exact Ht].
  - intros [] x Hx. rewrite zeros_cover_one, Ea, En in Hx. apply andb_prop in Hx as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
    apply HID_in. lia.
  - intros [] x Hx. discriminate Hx.
  - intros [] x _ _. rewrite mdl_madvise_lazy. reflexivity.
  - intros [] x _. rewrite mdl_madvise_vmmaps. reflexivity.
  - intros []. exact HK.
  - intros []. exact HKM.
  - intros [] c' Hc'. exact (Hk c' Hc').
Qed.

Corollary ast_madvise_dontneed_ms : forall A Pm PM K KM addr len,
  0 < len < 2^64 -> 0 <= addr -> addr mod page_size = 0 -> addr + page_round_up_Z len <= 2^47 ->
  (forall p : word, addr <= bv_unsigned p -> bv_unsigned p + 4096 <= addr + page_round_up_Z len -> page_allowedb A p = true) ->
  mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 233) /\ areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
       /\ areg ms 12 = Z_to_bv 64 4
       /\ K (nretA ms (mkEffect (Z_to_bv 64 0) [] [(Z_to_bv 64 addr, Z_to_bv 64 (page_round_up_Z len))]))) ->
  (forall mo, PM mo ->
       madvise_dontneed_ok (m_vmmaps mo) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM addr len Hlen Hpos Hal Htop Hvis HKMs Hm HM.
  apply (ast_madvise_dontneed A Pm PM K KM addr len Hlen Hpos Hal Htop Hvis Hm).
  intros mo HPM. destruct (HM mo HPM) as [Hok HKM]. split; [exact Hok|]. apply mat_stable_madvise; assumption.
Qed.

Theorem ast_madvise_dontneed_grow : forall A Pm PM K KM addr len,
  0 < len < 2^64 -> 0 <= addr -> addr mod page_size = 0 -> addr + page_round_up_Z len <= 2^47 ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 233) /\ areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
       /\ areg ms 12 = Z_to_bv 64 4
       /\ K (nretA ms (mkEffect (Z_to_bv 64 0) [] [(Z_to_bv 64 addr, Z_to_bv 64 (page_round_up_Z len))]))) ->
  (forall mo, PM mo ->
       madvise_dontneed_ok (m_vmmaps mo) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true
       /\ eager_used mo + page_round_up_Z len + A_bytes A <= vm_limit (m_vmmaps mo)
       /\ KM (mdl_madvise mo (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)))) ->
  cps segs (AST segtop A Pm PM) (AST segtop ((addr, addr + page_round_up_Z len) :: A) K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM addr len Hlen Hpos Hal Htop Hm HM T [ms mo] Hc Hk.
  pose proof Hc as (Hmc & HPm & HPMmo & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  destruct (Hm _ HPm) as (Hsvc & H10 & H11 & H12 & HK). rewrite restrict_svc in Hsvc. rewrite restrict_areg in H10, H11, H12.
  destruct (HM _ HPMmo) as (Hok & Hbud & HKM).
  destruct (madv_req_facts addr len Hlen Hpos Hal Htop) as (Ea & En & HnP & Hnl & Hlo & Hhi).
  set (nZ := page_round_up_Z len) in *. set (a := Z_to_bv 64 addr) in *. set (n := Z_to_bv 64 nZ) in *.
  set (A' := (addr, addr + nZ) :: A) in *.
  (* WAY D: the call's characterisation at the RUN's input, for every tail: the same lemma, at the run's list and at
     the state with the run's ROM (its registers are the same). *)
  assert (Hchar : forall tail o,
            syscall_spec (sys_input (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) (Z_to_bv 64 233)) mo o <->
            o = Ok (mkEffect (Z_to_bv 64 0) [] [(a, n)]) (mdl_madvise mo a n) []).
  { intros tail o. apply (madvise_dontneed_char (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) mo addr len o
                            Hlen Hpos Hal ltac:(fold nZ; lia) H10 H11 H12 Hok). }
  (* the new range is allowed in A', so its bytes are never hidden *)
  assert (HID_in : forall x, addr <= bv_unsigned x < addr + nZ -> HID A' (mdl_madvise mo a n) x = false).
  { intros x Hx. unfold HID, mkH. destruct (page_of_byte_in_aligned' x addr (addr + nZ) Hlo Hhi Hx) as [P1 P2].
    unfold A'. rewrite (page_allowedb_cons_in addr (addr + nZ) A (page_base x) P1 P2).
    rewrite andb_false_r. cbn [orb]. apply Z.leb_gt. lia. }
  apply (ast_node_mm segs segtop A A' Pm PM unit tt (fun _ => K) (fun _ => KM) ms mo (Z_to_bv 64 233)
           (fun _ => Z_to_bv 64 0) (fun _ => [(a, n)]) (fun _ => []) (fun _ => mdl_madvise mo a n) T Hc Hsvc).
  - intros tail _ []. apply Hchar. reflexivity.
  - intros tail _ o Ho. left. exists tt. exact (proj1 (Hchar tail o) Ho).
  - intros tail _ []. apply FOStep.no_spurious_sysno. vm_compute. intuition congruence.
  - intros []. split; [|split; [|split; [rewrite mdl_madvise_halted; exact Hh|]]].
    + unfold A', A_wf. constructor; [|exact HAwf]. cbn [fst snd]. unfold page_size. lia.
    + apply (MInv_cut A A' mo _ addr (addr + nZ) HMInv).
      * intros p Hp. unfold A', page_allowedb in *. cbn [existsb]. rewrite Hp. apply orb_true_r.
      * exact Hlo.
      * exact Hhi.
      * rewrite mdl_madvise_mat, Ea, En. reflexivity.
      * intros p _ Hin. rewrite mdl_madvise_lazy. exact Hin.
      * rewrite mdl_madvise_eager, mdl_madvise_vmmaps. unfold A'. cbn [A_bytes fst snd]. lia.
    + split; [rewrite mdl_madvise_lazy; exact Hr| exact Ht].
  - intros [] x Hx. rewrite zeros_cover_one, Ea, En in Hx. apply andb_prop in Hx as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
    apply HID_in. lia.
  - intros [] x Hx. discriminate Hx.
  - intros [] x Hx _. unfold mkH. rewrite mdl_madvise_lazy. rewrite zeros_cover_one, Ea, En in Hx. apply andb_false_iff in Hx.
    assert (Hxo : bv_unsigned x < addr \/ addr + nZ <= bv_unsigned x)
      by (destruct Hx as [Hx|Hx]; [apply Z.leb_gt in Hx| apply Z.ltb_ge in Hx]; lia).
    unfold A'. rewrite (page_allowedb_cons_out addr (addr + nZ) A (page_base x)); [reflexivity| |lia].
    exact (page_of_byte_out_aligned' x addr (addr + nZ) Hlo Hhi Hxo).
  - intros [] x _. rewrite mdl_madvise_vmmaps. reflexivity.
  - intros []. exact HK.
  - intros []. exact HKM.
  - intros [] c' Hc'. exact (Hk c' Hc').
Qed.

End RuleMadvise.

Lemma madvise_dontneed_ok_intro : forall h (a n : word) e,
  In e (vm_maps h) ->
  bv_unsigned (fst e) <= bv_unsigned a -> bv_unsigned a + bv_unsigned n <= bv_unsigned (fst e) + bv_unsigned (snd e) ->
  region_free (vm_reserved h) a n = true ->
  region_free (vm_noaccess h) a n = true ->
  madvise_dontneed_ok h a n = true.
Proof.
  intros h a n e Hin H1 H2 Hr Hn. unfold madvise_dontneed_ok. rewrite Hr, Hn, andb_true_r. cbn [andb].
  unfold map_contains. apply existsb_exists. exists e. split; [exact Hin|].
  apply andb_true_intro. split; apply Z.leb_le; assumption.
Qed.

Definition noaccess_pos (mo : Model) : Prop :=
  Forall (fun iv : word * word => 0 < bv_unsigned (snd iv)) (vm_noaccess (m_vmmaps mo)).

Lemma region_free_of_uncovered : forall l (lo n : word),
  Forall (fun iv : word * word => 0 < bv_unsigned (snd iv)) l -> 0 < bv_unsigned n ->
  (forall z, bv_unsigned lo <= z < bv_unsigned lo + bv_unsigned n -> covered l z = false) ->
  region_free l lo n = true.
Proof.
  induction l as [|[a sz] l IH]; intros lo n Hpos Hn Hunc; [reflexivity|].
  apply Forall_cons_iff in Hpos as [Hp Hl]. cbn [fst snd] in Hp. cbn [region_free].
  apply andb_true_intro. split.
  - apply negb_true_iff. unfold iv_overlap.
    destruct (Z.ltb_spec (bv_unsigned lo) (bv_unsigned a + bv_unsigned sz)) as [H1|H1]; [|reflexivity].
    destruct (Z.ltb_spec (bv_unsigned a) (bv_unsigned lo + bv_unsigned n)) as [H2|H2]; [|reflexivity].
    exfalso. specialize (Hunc (Z.max (bv_unsigned lo) (bv_unsigned a)) ltac:(lia)).
    unfold covered in Hunc. cbn [existsb] in Hunc. apply orb_false_iff in Hunc as [Hunc _].
    unfold in_iv, in_rng, B, S in Hunc. cbn [fst snd] in Hunc.
    apply andb_false_iff in Hunc as [Hunc|Hunc]; [apply Z.leb_gt in Hunc| apply Z.ltb_ge in Hunc]; lia.
  - apply IH; [exact Hl| exact Hn|]. intros z Hz. specialize (Hunc z Hz). unfold covered in *. cbn [existsb] in Hunc.
    apply orb_false_iff in Hunc as [_ Hunc]. exact Hunc.
Qed.

Lemma region_free_noaccess_of_uncovered : forall mo (lo n : word),
  noaccess_pos mo -> 0 < bv_unsigned n -> bv_unsigned lo + bv_unsigned n <= 2^64 ->
  (forall a : word, bv_unsigned lo <= bv_unsigned a < bv_unsigned lo + bv_unsigned n ->
     covered (vm_noaccess (m_vmmaps mo)) (bv_unsigned a) = false) ->
  region_free (vm_noaccess (m_vmmaps mo)) lo n = true.
Proof.
  intros mo lo n Hpos Hn Hend Hunc. apply region_free_of_uncovered; [exact Hpos| exact Hn|].
  intros z Hz. pose proof (u64_range lo) as Rl.
  specialize (Hunc (Z_to_bv 64 z)). rewrite unsigned_lit in Hunc by lia. exact (Hunc Hz).
Qed.

Lemma iv_subtract_pos' : forall (a sz : word) lo hi q,
  iv_wf (a, sz) -> 0 < bv_unsigned sz -> In q (iv_subtract a sz lo hi) -> 0 < bv_unsigned (snd q).
Proof.
  intros a sz lo hi q Hwf Hs Hin. unfold iv_wf, B, S in Hwf. cbn [fst snd] in Hwf.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  unfold iv_subtract in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - destruct (bv_unsigned a <? lo) eqn:El; [|destruct Hin]. apply Z.ltb_lt in El.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite unsigned_lit by lia. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:Er; [|destruct Hin]. apply Z.ltb_lt in Er.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite unsigned_lit by lia. lia.
Qed.

Lemma maps_subtract_pos' : forall l lo hi,
  ivs_wf l -> Forall (fun iv : word * word => 0 < bv_unsigned (snd iv)) l ->
  Forall (fun iv : word * word => 0 < bv_unsigned (snd iv)) (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hwf Hpos; [constructor|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. apply Forall_cons_iff in Hpos as [Hh Ht]. cbn [maps_subtract].
  apply Forall_app. split; [|exact (IH lo hi Hl Ht)].
  apply Forall_forall. intros q Hq. exact (iv_subtract_pos' a sz lo hi q Ha Hh Hq).
Qed.

Lemma noaccess_pos_mmap_rw : forall mo a n, noaccess_pos mo -> noaccess_pos (mdl_mmap_rw mo a n).
Proof. intros mo a n H. unfold noaccess_pos. rewrite mdl_mmap_rw_vmmaps. exact H. Qed.

Lemma noaccess_pos_fixed : forall flags mo a n, model_ivs_wf mo -> noaccess_pos mo -> noaccess_pos (mdl_fixed flags mo a n).
Proof.
  intros flags mo a n (_ & Wn & _) H. unfold noaccess_pos. rewrite mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_noaccess].
  apply maps_subtract_pos'; assumption.
Qed.

Lemma noaccess_pos_munmap : forall mo a n, model_ivs_wf mo -> noaccess_pos mo -> noaccess_pos (mdl_munmap mo a n).
Proof.
  intros mo a n (_ & Wn & _) H. unfold noaccess_pos. rewrite mdl_munmap_vmmaps. cbn [vm_noaccess].
  apply maps_subtract_pos'; assumption.
Qed.

