(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (munmap's cut by maps_subtract; the channel reader through the mmap and munmap models; grant_ok34 takes the hint and Linux's placement; the mmap(NULL) rule names a0 and carries the place_declined_b premise through mmap34_stock and mmap34_char; mmap34_nohalt, given an Ok answer, rules out the declined branch). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/Lib/NodesA_mm.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 288 of its 925 lines of code are new or changed and 591 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Lib/NodesA_mm.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04 Require Import Mmap Mprotect.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import CatSim ShapeAlg AsanAcct AsanAcctShape AsanCeil BackingAlgebra.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_NodesA_mm () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C46Stdlib5Lists4List2hdC4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC35stdpp7tactics<f_equal_helpC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C47Corelib4Init9Datatypes3fstC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes4andbC4ELinuxProcessSemantics?LinuxProcessSem5State>page_in_rangesC47Corelib4Init9Datatypes3orbK47Corelib4Init5Logic2eq01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC46Stdlib5Lists4List;existsb_appI47Corelib4Init5Logic2eq00C46Stdlib5Lists4List7existsbC46Stdlib5Lists4List2InI47Corelib4Init5Logic2ex00C47Corelib4Init5Logic3iffI47Corelib4Init5Logic3and00C47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC46Stdlib5Lists4List>existsb_existsC47Corelib4Init9Datatypes9andb_propC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6leb_leK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive01C47Corelib4Init9Datatypes?andb_true_introK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C47Corelib7Classes?RelationClasses>iff_TransitiveI47Corelib7Numbers7BinNums1Z00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics?LinuxProcessSem5Monad4bindc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmDpage_in_ranges_true'C5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra7coveredC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra5in_ivC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6ltb_ltK47Corelib7Numbers7BinNums1Z02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205C5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra6ivs_wfI47Corelib4Init5Logic2or00C5ARocqVerifyHarness?AgentSubmission6Common8PropExec9u64_rangeC56Stdlib6ZArith6BinInt1Z3powC4ELinuxProcessSemantics?LinuxProcessSem5State=maps_subtractK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4prod01C5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra?ivs_wf_cons_invC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra5iv_wfC4ELinuxProcessSemantics?LinuxProcessSem5State;iv_subtractC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z8leb_specC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z8min_specC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes3nat02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz02C46Stdlib4Bool4Bool;orb_false_rK46Stdlib9micromega7EnvRing5PExpr07C5ARocqVerifyHarness?AgentSubmission3Lib6MState<unsigned_litc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmCpage_in_ranges_app'c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmDpage_in_ranges_cons'C47Corelib4Init9Datatypes8list_indK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula06K47Corelib4Init9Datatypes4bool02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes3nat01c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmFpage_in_ranges_coveredC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebraAmaps_subtract_semC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra9sum_countC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool=negb_true_iffC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra6in_rngC46Stdlib4Bool4Bool>andb_false_iffC56Stdlib6ZArith6BinInt1Z6leb_gtC56Stdlib6ZArith6BinInt1Z6ltb_geC46Stdlib4Bool4Bool<orb_true_iffK47Corelib4Init5Logic2or01K46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZAmul_nonneg_nonnegK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z7mod_mulC4ELinuxProcessSemantics?LinuxProcessSem5State9page_basec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@page_base_facts'C47Corelib4Init5Logic3notC5ARocqVerifyHarness?AgentSubmission3Lib9LiaTuning9zify_doneK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K47Corelib4Init5Logic2or02C4ELinuxProcessSemantics?LinuxProcessSem3Run;zeros_coverI47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem3Run;apply_zerosK47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State;region_freeC46Stdlib4Bool4Bool=andb_true_iffC4ELinuxProcessSemantics?LinuxProcessSem5State:iv_overlapc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm<lazy_in_mapsC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC46Stdlib5Lists4List9in_or_appc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmDregion_free_disjointI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C46Stdlib5Lists4List:in_app_iffC46Stdlib5Lists4List8nil_consC46Stdlib5Lists4List7forallbC46Stdlib5Lists4List>forallb_forallc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmBiv_subtract_startsC46Stdlib5Lists4List;forallb_appC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct=ranges_from_bC47Corelib4Init5Logic5proj2C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC4ELinuxProcessSemantics?LinuxProcessSem5StateAmaps_subtract_allC4ELinuxProcessSemantics?LinuxProcessSem5State:live_bytesC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra8live_msaC47Corelib4Init5Logic5proj1C5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebraJmaps_subtract_all_app_cutsC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct:eager_usedC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra1BC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra1SC56Stdlib6ZArith6BinInt1Z6to_natC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra=zcount_le_lenC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra6zcountC56Stdlib6ZArith6BinInt1Z6of_natC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra7S_rangeC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra8iv_countC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib5Lists4List6filterC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra=zcount_nonnegC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@mmap_noreserve_bc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm7flags50c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm:flags16434C4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spK4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00C4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_fixed_rw_nextC4ELinuxProcessSemantics?LinuxProcessSem5State;with_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_forget_rangeC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_add_lazyc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm9mdl_fixedc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm;noreserve50C4ELinuxProcessSemantics?LinuxProcessSem5State=lazy_interiorc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm>noreserve16434C4ELinuxProcessSemantics?LinuxProcessSem5StateBpage_outside_rangeC4ELinuxProcessSemantics?LinuxProcessSem5State:map_removeC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra;ivs_wf_consc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm;mdl_mmap_rwc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmBmdl_mmap_rw_vmmapsc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@iv_count_le_sizec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@mdl_mmap_rw_lazyc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm?eager_used_sem'C5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra<model_ivs_wfC5ARocqVerifyHarness?AgentSubmission2AS8AsanCeil:init_sp_okC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra;overlap_sumc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@mdl_fixed_vmmapsC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra;covered_appc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@covered_subtractC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra>sum_count_monoC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra?sum_count_or_leC56Stdlib6ZArith6BinInt1Z8le_transc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@mdl_fixed_lazy50C5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebraElazy_interior_alignedc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmCmdl_fixed_lazy16434c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm:mdl_munmapC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra=ivs_wf_filterc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmAmdl_munmap_vmmapsC56Stdlib6ZArith6BinInt1Z=add_le_mono_rc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmDsum_count_filter_le'c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm?mdl_munmap_lazyI5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct4MInv00C5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct=page_allowedbC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct7A_bytesI46Stdlib5Lists4List5NoDup00C46Stdlib5Lists4List<NoDup_filterC46Stdlib5Lists4List9filter_Inc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@aligned_page_outK5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct4MInv01c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmLpage_in_ranges_subtract_out'c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmHpage_of_byte_in_aligned'c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmKpage_in_ranges_subtract_in'C5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3HIDc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmIpage_of_byte_out_aligned'C5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct3mkHK45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7set_regC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm?apply_unmaps_atc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm>apply_zeros_atK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C4ELinuxProcessSemantics?LinuxProcessSem5State7eff_retC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_regsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8ms_fregsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics9ms_pc_valC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_resvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_fcsrC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_copiesC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_writesC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5ms_pcC45stdpp9bitvector;definitions6bv_addC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS5nretAI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00C5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct8restrictC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct9mrestrictC46Stdlib5LogicHFunctionalExtensionalityIfunctional_extensionalityC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct7node_okC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputI4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00C4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01I4ELinuxProcessSemantics?LinuxProcessSem3Run5sstep00C5ARocqVerifyHarness?AgentSubmission2AS8AsanAcctNmaterialize_model_accesses_nilK4ELinuxProcessSemantics?LinuxProcessSem3Run5sstep04I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem3Run?mi_account_stepK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_effectC4ELinuxProcessSemantics?LinuxProcessSem5StateJmaterialize_model_accessesC4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specC4ELinuxProcessSemantics?LinuxProcessSem5State8m_killedK4ELinuxProcessSemantics?LinuxProcessSem5State5event03K4ELinuxProcessSemantics?LinuxProcessSem5State5event04C4ELinuxProcessSemantics?LinuxProcessSem5StateIm_killed_of_m_halted_noneK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome02K4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C4ELinuxProcessSemantics?LinuxProcessSem3Run@advance_past_svcI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to00I4ELinuxProcessSemantics?LinuxProcessSem3Run6config00K4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to02I4ELinuxProcessSemantics?LinuxProcessSem5State5event00K5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes01c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm:node_ok_mmC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3ASTC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS5macctI5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes00C4ELinuxProcessSemantics?LinuxProcessSem3Run9cfg_modelC4ELinuxProcessSemantics?LinuxProcessSem3Run6cfg_msC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS2HZC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct4A_wfc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmArestrict_nretA_mmC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS:HID_of_mkHc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm<nretA_mm_memC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlgArealizes_nonemptyC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg6t_emitC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg5t_altC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg=t_emit_nil_eqC5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4t_eqK5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg8realizes03C5ARocqVerifyHarness?AgentSubmission2AS8ShapeAlg4TSetC47Corelib4Init9Datatypes6lengthC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcctCallowed_pages_boundC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_backing_usedC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcctEvm_backing_used_splitI47Corelib5Lists7ListDef6Forall00C45stdpp9bitvector;definitions4BvWfC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes4aregC4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapDmmap_grant_refusableC4ELinuxProcessSemantics?LinuxProcessSem5State6in_argC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap9mmap_specC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec@syscall_spec_222C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_off_aligned_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_anon_bC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7eqb_neqC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C5ARocqVerifyHarness?AgentSubmission3Lib5Nodes9w_is0_litC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap>mmap_modeled_bC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec?mmap_rw_outcomeC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec<mmap_err_outC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm:grant_ok34C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapAwith_mmap_backingC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a5_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a4_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a3_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a2_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a1_siC5ARocqVerifyHarness?AgentSubmission3Lib5Nodes8in_a0_siC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapHmmap_noreserve_backed_okc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm;noreserve34I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@vm_gap_availableC5ARocqVerifyHarness?AgentSubmission3Lib6NodesA<restrict_svcC5ARocqVerifyHarness?AgentSubmission3Lib6NodesA=restrict_aregC5ARocqVerifyHarness?AgentSubmission2AS8AsanCeilFpage_round_up_Z_ge_allC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapDvm_gap_available_iffC4ELinuxProcessSemantics?LinuxProcessSem5State>alloc_top_roomc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmCvm_backing_used_le'c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm>A_bytes_nonnegI47Corelib4Init6Specif3sig00K47Corelib4Init6Specif3sig01C47Corelib4Init6Specif9proj1_sigc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm;mmap34_charc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmEeager_used_mmap_rw_leC5ARocqVerifyHarness?AgentSubmission2AS8AsanAcct>MInv_transportc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmBmdl_mmap_rw_haltedc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm?zeros_cover_onec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm=lazy_off_freec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm;ast_node_mmC5ARocqVerifyHarness?AgentSubmission3Lib5RzCPS3cpsC4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizeC4ELinuxProcessSemantics?LinuxProcessSem5State:two_pow_64C4ELinuxProcessSemantics?LinuxProcessSem5State<map_containsC4ELinuxProcessSemantics?LinuxProcessSem5Monad3SysC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_pglen_ok_bC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall7err_retC4ELinuxProcessSemantics?LinuxProcessSem5Monad9unmodeledC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapAmmap_plain_anon_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_noaccess_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapFmmap_reserve_refusableC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapEmmap_fixed_noaccess_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@mmap_errnos_whenC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall:errno_fromC4ELinuxProcessSemantics?LinuxProcessSem5State9errno_retC4ELinuxProcessSemantics?LinuxProcessSem5Monad6chooseC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapMmmap_fixed_noaccess_span_nextC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_fixed_rw_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapImmap_noreplace_noaccess_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapCmmap_noreplace_rw_bC4ELinuxProcessSemantics?LinuxProcessSem5Monad>bind_get_modelC4ELinuxProcessSemantics?LinuxProcessSem5Monad3altC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapImmap_fixed_destroyed_nextC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec6Ok_injC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapGmmap_fixed_rw_budget_okC56Stdlib6ZArith6BinInt1Z6eqb_eqC4ELinuxProcessSemantics?LinuxProcessSem5Monad4pureC4ELinuxProcessSemantics?LinuxProcessSem5Monad6modifyC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapEwith_mmap_replacementC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapCwith_mmap_destroyedC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapKmmap_fixed_commit_refusableC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapJmmap_fixed_fresh_refusableC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapLmmap_fixed_rw_span_budget_okC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapGmmap_fixed_rw_span_nextC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapImmap_fixed_span_refusableC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec<Unmodeled_OkC4ELinuxProcessSemantics?LinuxProcessSem5Monad9get_modelC4ELinuxProcessSemantics?LinuxProcessSem5State6EINVALC4ELinuxProcessSemantics?LinuxProcessSem5State6ENOMEMC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapGmmap_destructive_errnosC4ELinuxProcessSemantics?LinuxProcessSem5State6EEXISTC5ARocqVerifyHarness?AgentSubmission2AS8AsanCeilHpage_round_up_Z_aligned'c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm9req_factsC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebraTmmap_fixed_rw_budget_ok_commit_introC46Stdlib6ZArith4Zdiv9Zplus_modc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm?mmap_fixed_charc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm=mdl_fixed_matc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmLpage_in_ranges_subtract_keepc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmEeager_used_fixed50_lec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm8MInv_cutc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@mdl_fixed_haltedc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmFranges_from_b_subtractc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm:HID_cut_inc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm;HID_cut_outC56Stdlib6ZArith6BinInt1Z;le_gt_casesC56Stdlib6ZArith6BinInt1Z;lt_ge_casesc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm@noaccess_cut_outC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebraVmmap_fixed_rw_budget_ok_recommit_introC46Stdlib4Bool4Bool<andb_false_rc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmEpage_allowedb_cons_inc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmHpage_in_ranges_cons_out'c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmFpage_allowedb_cons_outK47Corelib5Lists7ListDef6Forall02C46Stdlib4Bool4Bool:orb_true_rc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmHeager_used_fixed16434_lec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmBranges_from_b_consC4ELinuxProcessSemantics?LinuxProcessSem5State7map_hasC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;munmap_specC5ARocqVerifyHarness?AgentSubmission3Lib7RelSpec@syscall_spec_215C5ARocqVerifyHarness?AgentSubmission3Lib7RelSpecDmunmap_exact_outcomec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mm>mdl_munmap_matc5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmDeager_used_munmap_lec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmAmdl_munmap_haltedC4ELinuxProcessSemantics?LinuxProcessSem5State9TASK_SIZEC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebraHmodel_ivs_wf_with_vmmapsC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebra@maps_subtract_wfC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebraRmodel_ivs_wf_with_mmap_replacementC5ARocqVerifyHarness?AgentSubmission2AS>BackingAlgebraLmodel_ivs_wf_vm_forget_rangec5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmCiv_subtract_pieces'c5ARocqVerifyHarness?AgentSubmission3Lib9NodesA_mmEmaps_subtract_pieces'".
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04 Require Import MmapComplete.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import NodesAmmFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require RefNodes MmapSim.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma page_in_ranges_cons' : forall p iv l,
  page_in_ranges p (iv :: l)
  = (((bv_unsigned (fst iv) <=? bv_unsigned p) && (bv_unsigned p + page_size <=? bv_unsigned (fst iv) + bv_unsigned (snd iv)))
     || page_in_ranges p l)%bool.
Proof. reflexivity. Qed.

Lemma page_in_ranges_app' : forall p l1 l2,
  page_in_ranges p (l1 ++ l2) = (page_in_ranges p l1 || page_in_ranges p l2)%bool.
Proof. intros. unfold page_in_ranges. apply existsb_app. Qed.

Lemma page_in_ranges_true' : forall p l,
  page_in_ranges p l = true <->
  exists iv, In iv l /\ bv_unsigned (fst iv) <= bv_unsigned p /\ bv_unsigned p + page_size <= bv_unsigned (fst iv) + bv_unsigned (snd iv).
Proof.
  intros p l. unfold page_in_ranges. rewrite existsb_exists. split.
  - intros [iv [Hin Hb]]. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. eauto.
  - intros (iv & Hin & H1 & H2). exists iv. split; [exact Hin|]. apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.

Lemma page_in_ranges_covered : forall p l, page_in_ranges p l = true -> covered l (bv_unsigned p) = true.
Proof.
  intros p l Hp. apply page_in_ranges_true' in Hp as (iv & Hin & H1 & H2).
  unfold covered. apply existsb_exists. exists iv. split; [exact Hin|].
  unfold in_iv, in_rng, B, S. unfold page_size in H2. apply andb_true_intro. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
Qed.

Lemma page_in_ranges_subtract_out' : forall (p : word) l lo hi,
  ivs_wf l -> lo <= hi ->
  (bv_unsigned p + page_size <= lo \/ hi <= bv_unsigned p) ->
  page_in_ranges p (maps_subtract l lo hi) = page_in_ranges p l.
Proof.
  intros p l lo hi Hwf Hlh Hout. pose proof (u64_range p) as Rp. unfold page_size in *.
  induction l as [|[a sz] l IH]; [reflexivity|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. cbn [maps_subtract]. rewrite page_in_ranges_app', page_in_ranges_cons', (IH Hl). f_equal.
  cbn [fst snd]. unfold iv_wf, B, S in Ha. cbn [fst snd] in Ha.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  unfold iv_subtract. rewrite page_in_ranges_app'.
  destruct (Z.ltb_spec (bv_unsigned a) lo) as [El|El]; destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)) as [Er|Er];
    cbn [page_in_ranges existsb fst snd app orb]; unfold page_size; rewrite ?unsigned_lit by lia; rewrite ?orb_false_r.
  - destruct Hout as [Hout|Hout].
    + destruct (Z.leb_spec (bv_unsigned a) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + Z.min (bv_unsigned sz) (lo - bv_unsigned a)));
      destruct (Z.leb_spec (Z.max (bv_unsigned a) hi) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (Z.max (bv_unsigned a) hi + (bv_unsigned a + bv_unsigned sz - Z.max (bv_unsigned a) hi)));
      destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + bv_unsigned sz)); cbn; try reflexivity; exfalso; lia.
    + destruct (Z.leb_spec (bv_unsigned a) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + Z.min (bv_unsigned sz) (lo - bv_unsigned a)));
      destruct (Z.leb_spec (Z.max (bv_unsigned a) hi) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (Z.max (bv_unsigned a) hi + (bv_unsigned a + bv_unsigned sz - Z.max (bv_unsigned a) hi)));
      destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + bv_unsigned sz)); cbn; try reflexivity; exfalso; lia.
  - destruct Hout as [Hout|Hout];
    destruct (Z.leb_spec (bv_unsigned a) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + Z.min (bv_unsigned sz) (lo - bv_unsigned a)));
      destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + bv_unsigned sz)); cbn; try reflexivity; exfalso; lia.
  - destruct Hout as [Hout|Hout];
    destruct (Z.leb_spec (Z.max (bv_unsigned a) hi) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (Z.max (bv_unsigned a) hi + (bv_unsigned a + bv_unsigned sz - Z.max (bv_unsigned a) hi)));
      destruct (Z.leb_spec (bv_unsigned a) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + bv_unsigned sz)); cbn; try reflexivity; exfalso; lia.
  - destruct Hout as [Hout|Hout];
    destruct (Z.leb_spec (bv_unsigned a) (bv_unsigned p)); destruct (Z.leb_spec (bv_unsigned p + 4096) (bv_unsigned a + bv_unsigned sz)); cbn; try reflexivity; exfalso; lia.
Qed.

Lemma page_in_ranges_subtract_in' : forall (p : word) l lo hi,
  ivs_wf l -> lo <= bv_unsigned p < hi ->
  page_in_ranges p (maps_subtract l lo hi) = false.
Proof.
  intros p l lo hi Hwf Hp.
  destruct (page_in_ranges p (maps_subtract l lo hi)) eqn:E; [|reflexivity]. exfalso.
  pose proof (page_in_ranges_covered p _ E) as C.
  destruct (maps_subtract_sem l lo hi Hwf ltac:(lia)) as (_ & _ & Cv). rewrite Cv in C.
  apply andb_prop in C as [_ C]. apply negb_true_iff in C. unfold in_rng in C.
  apply andb_false_iff in C as [C|C]; [apply Z.leb_gt in C | apply Z.ltb_ge in C]; lia.
Qed.

Lemma page_in_ranges_cons_in' : forall (p a n : word) l,
  bv_unsigned a <= bv_unsigned p -> bv_unsigned p + page_size <= bv_unsigned a + bv_unsigned n ->
  page_in_ranges p ((a, n) :: l) = true.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) [] "h04__x1h14__x2h21Hh31nh47__arithh54__ffh68__varmaph75__with84__x3h94__x4h:2b1h;2b2h<1mh=2H1h>2H2h?1ah@1bhA1lhB1pp;1p;2p;4p;3p;6p;7p;8g007oj15Tg008Tj1]Tg0092j1KTg009Uj2ETg00:5j1ATg00;2j22Tg00Fij23Tg00<9j21Tg00cGj4GTg00:Uj3FTg00;\j24Tg00<Vj3CTg00=3j2>Tg00=Qj2:Tg00>Nj27Tg00`6j2?Tg01C9j2VTg00GEj2UTg00HZj1RTg00I:j28Tg00IXj1QTg00J6j49Tg00JTj1JTg00K2j1ITg00K]j26Tg00L@j4;Tg00Lkj1HTg00MMj2LTg00>kj2DTg00Moj2MTg00N[j3NTg00O:j4OTg00Olj3=Tg00POj1PTg00Gej4BTg00Q4j3STg01CYj3TTg00bgj3\Tg013oj3[Tg004Gj6ZTg00Abj3WTg00Q]j7XTg00RAj8YTg00?jR0f0R1g00ReR23Wp=0f1R3g00SER4g00SdR5P5g00TDR6P1g00TdFXp=<f3R7P4P5P5P6f2R4P3P1GYp=@g00?ER8#5R9#5R:#5#5#5#5#]R;#KR<1E<<R=#A12;4R>12;7R?'3f4R@,2;RAg00@JRB'111?>'3P0P<P<P@P7CGR?9F<<,2;R>f5RC,2;RD'411DBAC<<?,2;,1>'4'>1:C4'7R>%01REX@0g00CbRF1731#0%04%03RG'?RH[1?GE1743#0[RG1774#0\H1V31P1n2001000000120000000X;0X:0PG^;0^:0P1f6RG,2;RH,4DRE11HB11DA'4RA'>RI1:G7RG%0I%0G%0E%0Ag00V5RGPF1431#01343RF[13311443#0[RI1474#0\F1U31P1n2001000000120000000X<GW3RFPI^<G^3GRIP1PHf7,2;RJg00VSRK#RRL%AKRKPG18G4P3%QGRMC9%JGRN%IGROPG16G8RPg00W?RQ16G9R9C;,<ORR%H5R5PRC@1LO6R6P1P41D021M14#0dg00Wf=NG3COR2b5b6b7X0GX1G13131334[^0G^1GP1f8,2;R;PJP@O3b4O3b2PFPIP111JB11HDPLPKPGPG18G@P4PMC9P318G7C9PNPOPGA=GP9PQ%P8,6G16G:5=GC;,<OROP5POC@P6P2b5b6b7X0GX1GX8GX9G11131147'31134117@'3[^0G^1G^8G^9GP1PHPJPBP;P7O5b4O3b2CB9SEA3TO3b2%0>eA\=?4,:CA[C?4EZW>W=WAX3<X?<WBo"). Qed.

Lemma page_in_ranges_cons_out' : forall (p a n : word) l,
  (bv_unsigned p + page_size <= bv_unsigned a \/ bv_unsigned a + bv_unsigned n <= bv_unsigned p) ->
  page_in_ranges p ((a, n) :: l) = page_in_ranges p l.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) [] "p'0h02H1h11bi001bh22b0h32H0h44__p1h54__x1h64__x2h74__x3h81Hh97__arithh:4__ffh;8__varmaph<5__with=1ah>1lh?1nh@1pp;1p;2p;4p;3p;7p;6p;8g007oj1:Tg008Tj1UTg0092j1KTg009Uj2cTg00:5j1GTg00;2j21Tg00<9j20Tg00Fij22Tg00`6j2>Tg00cGj4JTg00:Uj3ITg00;\j24Tg00<Vj3bTg00=Qj26Tg00ifj2BTg00\Uj25Tg00heR0j3ATg00]Qj1VTg00Abj3;Tg00HZj1TTg00I:j2@Tg00J6j4STg00JTj1RTg00K2j1QTg00K]j2<Tg00]oj2MTg00Olj3?Tg00POj1LTg00Lkj1NTg0185j7OTg015Xj6PTg00MMj2HTg00>kj2ETg00Moj2aTg00N[j3`Tg00O:j4_Tg00m\j2]Tg00bgj3\Tg013oj3[Tg004Gj6ZTg00=3j2CTg00>Nj2DTg00L@j4XTg00Q]j7WTg00RAj8^Tf0R1#:#:p=7f2R2f1R3'C/D1p=Yg00?jR4?;31p=Ff3R5/C2/D3=;41p=3g00V5R6P3g00W?P1CXp=9P3g00SER7g00SdR8P8g00TDR9P1g00TdFWp=8P5P7P8P8P9P2P3P1G^p==g00?ER:#:R;#:#7#7R<#UR=#KR>1c>>R?#G11=5R@g00@JRA'011=2RB'211=3,0B/2@'>P4P>P>P5P2CJRC9I>>,1=RDf4RE,1=RF'410FARAAb>>C,1=,0D'416E3RD3YRGf5RH/62,F1X141B@F12@F15F@14@FRI3A11=HRJ,4FP4P0f6RF,1=RK,2J15KJP3f8RJ,1=RL%7<#7#7#VR<'0RMf7,1=RN/0KRO'4RP16JHRJPJC3P312KN1BMORJ12MO15OM;APRPf9RO,1=RM/0<10LN'4RQP4P0f:,1=RR/0<RS10MLRL'2RT15LSRLg00ReRSP3f<RU/6ORVPVC3P3f;,1=RW/0<RX10RMRR'2RMA;4SVp-0RYg00VSRZ#T%GZP61@62P31@65CS%R6%Q6RZ1<6:R[1M6<5?6R\1<6;R;%L:,<65?6R:'9,8Z%N8R]PZ19;[,8ZP]PZPZP7P8P8P919\;,8Z19:[,8ZFOP]PZP7P8P8P9PHEPC=C=C=1HZ9P1P21E4S1a12=;4Sdg00Wf=`63C_b:b;b<X56X66X76W4101<1032'21223102</25105E/22'>PF[[[^56^66^76^4YP1g01;NPW11=Uf=,1=P3PHPOO7b9']PSPSPVPVC3eW0P1O115RXRR1E4VRXPSg018YROPVPVC3eW0P1O1n200210000000021100010000b2b1W3P1O115NKPJPPPQP4P0PTPLPOP3PVPVC3P3PXPOPSPVPVC3eX0MP1O1PXPOPOPVPVC3eX0RP1O1n200210000000021000010000b2b1W3P1O1n200210000000021100011000b2b1PI10@B,4APDPDC3e1FGDeA\?C3,6EA[EC3EZW8W>X?>X=>W@o"). Qed.

Lemma page_base_facts' : forall a : word,
  bv_unsigned (page_base a) <= bv_unsigned a /\ bv_unsigned a < bv_unsigned (page_base a) + 4096
  /\ bv_unsigned (page_base a) mod 4096 = 0.
Proof.
  intros a. unfold page_base, page_base_of, page_size. pose proof (u64_range a) as Ha.
  pose proof (Z.div_mod (bv_unsigned a) 4096 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (bv_unsigned a) 4096 ltac:(lia)) as M.
  assert (H0 : 0 <= bv_unsigned a / 4096 * 4096 <= bv_unsigned a) by (split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]|]; lia).
  rewrite unsigned_lit by lia. split; [lia|]. split; [lia|]. apply Z.mod_mul. lia.
Qed.

Lemma page_of_byte_in_aligned' : forall (x : word) lo hi,
  lo mod 4096 = 0 -> hi mod 4096 = 0 -> lo <= bv_unsigned x < hi ->
  lo <= bv_unsigned (page_base x) /\ bv_unsigned (page_base x) + 4096 <= hi.
Proof.
  intros x lo hi Hlo Hhi Hx. pose proof (page_base_facts' x) as (P1 & P2 & P3).
  set (p := bv_unsigned (page_base x)) in *.
  pose proof (Z.div_mod p 4096 ltac:(lia)) as Dp. pose proof (Z.div_mod lo 4096 ltac:(lia)) as Dl.
  pose proof (Z.div_mod hi 4096 ltac:(lia)) as Dh. rewrite P3 in Dp. rewrite Hlo in Dl. rewrite Hhi in Dh.
  split; nia.
Qed.

Lemma page_of_byte_out_aligned' : forall (x : word) lo hi,
  lo mod 4096 = 0 -> hi mod 4096 = 0 -> (bv_unsigned x < lo \/ hi <= bv_unsigned x) ->
  bv_unsigned (page_base x) + 4096 <= lo \/ hi <= bv_unsigned (page_base x).
Proof.
  intros x lo hi Hlo Hhi Hx. pose proof (page_base_facts' x) as (P1 & P2 & P3).
  set (p := bv_unsigned (page_base x)) in *.
  pose proof (Z.div_mod p 4096 ltac:(lia)) as Dp. pose proof (Z.div_mod lo 4096 ltac:(lia)) as Dl.
  pose proof (Z.div_mod hi 4096 ltac:(lia)) as Dh. rewrite P3 in Dp. rewrite Hlo in Dl. rewrite Hhi in Dh.
  destruct Hx as [Hx|Hx]; [left|right]; nia.
Qed.

Lemma aligned_page_out : forall (p : word) lo hi,
  bv_unsigned p mod 4096 = 0 -> lo mod 4096 = 0 -> hi mod 4096 = 0 -> (bv_unsigned p < lo \/ hi <= bv_unsigned p) ->
  bv_unsigned p + 4096 <= lo \/ hi <= bv_unsigned p.
Proof.
  intros p lo hi Hp Hlo Hhi Hx.
  pose proof (Z.div_mod (bv_unsigned p) 4096 ltac:(lia)) as Dp. pose proof (Z.div_mod lo 4096 ltac:(lia)) as Dl.
  rewrite Hp in Dp. rewrite Hlo in Dl. destruct Hx as [Hx|Hx]; [left|right]; nia.
Qed.

Lemma zeros_cover_one : forall (a n x : word),
  zeros_cover [(a, n)] x = ((bv_unsigned a <=? bv_unsigned x) && (bv_unsigned x <? bv_unsigned a + bv_unsigned n))%bool.
Proof. intros. unfold zeros_cover. cbn [existsb fst snd]. apply orb_false_r. Qed.

Lemma zeros_cover_nil : forall x, zeros_cover [] x = false.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) [] "h01xp;1p;2g007oj10Tg008Tj13Tg0092j12Tg00>kj21Tg00?E#0#0#0#0#0#0#3#2g00?jg018Y'1W0o"). Qed.

Lemma apply_zeros_at : forall m zs x, apply_zeros m zs x = if zeros_cover zs x then Some (Z_to_bv 8 0) else m x.
Proof. intros m [|z zs] x; reflexivity. Qed.

Lemma apply_unmaps_at : forall m us x, apply_unmaps m us x = if zeros_cover us x then None else m x.
Proof. intros m [|u us] x; reflexivity. Qed.

Definition lazy_in_maps (mo : Model) : Prop :=
  forall iv, In iv (m_vm_lazy mo) -> 0 < bv_unsigned (snd iv) ->
    exists e, In e (vm_maps (m_vmmaps mo)) /\ bv_unsigned (fst e) <= bv_unsigned (fst iv)
              /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst e) + bv_unsigned (snd e).

Lemma region_free_disjoint : forall l (lo n : word) e, region_free l lo n = true -> In e l ->
  bv_unsigned lo + bv_unsigned n <= bv_unsigned (fst e) \/ bv_unsigned (fst e) + bv_unsigned (snd e) <= bv_unsigned lo.
Proof.
  induction l as [|[b s] l IH]; intros lo n e Hf Hin; [destruct Hin|].
  cbn [region_free] in Hf. apply andb_true_iff in Hf as [H1 H2]. destruct Hin as [<-|Hin]; [|exact (IH _ _ _ H2 Hin)].
  apply negb_true_iff in H1. unfold iv_overlap in H1. cbn [fst snd].
  apply andb_false_iff in H1 as [H1|H1]; apply Z.ltb_ge in H1; lia.
Qed.

Lemma lazy_off_free : forall mo (a n : word) (x : word),
  lazy_in_maps mo -> region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a n = true ->
  bv_unsigned a mod 4096 = 0 -> bv_unsigned a <= bv_unsigned x < bv_unsigned a + bv_unsigned n ->
  page_in_ranges (page_base x) (m_vm_lazy mo) = false.
Proof.
  intros mo a n x Hlm Hf Hal Hx. destruct (page_in_ranges (page_base x) (m_vm_lazy mo)) eqn:E; [|reflexivity].
  exfalso. apply page_in_ranges_true' in E as (iv & Hin & H1 & H2). unfold page_size in H2.
  destruct (Hlm iv Hin ltac:(lia)) as (e & He & E1 & E2).
  pose proof (region_free_disjoint _ a n e Hf (in_or_app _ _ _ (or_intror He))) as D.
  pose proof (page_base_facts' x) as (P1 & P2 & P3).
  pose proof (Z.div_mod (bv_unsigned (page_base x)) 4096 ltac:(lia)) as Dp.
  pose proof (Z.div_mod (bv_unsigned a) 4096 ltac:(lia)) as Da. rewrite P3 in Dp. rewrite Hal in Da.
  assert (bv_unsigned a <= bv_unsigned (page_base x)) by nia. lia.
Qed.

Lemma iv_subtract_starts : forall (a sz : word) lo hi q,
  iv_wf (a, sz) -> In q (iv_subtract a sz lo hi) -> bv_unsigned a <= bv_unsigned (fst q).
Proof.
  intros a sz lo hi q Hwf Hin. unfold iv_wf, B, S in Hwf. cbn [fst snd] in Hwf.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  unfold iv_subtract in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - destruct (bv_unsigned a <? lo) eqn:El; [|destruct Hin]. destruct Hin as [<-|[]]. cbn [fst]. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:Er; [|destruct Hin]. apply Z.ltb_lt in Er.
    destruct Hin as [<-|[]]. cbn [fst]. rewrite unsigned_lit by lia. lia.
Qed.

Lemma ranges_from_b_subtract : forall L lo hi top, ivs_wf L ->
  ranges_from_b L top = true -> ranges_from_b (maps_subtract L lo hi) top = true.
Proof.
  induction L as [|[a sz] L IH]; intros lo hi top Hwf H; [reflexivity|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. unfold ranges_from_b in *. cbn [forallb maps_subtract fst] in *.
  apply andb_true_iff in H as [H1 H2]. rewrite forallb_app. apply andb_true_intro. split; [|exact (IH _ _ _ Hl H2)].
  apply forallb_forall. intros q Hq. apply Z.leb_le. apply Z.leb_le in H1.
  pose proof (iv_subtract_starts a sz lo hi q Ha Hq). lia.
Qed.

Lemma ranges_from_b_cons : forall (a n : word) L top, top <= bv_unsigned a ->
  ranges_from_b L top = true -> ranges_from_b ((a, n) :: L) top = true.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) [] "h01bh12H1h22H2h31Lh41ah51nh61rh73topp;1p;2p;4p;6p;3g007oj11Tg008Tj1CTg0092j1<Tg009Uj2;Tg00:5j1BTg00;2j22Tg00Fij23Tg01aoj26Tg00;\j24Tg00=3j25Tg00>kj2:Tg00GEj29Tg01bmj4ATg004Gj68Tg00:Uj3@Tg01_Kj37Tg00cGj4>Tg00bgj3?Tg00Abj3=Tg00?jR0f0R1g00ReR23=p=0g00?E#1#1#1#1#1#1#CR3#<R41;44R5#Bg00V5f3R6,23,31f2R7f1R8'6#0P0P2f6,23R9,46R:/51#0X00P0P21512#0X001:02f5R2,23R0,47R;%0;1369[1370%0:[1970P8CAE8A@441,23,46X65R3=756P1E8P4P4P2f4C>=?56R69753#0e1667#0eW2W1W7W3X54W4o"). Qed.

Lemma eager_used_sem' : forall m, ivs_wf (vm_maps (m_vmmaps m)) ->
  eager_used m = sum_count (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (vm_maps (m_vmmaps m)).
Proof.
  intros m Wm. unfold eager_used, vm_backed_maps. rewrite <- maps_subtract_all_app_cuts. exact (proj1 (live_msa _ _ Wm)).
Qed.

Lemma iv_count_le_size : forall P p, iv_count P p <= S p.
Proof. intros P p. unfold iv_count. pose proof (zcount_le_len P (B p) (Z.to_nat (S p))). pose proof (S_range p). lia. Qed.

Lemma sum_count_filter_le' : forall P f l, sum_count P (List.filter f l) <= sum_count P l.
Proof.
  intros P f l. induction l as [|q l IH]; cbn [List.filter sum_count]; [lia|].
  pose proof (zcount_nonneg P (B q) (Z.to_nat (S q))). unfold iv_count in *. destruct (f q); cbn [sum_count]; unfold iv_count; lia.
Qed.

Definition mdl_mmap_rw (mo : Model) (a n : word) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps mo)) ((a, n) :: vm_maps (m_vmmaps mo))
                 (vm_noaccess (m_vmmaps mo)) (vm_start_brk (m_vmmaps mo)) (vm_brk (m_vmmaps mo))
                 (vm_limit (m_vmmaps mo)) (vm_mmap_base (m_vmmaps mo)) (vm_init_sp (m_vmmaps mo))) mo.

Definition mdl_fixed (flags : word) (mo : Model) (addr n : word) : Model :=
  with_mmap_replacement flags addr n (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) addr n) mo).

(* the ledger after a munmap is maps_subtract over the request, for vm_maps as for
   vm_noaccess (Sys/Mm/Mmap.v mmap_fixed_destroyed_next; AS.MmapSim.munmap_model): every entry is re-cut. For a WHOLE
   entry (a, n) from which every other entry is apart, that is map_remove, except that an EMPTY entry based at the
   request's end is dropped too (maps_subtract_entry). *)
Definition zend (a n : word) (q : word * word) : bool :=
  (bv_unsigned (fst q) =? bv_unsigned a + bv_unsigned n) && (bv_unsigned (snd q) =? 0).

Lemma iv_subtract_keep : forall (b s : word) lo hi, lo <= hi ->
  (0 < bv_unsigned s /\ (bv_unsigned b + bv_unsigned s <= lo \/ hi <= bv_unsigned b))
  \/ (bv_unsigned s = 0 /\ (bv_unsigned b < lo \/ hi < bv_unsigned b)) ->
  iv_subtract b s lo hi = [(b, s)].
Proof.
  intros b s lo hi Hlh H. pose proof (u64_range b) as Rb. pose proof (u64_range s) as Rs.
  unfold iv_subtract. cbv zeta.
  assert (Hc : (bv_unsigned b + bv_unsigned s <= lo /\ bv_unsigned b < lo) \/ (hi <= bv_unsigned b /\ hi < bv_unsigned b + bv_unsigned s))
    by lia.
  destruct Hc as [[H1 H2]|[H1 H2]].
  - rewrite (proj2 (Z.ltb_lt (bv_unsigned b) lo)) by lia.
    rewrite (proj2 (Z.ltb_ge hi (bv_unsigned b + bv_unsigned s))) by lia.
    rewrite Z.min_l by lia. rewrite Z_to_bv_bv_unsigned. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned b) lo)) by lia.
    rewrite (proj2 (Z.ltb_lt hi (bv_unsigned b + bv_unsigned s))) by lia.
    rewrite Z.max_l by lia.
    replace (bv_unsigned b + bv_unsigned s - bv_unsigned b) with (bv_unsigned s) by lia.
    rewrite !Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma iv_subtract_drop : forall (b s : word) lo hi,
  lo <= bv_unsigned b -> bv_unsigned b + bv_unsigned s <= hi -> iv_subtract b s lo hi = [].
Proof.
  intros b s lo hi H1 H2. unfold iv_subtract. cbv zeta.
  rewrite (proj2 (Z.ltb_ge (bv_unsigned b) lo)) by lia.
  rewrite (proj2 (Z.ltb_ge hi (bv_unsigned b + bv_unsigned s))) by lia. reflexivity.
Qed.

Lemma maps_subtract_entry : forall l (a n : word),
  0 < bv_unsigned n ->
  (forall q, In q l -> q = (a, n)
     \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned a
     \/ bv_unsigned a + bv_unsigned n <= bv_unsigned (fst q)) ->
  maps_subtract l (bv_unsigned a) (bv_unsigned a + bv_unsigned n)
  = List.filter (fun q => negb (zend a n q)) (map_remove l a).
Proof.
  intros l a n Hn. induction l as [|[b s] l IH]; intros H; [reflexivity|].
  assert (IH' : maps_subtract l (bv_unsigned a) (bv_unsigned a + bv_unsigned n)
                = List.filter (fun q => negb (zend a n q)) (map_remove l a))
    by (apply IH; intros q Hq; apply H; right; exact Hq).
  pose proof (u64_range b) as Rb. pose proof (u64_range s) as Rs.
  unfold map_remove in *. cbn [maps_subtract List.filter fst].
  destruct (H (b, s) (or_introl eq_refl)) as [E | D].
  - injection E as Eb Es. subst b s. rewrite bv_eqb_refl. cbn [negb].
    rewrite (iv_subtract_drop a n (bv_unsigned a) (bv_unsigned a + bv_unsigned n) ltac:(lia) ltac:(lia)).
    cbn [app]. exact IH'.
  - cbn [fst snd] in D.
    destruct (bv_eqb b a) eqn:Eba.
    + apply bv_eqb_eq in Eba. subst b. cbn [negb].
      rewrite (iv_subtract_drop a s (bv_unsigned a) (bv_unsigned a + bv_unsigned n) ltac:(lia) ltac:(lia)).
      cbn [app]. exact IH'.
    + cbn [negb List.filter].
      assert (Hne : bv_unsigned b <> bv_unsigned a).
      { intros E. assert (Eb : b = a) by (rewrite <- (Z_to_bv_bv_unsigned b), E; apply Z_to_bv_bv_unsigned).
        rewrite Eb, bv_eqb_refl in Eba. discriminate Eba. }
      destruct (zend a n (b, s)) eqn:Ez; cbn [negb]; unfold zend in Ez; cbn [fst snd] in Ez.
      * apply andb_prop in Ez as [Z1 Z2]. apply Z.eqb_eq in Z1. apply Z.eqb_eq in Z2.
        rewrite (iv_subtract_drop b s (bv_unsigned a) (bv_unsigned a + bv_unsigned n) ltac:(lia) ltac:(lia)).
        cbn [app]. exact IH'.
      * assert (Hk : (0 < bv_unsigned s /\ (bv_unsigned b + bv_unsigned s <= bv_unsigned a
                                             \/ bv_unsigned a + bv_unsigned n <= bv_unsigned b))
                     \/ (bv_unsigned s = 0 /\ (bv_unsigned b < bv_unsigned a
                                               \/ bv_unsigned a + bv_unsigned n < bv_unsigned b))).
        { apply andb_false_iff in Ez. destruct Ez as [Ez|Ez]; apply Z.eqb_neq in Ez; lia. }
        rewrite (iv_subtract_keep b s (bv_unsigned a) (bv_unsigned a + bv_unsigned n) ltac:(lia) Hk).
        cbn [app]. f_equal. exact IH'.
Qed.

Definition mdl_munmap (mo : Model) (addr n : word) : Model :=
  with_mmap_destroyed addr n
    (mkVmMapsFull (vm_reserved (m_vmmaps mo))
       (maps_subtract (vm_maps (m_vmmaps mo)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
       (maps_subtract (vm_noaccess (m_vmmaps mo)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
       (vm_start_brk (m_vmmaps mo)) (vm_brk (m_vmmaps mo)) (vm_limit (m_vmmaps mo))
       (vm_mmap_base (m_vmmaps mo)) (vm_init_sp (m_vmmaps mo))) mo.

Definition flags50 : word := Z_to_bv 64 50.
Definition flags16434 : word := Z_to_bv 64 16434.

Lemma noreserve50 : mmap_noreserve_b flags50 = false.
Proof. vm_compute. reflexivity. Qed.
Lemma noreserve16434 : mmap_noreserve_b flags16434 = true.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) [] "p;2p;1p;3g00>kj22Tg025Ij11Tg00Abj30Tg00?jR0g00ReR1'2g027H#1=001do"). Qed.

Section Proj.
Variables (mo : Model) (a n : word).
Let h := m_vmmaps mo.

Lemma mdl_mmap_rw_vmmaps : m_vmmaps (mdl_mmap_rw mo a n) = mkVmMapsFull (vm_reserved h) ((a, n) :: vm_maps h)
    (vm_noaccess h) (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h).
Proof. reflexivity. Qed.
Lemma mdl_mmap_rw_lazy : m_vm_lazy (mdl_mmap_rw mo a n) = m_vm_lazy mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p;1p;2g007oj10Tg008Tj16Tg0092j12Tg009Uj21Tg00:5j15Tg01[<j14Tg00>kj23Tg00?E#0#0#0#0#0#0#6#2R0/10#5p,2mo#4'3o"). Qed.
Lemma mdl_mmap_rw_mat : m_vm_materialized (mdl_mmap_rw mo a n) = m_vm_materialized mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p;1p;2g007oj10Tg008Tj15Tg0092j12Tg00:5j11Tg02>Nj14Tg00>kj23Tg00?E#0#0#0#0#0#0#5#2#1p,2mo#4'3o"). Qed.
Lemma mdl_mmap_rw_fds : m_fds (mdl_mmap_rw mo a n) = m_fds mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p;1p;2g007oj10Tg008Tj16Tg0092j12Tg009Uj21Tg00:5j15Tg02?Nj14Tg00>kj23Tg00?E#0#0#0#0#0#0#6#2g02@B'1#5p,2mo#4'3o"). Qed.
Lemma mdl_mmap_rw_fs : m_fs (mdl_mmap_rw mo a n) = m_fs mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p;1p;2g02A:j11Tg00>kj20Tg004ep,2mo#1'0o"). Qed.
Lemma mdl_mmap_rw_halted : m_halted (mdl_mmap_rw mo a n) = m_halted mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p;1p;2g007oj10Tg008Tj15Tg0092j12Tg01RMj11Tg02Amj14Tg00>kj23Tg00?E#0#0#0#0#0#0#5#2#1p,2mo#4'3o"). Qed.

Lemma mdl_fixed_vmmaps : forall flags, m_vmmaps (mdl_fixed flags mo a n) = mmap_fixed_rw_next h a n.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p'0h01bi001bh15flagsp;1p;2p;3p;4g007oj10Tg008Tj1=Tg0092j19Tg025Ij15Tg00;2j24Tg00<9j2;Tg01XUj11Tg02Bdj32Tg02Ckj28Tg02Dej36Tg02Ecj37Tg00Abj33Tg00>kj2:Tg02F]j4<Tg00?E#0#0#0#0#0#0#=R0#9f0R1#5g00?jR2P2g02=WR3P2g01]YP1p,1aR2p,1nR41402R51404,;5p,2moR5#1?224/8536R037P0n0100000020000#1p,1h?224R033P11:30R6P6n0110000020000b0P1P5P2P4C<#1=330eW1o"). Qed.
Lemma mdl_fixed_lazy50 : m_vm_lazy (mdl_fixed flags50 mo a n) = maps_subtract (m_vm_lazy mo) (bv_unsigned a) (bv_unsigned a + bv_unsigned n).
Proof. unfold mdl_fixed, with_mmap_replacement, with_mmap_backing. rewrite noreserve50. reflexivity. Qed.
Lemma mdl_fixed_lazy16434 : m_vm_lazy (mdl_fixed flags16434 mo a n)
  = lazy_interior a n ++ maps_subtract (m_vm_lazy mo) (bv_unsigned a) (bv_unsigned a + bv_unsigned n).
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "h01bp;1p;2p;3p;6p;4g007oj10Tg008Tj1DTg0092j1:Tg009Uj24Tg00:5j1CTg00;2j23Tg00<9j2;Tg01XUj19Tg02Bdj35Tg02Ckj26Tg02Dej37Tg02Ecj38Tg01[<j11Tg02HWj2BTg00akj3ATg005Sj3=Tg00Abj32Tg00>kj2<Tg025Ij1>Tg004Gj6?Tg02F]j4@Tg00?jR0g00Reg00?E#0#0#0#0#0#0#DR1#:R2/42R2#CR3P0g01]Yf0p,1aR4p,1nR51314R61315,;6R1p,2moR7#9?545/6737R838P8n0100000020000#11B45%17?A615=2R232X001<32g027HR0#>g02ISE?P0P7P4P5C@#1=232eo"). Qed.
Lemma mdl_fixed_mat : forall flags, m_vm_materialized (mdl_fixed flags mo a n)
  = List.filter (page_outside_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n)) (m_vm_materialized mo).
Proof. intros flags. unfold mdl_fixed, with_mmap_replacement, with_mmap_backing. destruct (mmap_noreserve_b flags); reflexivity. Qed.
Lemma mdl_fixed_fds : forall flags, m_fds (mdl_fixed flags mo a n) = m_fds mo.
Proof. intros flags. unfold mdl_fixed, with_mmap_replacement, with_mmap_backing. destruct (mmap_noreserve_b flags); reflexivity. Qed.
Lemma mdl_fixed_fs : forall flags, m_fs (mdl_fixed flags mo a n) = m_fs mo.
Proof. intros flags. unfold mdl_fixed, with_mmap_replacement, with_mmap_backing. destruct (mmap_noreserve_b flags); reflexivity. Qed.
Lemma mdl_fixed_halted : forall flags, m_halted (mdl_fixed flags mo a n) = m_halted mo.
Proof. intros flags. unfold mdl_fixed, with_mmap_replacement, with_mmap_backing. destruct (mmap_noreserve_b flags); reflexivity. Qed.

Lemma mdl_munmap_vmmaps : m_vmmaps (mdl_munmap mo a n) = mkVmMapsFull (vm_reserved h)
    (maps_subtract (vm_maps h) (bv_unsigned a) (bv_unsigned a + bv_unsigned n))
    (maps_subtract (vm_noaccess h) (bv_unsigned a) (bv_unsigned a + bv_unsigned n))
    (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h).
Proof. reflexivity. Qed.
Lemma mdl_munmap_lazy : m_vm_lazy (mdl_munmap mo a n) = maps_subtract (m_vm_lazy mo) (bv_unsigned a) (bv_unsigned a + bv_unsigned n).
Proof. reflexivity. Qed.
Lemma mdl_munmap_mat : m_vm_materialized (mdl_munmap mo a n)
  = List.filter (page_outside_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n)) (m_vm_materialized mo).
Proof. reflexivity. Qed.
Lemma mdl_munmap_fds : m_fds (mdl_munmap mo a n) = m_fds mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p;1p;2g007oj10Tg008Tj16Tg0092j12Tg009Uj21Tg00:5j15Tg02?Nj14Tg00>kj23Tg00?E#0#0#0#0#0#0#6#2g02@B'1#5p,2mo#4'3o"). Qed.
Lemma mdl_munmap_fs : m_fs (mdl_munmap mo a n) = m_fs mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p;1p;2g02A:j11Tg00>kj20Tg004ep,2mo#1'0o"). Qed.
Lemma mdl_munmap_halted : m_halted (mdl_munmap mo a n) = m_halted mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Proj"] "p;1p;2g007oj10Tg008Tj15Tg0092j12Tg01RMj11Tg02Amj14Tg00>kj23Tg00?E#0#0#0#0#0#0#5#2#1p,2mo#4'3o"). Qed.
End Proj.

Lemma covered_subtract : forall l lo hi x, ivs_wf l -> lo <= hi ->
  covered (maps_subtract l lo hi) x = (covered l x && negb (in_rng lo hi x))%bool.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) [] "h01xh11Ph21Ch31Hh43Hlhh52Wlh62_Hh73_H0h81ah92hih:1lh;2lop;1p;2p;5p;3g007oj17Tg008Tj1ATg0092j1<Tg009Uj2:Tg00:5j1@Tg00_9j18Tg00Fij2=Tg01=Sj5;Tg00akj34Tg01>[j22Tg00=3j21Tg00Abj36Tg00Z>j20Tg00CbR0j29Tg01@Zj3?Tg01?[j1>Tf2R1f1R2f0R33?#>p=3g00?jR4?623p=5g00?E#7#7#7#7#7#7#A#<R5/:5#@g00V5R5f3R6#81=61f5R1f4R7P6P2P3D;A4176#8P4\5R4f6R6?417R8,23P2P3O1R9A3613R:'1X05/26565]110831063A3173'1'5^05'9'9P0%88f7R8?461R;,23A3863,19X05/28565^1410;31083/1:'5^05'910;71087A3617'1'5P3f8R7?486#8f:R8f9R6;47R1,23A3863R;,19X05/28565^1410131083A3673'1'5^05'9P0f;R0?486R1,23A3083,19X05/20565^1410131003/1;'5^0510171007A3867'1'5P3f=R6f<R8;40,23A3683R7,19X05/26565^14f>R4?468/031043/17'5^05P3P0O1W2W7P2P3O2n2001000000120000000W3W6P2P3O2n2001000000120000000b8W4W5X05X95W;W:o"). Qed.

Lemma eager_used_mmap_rw_le : forall mo a n, ivs_wf (vm_maps (m_vmmaps mo)) -> bv_unsigned a + bv_unsigned n <= 2^64 ->
  eager_used (mdl_mmap_rw mo a n) <= eager_used mo + bv_unsigned n.
Proof.
  intros mo a n Wm Han.
  assert (Wm' : ivs_wf (vm_maps (m_vmmaps (mdl_mmap_rw mo a n)))).
  { rewrite mdl_mmap_rw_vmmaps. cbn [vm_maps]. apply ivs_wf_cons; [exact Han| exact Wm]. }
  rewrite (eager_used_sem' _ Wm'), (eager_used_sem' _ Wm). rewrite mdl_mmap_rw_vmmaps, mdl_mmap_rw_lazy. cbn [vm_maps vm_noaccess sum_count].
  pose proof (iv_count_le_size (fun x => negb (covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x)) (a, n)) as Hle.
  unfold S in Hle. cbn [snd] in Hle. lia.
Qed.

Lemma eager_used_fixed50_le : forall mo a n, model_ivs_wf mo ->
  eager_used (mdl_fixed flags50 mo a n)
  <= eager_used mo + overlap_sum (vm_maps (m_vmmaps mo)) (bv_unsigned a) (bv_unsigned a + bv_unsigned n).
Proof.
  intros mo a n (Wm & Wn & Wl & _). pose proof (u64_range n) as Rn.
  remember (bv_unsigned a) as lo eqn:Elo. remember (lo + bv_unsigned n) as hi eqn:Ehi.
  assert (Hlh : lo <= hi) by lia.
  assert (Wm' : ivs_wf (vm_maps (m_vmmaps (mdl_fixed flags50 mo a n)))) by (rewrite mdl_fixed_vmmaps; exact Wm).
  rewrite (eager_used_sem' _ Wm'), (eager_used_sem' _ Wm). rewrite mdl_fixed_vmmaps, mdl_fixed_lazy50.
  unfold mmap_fixed_rw_next. cbn [vm_maps vm_noaccess]. rewrite <- Elo, <- Ehi. unfold overlap_sum.
  eapply Z.le_trans; [| apply (sum_count_or_le _ (in_rng lo hi))].
  apply sum_count_mono. intros x Hx. rewrite !covered_app in *.
  rewrite (covered_subtract _ lo hi x Wn Hlh), (covered_subtract _ lo hi x Wl Hlh) in Hx.
  destruct (covered (vm_noaccess (m_vmmaps mo)) x), (covered (m_vm_lazy mo) x), (in_rng lo hi x); cbn in *; congruence.
Qed.

Lemma eager_used_fixed16434_le : forall mo a n, model_ivs_wf mo ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned n mod page_size = 0 -> 0 < bv_unsigned n -> bv_unsigned a + bv_unsigned n <= 2^64 ->
  eager_used (mdl_fixed flags16434 mo a n) <= eager_used mo.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) [] "p'0h02Hxh11xh21bi001bh31zh41Hh52Hah63Heqh76__sat3h84__x1h94__x2h:4__x3h;1lh<1vh=3Ehih>3Eloh?3Halh@4HendhA3HlhhB3HlihC3HnlhD4HposhE2WlhF2WmhG3Wm'hH2WnhI2_HhJ7__arithhK4__ffhL6__sat0hM6__sat1hN6__sat2hO8__varmaphP5__withQ1ahR1ehS2hihT2lohU2mohV1np&0p;1p;2p;6p;4p;3p;8p;7g007oj1NTg008Tk10HTg0092k104Tg02R[j1~Tg01XUj18Tg01ZFj1=Tg00_9j19Tg01cHj1<Tg01[<j12Tg02S^j1RTg00CbR0j2STg00;2j21Tg00<9j27Tg00]Qj1qTg00aNk20;Tg00Fij2:Tg01hfj1BTg02\Sk603Tg009Uk201Tg00:5j1jTg02HWj2hTg00cGj4FTg00HZj1gTg00bgj3QTg00Abj3?Tg00>kj2[Tg00kLj2}Tg00l4j3{Tg01FRj2bTg00lXj2yTg00nZj1xTg00o8j2wTg00n;j1aTg010Bj2XTg00oYk30GTg016<j3vTg016ek20FTg00IXk10ETg00I:k20DTg00J6j4tTg00JTk10?Tg00K2k10>Tg00K]j2`Tg00POk10=Tg00Olk30<Tg00L@j4_Tg00Lkk10:Tg00]ok209Tg00MMk208Tg00Mok207Tg00N[k306Tg00O:k405Tg02Bdj3VTg02U[j4lTg004Gj6DTg01>[j2UTg005Sj3ATg00akj35Tg00Z>j24Tg00>Nj23Tg01?[j16Tg02V^j3YTg0030j6ITg00[<j2ZTg01@Zj3;Tg02W`j6kTg00=3j2KTg00m\j2mTg02Xck400Tg01YLj1eTg028Ej1dTg029@j1oTg02:5j1pTg02:lj1cTg02;gj1uTg02<`j8rTg02]_j3|Tg02QYj2sTg01F2k20@Tg00\Uk20ATg02F]k40BTg00Q]k70CTg00RAj8zTf0R1g00@JR2+0@p=Pg00V5R3g00WfR47?1p=W20A41p=Mg027HR5f2R6f1R7P1H0Bp=J%81#<p=G1:41p=LP7g00SER8g00SdR9P9g00TDR:P1g00TdK0Cp=^f3R;P8P9P9P:P6P7P1Gzp=ng00?jR8g00ReR<7?1p=]AA;67/41#6p=>1U67/:1p=H1471#6p>02AA;67/41p=i%61=?8<p=\1371#6=?8<p=0g018YR=,31p=@1371,36#6=?8<p=E1467/K1p=C1K<1p=T137=/31p=f1K=1p=Og01]Yg00?ER>#NR?#N#N#N#N#NR@$0HRA$04RB%~6P0%8;RC#=#9%<C#9%2;#9%RC'S'S11A;#P#WRCf4RD,1A#Mf6RE,1Af5RF,1A'7%q?RG%q@R@+0;RH':f8RIf7RJ;JE#B%BI':[[\C[P1%8F#=#9%8ERC#<#9%2E#9%RC'S'SP0%8JRC#<#9%2J#9%RC'S11AJ#P#WRC11AI#Mf:RK,1Af9RL,1A'7/:Hf<RMf;RN;JK#B%BM':[[\C[P1%GL#9%2K#9%8K#R'SP0%2N#9%8N#R11AN#P#WR011AM#Mf>RC,1AROf=RP,1A'7/:Hf@RQf?RR;JC#B%BQ':[[\0[P1%2P#9%8C#R%PO#WRO11AR#MfAR0,1A11AQ'7/:HfBRSP0P;P6P7P1J03201BBRT#jRU1hS0PBPBPSP0CF%gTRS5QT3?fCRV,1AP31[31RWfDRX,1ARY9?31177YP3PWfE,1A,769?311}G@%MGRW%L@%MH[RY[%LGRZg01:LR[A{G@7UW5%LH\[^5Z1bF2%LF1:42RZ%PJ#L[[fIRH,1AR@/b2%L@fKR2,1AR\#P#L\Z[P;g01:h1y4G'[PWeO1PYg00VSRY%x>,w3g01;kRW#aRG#a,X360G31X3G1X3W5v35v3g0199+0F%gY3Q%jYP3P3&0E3RYP620D3;CtP7PYCt&0?3&0>3RYP31`3?R?g019e1`3>RW&0=>#N,`3R>60<3C_,^Y&0:9R9PYP320934g00^RP>C_,^YP9P3PWg00W?P?C_,^YCnCn208Y:P1P61[8<RY20716#]dB06347H05bKbObPX83X93X:317169?37%M;1:6;[[^83^93^:3P1fLR4,1APJPLPEPMO5bJb7bLbMbNb71:;7g02=WR:%8HfHR?fGRW3V%=1R9#9X<:PVAJH?W#8RVPHP?PWP5ClED%=V#9P3PTfJRV=J2HRW#8R>#<%2WP1C>X13AJVH?RW#8RG#='U%B2,:1X33P3PT%82RZ#<R]%22R^P1C>X13R_%8VR`#=Ra'URbPTAJ42VRc#G%2cRcP1C>X13%=>;H1X33P:AV`H?R>PT%<7PcP1C>X13%84Rc#<Rd%24Re5ATRf0021X13%=ZRg'URh7H9X<:PU1hH?R:%2V11A?R9,7@Ri75@5ATPTAVc2V#<RcP7P1C>X13AVZVHRj#=Rk;HhX;UPUPBPBPHP?CF=QTSPTPc11AVRc,7\95e\9AT7P1C>X13?HkhX;UP3PFPT177cRU95d7PBPBP2PVCF=QTSRkA5e7U5ATP1C>X13?HghX33P3P;PTA5dJ7A5eJ79ATkP1C>X13?HghX33PTA5]EDPBPBPVPHCF=QTSRhA5^ED5ATP1C>RUX13P_Pa%]UP814d714e7'3%61RU#]X28R_P8PTA5dJFR\A5eJF9ATkRkP7CiP_P114\714k7'3R_AY\k7EI%\_P8PTPBPBP4P2CF=QTSRSfMR2#2?5IER_P6CifNRk#GR\?5LJ/4;Rl/01X28P114S614_6'3RmAYS_6EI%G2?5IE/46/0mP8PlPBPBPkP2CF/ZD#@RlfORm#2R_?5KI/4DRS5E1X28P1A;LJ;#69C\;RnP\PLPJP;PXPFEkEIPBPBP2P4CF/Z;#@%2k?5LJ/4;5EnP8PSfPRS#GA;NLF#6Rn7CFR;PBPBPmPkCF/ZF#@;E1X28P1A;KID#6R49C_DR2P_PKPIPDP0PEEkEI%Gm?CD4?El2P311AmRmfQR2#GA;MKERl#6R47CER_171m=;1E#@%22?CE4R43EX33P1PNPKED11Ak,7N=;NF#@%2S?CFn5E;P317MmfRRm#G/4JR;A;PNJ#6Rn'KA;P1J#@%2m?CJn3EX33P1PKPLED%@l=E_4P;P8P8A;RPLRP#6R;,K1%@PfT#2/4LRL/K;3EfU#2/4K,07]0P1A;CMIRM#6R;#TfS#2?CI;,fMRM'0PLP8P8A;0RNR0#6RR#T1K1R,f0RN'010<7]0P1A;QCKRQ#6RC#TRK%@QRQ/3KRI'0P0P8P8%TURP%@1R4/3PR_'010<<Rl]0P1%6<Rn#TRJ13<=Rm/3JRS'0P1A?8=<RkP8P=P8p-0P1g01;NRAP[n0110000020000XR8g01P_P<P1EIR[PA1mk1b4b6R2PleRlW0%6=R\#TRo13==Rp/3oRq'0PlW0n0110000020000P7O1b2W0%OCRC,3QRQ,0KP0P8P8%OURU,34R4,0P%\mRP]0P1%OnRn,3mRm,0JP2PPeRPW0%O\R\,3pRJ,0oPPW0n0110000020000P7O1b2W0n0110000020000P7O1b2W0%O;/0MPLP8P8%OR/0N10=7]0P110CIP0P8P810U_10=<R=]0P110nSP2P=eR=W010\qP=W0n0110000020000P7O1b2W010CQP0P8P810U4%\pRp]0P110nmP1PkP[PAA?8<</m1b4b6PpeW010\JPYPpeW0n0110000020000P7O1b2W0n0110000020000P7O1b2W0n0110000020101P7O1b2b0b0b0b0b0b014f7AYde7EDW0X13H0017F9P6EIP@PDEIPT%eZPg17c@Rg95]c%dZ%oZ%pZ%cZ%uZGr#<A5^cg9AThRhP1C>X13%e`Pa%<`?5@i%d`%o`%p`%c`%u`Gr#=;HbePT%<jPhP1C>X13%=>;HbeP:PEED%2WA|VH?EDPGPVPHP?P5ClED%BV1sVXED%BW1sW1EDbGbAb=bSb>bTbBW@WDXCOW?WIWEP7P1O2n2001000000121000000W4WHP7P1O2n2001000000121000000W4WFP7P1O2n2001000000121000000W4XVBWQWUo"). Qed.

Lemma eager_used_munmap_le : forall mo a n, model_ivs_wf mo ->
  eager_used (mdl_munmap mo a n)
  <= eager_used mo + overlap_sum (map_remove (vm_maps (m_vmmaps mo)) a) (bv_unsigned a) (bv_unsigned a + bv_unsigned n).
Proof.
  intros mo a n (Wm & Wn & Wl & _). pose proof (u64_range n) as Rn.
  remember (bv_unsigned a) as lo eqn:Elo. remember (lo + bv_unsigned n) as hi eqn:Ehi.
  assert (Hlh : lo <= hi) by lia.
  (* the ledger is maps_subtract over the request: what it still counts lies outside
     the request, where the cut noaccess and lazy lists cover what the old ones covered (the overlap term is slack) *)
  destruct (maps_subtract_sem (vm_maps (m_vmmaps mo)) lo hi Wm Hlh) as (Wr & Hsum & _).
  assert (Wm' : ivs_wf (vm_maps (m_vmmaps (mdl_munmap mo a n))))
    by (rewrite mdl_munmap_vmmaps; cbn [vm_maps]; rewrite <- Elo, <- Ehi; exact Wr).
  rewrite (eager_used_sem' _ Wm'), (eager_used_sem' _ Wm). rewrite mdl_munmap_vmmaps, mdl_munmap_lazy.
  cbn [vm_maps vm_noaccess]. rewrite <- Elo, <- Ehi. rewrite Hsum.
  pose proof (sum_count_nonneg (in_rng lo hi) (map_remove (vm_maps (m_vmmaps mo)) a)) as Hov. unfold overlap_sum.
  match goal with |- _ <= ?Y + ?W => apply (Z.le_trans _ Y); [| lia] end.
  apply sum_count_mono. intros x Hx. cbv beta in Hx |- *. apply andb_prop in Hx as [Hx Hout]. rewrite !covered_app in *.
  rewrite (covered_subtract _ lo hi x Wn Hlh), (covered_subtract _ lo hi x Wl Hlh) in Hx.
  destruct (covered (vm_noaccess (m_vmmaps mo)) x), (covered (m_vm_lazy mo) x), (in_rng lo hi x); cbn in *; congruence.
Qed.

Lemma MInv_cut : forall A A' mo mo' lo hi,
  MInv A mo ->
  (forall p, page_allowedb A p = true -> page_allowedb A' p = true) ->
  lo mod 4096 = 0 -> hi mod 4096 = 0 ->
  m_vm_materialized mo' = List.filter (page_outside_range lo hi) (m_vm_materialized mo) ->
  (forall p, bv_unsigned p + 4096 <= lo \/ hi <= bv_unsigned p ->
     page_in_ranges p (m_vm_lazy mo) = true -> page_in_ranges p (m_vm_lazy mo') = true) ->
  eager_used mo' + A_bytes A' <= vm_limit (m_vmmaps mo') ->
  MInv A' mo'.
Proof.
  intros A A' mo mo' lo hi [M1 M2 M3 M4 M5] Hsub Hlo Hhi Hmat Hlz Hb. constructor.
  - rewrite Hmat. apply NoDup_filter. exact M1.
  - intros p Hp. rewrite Hmat in Hp. apply filter_In in Hp as [Hp _]. exact (M2 p Hp).
  - intros p Hp. rewrite Hmat in Hp. apply filter_In in Hp as [Hp _]. exact (Hsub p (M3 p Hp)).
  - intros p Hp. rewrite Hmat in Hp. apply filter_In in Hp as [Hp Ho]. apply Hlz; [|exact (M4 p Hp)].
    apply aligned_page_out; [exact (M2 p Hp)| exact Hlo| exact Hhi|].
    unfold page_outside_range in Ho. apply negb_true_iff in Ho.
    apply andb_false_iff in Ho as [Ho|Ho]; [apply Z.leb_gt in Ho; left; lia| apply Z.ltb_ge in Ho; right; lia].
  - exact Hb.
Qed.

Lemma page_in_ranges_subtract_keep : forall l lo hi (p : word), ivs_wf l -> lo <= hi ->
  bv_unsigned p + 4096 <= lo \/ hi <= bv_unsigned p ->
  page_in_ranges p l = true -> page_in_ranges p (maps_subtract l lo hi) = true.
Proof. intros l lo hi p Wl Hlh Ho Hp. rewrite (page_in_ranges_subtract_out' p l lo hi Wl Hlh Ho). exact Hp. Qed.

Lemma HID_cut_in : forall A mo mo' lo hi (x : word), ivs_wf (m_vm_lazy mo) -> lo mod 4096 = 0 -> hi mod 4096 = 0 ->
  hi <= 2^47 ->
  m_vm_lazy mo' = maps_subtract (m_vm_lazy mo) lo hi -> lo <= bv_unsigned x < hi -> HID A mo' x = false.
Proof.
  intros A mo mo' lo hi x Wl Hlo Hhi Htop Hlz Hx. unfold HID, mkH. rewrite Hlz.
  destruct (page_of_byte_in_aligned' x lo hi Hlo Hhi Hx) as [P1 P2]. pose proof (page_base_facts' x) as (_ & P3 & _).
  rewrite (page_in_ranges_subtract_in' (page_base x) _ lo hi Wl ltac:(lia)). cbn.
  apply Z.leb_gt. lia.
Qed.

Lemma HID_cut_out : forall A mo mo' lo hi (x : word), ivs_wf (m_vm_lazy mo) -> lo mod 4096 = 0 -> hi mod 4096 = 0 -> lo <= hi ->
  m_vm_lazy mo' = maps_subtract (m_vm_lazy mo) lo hi -> (bv_unsigned x < lo \/ hi <= bv_unsigned x) ->
  mkH (m_vm_lazy mo') A x = mkH (m_vm_lazy mo) A x.
Proof.
  intros A mo mo' lo hi x Wl Hlo Hhi Hlh Hlz Hx. unfold mkH. rewrite Hlz.
  rewrite (page_in_ranges_subtract_out' (page_base x) _ lo hi Wl Hlh); [reflexivity|].
  unfold page_size. exact (page_of_byte_out_aligned' x lo hi Hlo Hhi Hx).
Qed.

Lemma noaccess_cut_out : forall l lo hi (x : word), ivs_wf l -> lo mod 4096 = 0 -> hi mod 4096 = 0 -> lo <= hi ->
  (bv_unsigned x < lo \/ hi <= bv_unsigned x) ->
  page_in_ranges (page_base x) (maps_subtract l lo hi) = page_in_ranges (page_base x) l.
Proof.
  intros l lo hi x Wl Hlo Hhi Hlh Hx. apply page_in_ranges_subtract_out'; [exact Wl| exact Hlh|].
  unfold page_size. exact (page_of_byte_out_aligned' x lo hi Hlo Hhi Hx).
Qed.

Lemma nretA_mm_mem : forall ms r zs us x,
  ms_mem (nretA ms (mkEffectU r [] zs us [] [])) x
  = if zeros_cover zs x then Some (Z_to_bv 8 0) else if zeros_cover us x then None else ms_mem ms x.
Proof. intros ms r zs us x. unfold nretA, advance_past_svc, apply_effect. cbn. rewrite apply_zeros_at, apply_unmaps_at. reflexivity. Qed.

Lemma restrict_nretA_mm : forall H H' ms r zs us,
  (forall x, zeros_cover zs x = true -> H' x = false) ->
  (forall x, zeros_cover zs x = false -> zeros_cover us x = false -> H' x = H x) ->
  restrict H' (nretA ms (mkEffectU r [] zs us [] [])) = nretA (restrict H ms) (mkEffectU r [] zs us [] []).
Proof.
  intros H H' ms r zs us Hz Hout. destruct ms.
  unfold restrict, nretA, advance_past_svc, apply_effect. cbn. f_equal.
  apply functional_extensionality. intros x. unfold mrestrict. rewrite !apply_zeros_at, !apply_unmaps_at.
  destruct (zeros_cover zs x) eqn:Ez; [rewrite (Hz x Ez); reflexivity|].
  destruct (zeros_cover us x) eqn:Eu; [destruct (H' x); reflexivity|].
  rewrite (Hout x Ez Eu). reflexivity.
Qed.

Section MmNode.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

(* forced-only port: over the filtered step, the converse covers the outcomes that are not spurious
   refusals (Lib.NodesAmmFO.node_ok_spec_fo). *)
Lemma node_ok_mm : forall ms mo x8 (I : Type) (eff : I -> SyscallEffect) (mdl : I -> Model),
  m_halted mo = None -> ms_svc_pending ms = Some x8 ->
  (forall i, syscall_spec (sys_input segs ms x8) mo (Ok (eff i) (mdl i) [])) ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o ->
     (exists i, o = Ok (eff i) (mdl i) [])
     \/ (exists e m', o = Ok e m' [] /\ m_halted m' = None
                      /\ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e)) ->
  (forall i, ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo (eff i)) ->
  (forall i, syscall_effect_accesses (eff i) = []) ->
  (forall i, m_halted (mdl i) = None) ->
  node_ok segs (mkCfg ms mo) I (fun _ => []) (fun i => mkCfg (nretA ms (eff i)) (mdl i)).
Proof. exact (node_ok_spec_fo segs). Qed.

Theorem ast_node_mm : forall A A' Pm PM (I : Type) (i0 : I) (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop)
    ms mo x8 (r : I -> word) (zs us : I -> list (word * word)) (mdl : I -> Model) T,
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall tail, tail_ok tail ->
     forall i, syscall_spec (sys_input (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) x8) mo
                 (Ok (mkEffectU (r i) [] (zs i) (us i) [] []) (mdl i) [])) ->
  (forall tail, tail_ok tail ->
     forall o, syscall_spec (sys_input (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) x8) mo o ->
     (exists i, o = Ok (mkEffectU (r i) [] (zs i) (us i) [] []) (mdl i) [])
     \/ (exists e m', o = Ok e m' [] /\ m_halted m' = None
                      /\ spurious_refusal_cfg rz_cfg
                           (sys_input (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) x8) mo e)) ->
  (forall tail, tail_ok tail ->
     forall i, ~ spurious_refusal_cfg rz_cfg
                   (sys_input (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) x8) mo
                   (mkEffectU (r i) [] (zs i) (us i) [] [])) ->
  (forall i, macct segtop A' (mdl i)) ->
  (forall i x, zeros_cover (zs i) x = true -> HID A' (mdl i) x = false) ->
  (forall i x, zeros_cover (us i) x = true -> HID A' (mdl i) x = false) ->
  (forall i x, zeros_cover (zs i) x = false -> zeros_cover (us i) x = false -> mkH (m_vm_lazy (mdl i)) A' x = mkH (m_vm_lazy mo) A x) ->
  (forall i x, HID A' (mdl i) x = true ->
     page_in_ranges (page_base x) (vm_noaccess (m_vmmaps (mdl i))) = page_in_ranges (page_base x) (vm_noaccess (m_vmmaps mo))) ->
  (forall i, K i (nretA (restrict (HID A mo) ms) (mkEffectU (r i) [] (zs i) (us i) [] []))) ->
  (forall i, KM i (mdl i)) ->
  (forall i c', AST segtop A' (K i) (KM i) c' -> rz segs c' T) ->
  rz segs (mkCfg ms mo) T.
Proof.
  intros A A' Pm PM I i0 K KM ms mo x8 r zs us mdl T Hc Hsvc Hsound Hcompl Hns Hmc' Hz Hu Hout Hna HK HKM Hk tail Htail.
  (* The node step is taken over the run's list segs ++ tail, from the state with the run's ROM *)
  set (rr := Common.PropExec.seg_rom (segs ++ tail)).
  assert (HoutH : forall i x, zeros_cover (zs i) x = false -> zeros_cover (us i) x = false -> HID A' (mdl i) x = HID A mo x).
  { intros i x E1 E2. unfold HID. rewrite (Hout i x E1 E2). reflexivity. }
  destruct Hc as (Hmc & HPm & HPMmo & HZ0). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (_ & _ & Hh & _).
  set (eff := fun i => mkEffectU (r i) [] (zs i) (us i) [] []).
  assert (Hnode : node_ok (segs ++ tail) (mkCfg (set_rom rr ms) mo) I (fun _ => [])
                    (fun i => mkCfg (nretA (set_rom rr ms) (eff i)) (mdl i))).
  { apply (node_ok_spec_fo (segs ++ tail) (set_rom rr ms) mo x8 I eff mdl Hh Hsvc (Hsound tail Htail) (Hcompl tail Htail)
             (Hns tail Htail)); [intros i; reflexivity|].
    intros i. exact (proj1 (proj2 (proj2 (Hmc' i)))). }
  assert (Hsucc : forall i, AST segtop A' (K i) (KM i) (mkCfg (nretA ms (eff i)) (mdl i))).
  { intros i. split; [exact (Hmc' i)|]. cbn [cfg_ms cfg_model]. split; [|split; [exact (HKM i)|]].
    - unfold eff. rewrite (restrict_nretA_mm (HID A mo) (HID A' (mdl i)) ms (r i) (zs i) (us i) (Hz i) (HoutH i)). exact (HK i).
    - intros x Hx Hnx. cbn [cfg_ms cfg_model] in *. unfold eff. rewrite nretA_mm_mem.
      pose proof (HID_of_mkH A' (mdl i) x Hx) as HxH.
      destruct (zeros_cover (zs i) x) eqn:Ez; [rewrite (Hz i x Ez) in HxH; discriminate HxH|].
      destruct (zeros_cover (us i) x) eqn:Eu; [rewrite (Hu i x Eu) in HxH; discriminate HxH|].
      rewrite (Hna i x HxH) in Hnx. rewrite (Hout i x Ez Eu) in Hx.
      exact (HZ0 x Hx Hnx). }
  assert (HT0 : T []) by exact (rz_nonempty segs _ T (Hk i0 _ (Hsucc i0))).
  unfold run_cfg. cbn [cfg_ms cfg_model]. fold rr.
  eapply rz_conseq.
  { apply (rz_node (segs ++ tail) (mkCfg (set_rom rr ms) mo) I (fun _ => [])
             (fun i => mkCfg (nretA (set_rom rr ms) (eff i)) (mdl i)) (fun _ => T) i0 Hnode).
    intros i. rewrite nretA_set_rom. exact (Hk i _ (Hsucc i) tail Htail). }
  intros tr. split.
  - intros [i Hi]. exact (proj1 (t_emit_nil_eq T HT0 tr) Hi).
  - intros HTtr. exists i0. exact (proj2 (t_emit_nil_eq T HT0 tr) HTtr).
Qed.

End MmNode.

Lemma vm_backing_used_le' : forall A mo, A_wf A -> MInv A mo -> vm_backing_used mo <= eager_used mo + A_bytes A.
Proof.
  intros A mo Hwf HM. rewrite vm_backing_used_split. destruct HM as [M1 M2 M3 M4 M5].
  pose proof (allowed_pages_bound A (m_vm_materialized mo) Hwf M1 M2 M3). lia.
Qed.

Lemma A_bytes_nonneg : forall A, A_wf A -> 0 <= A_bytes A.
Proof.
  induction A as [|iv A IH]; intros HA; cbn [A_bytes]; [lia|].
  inversion HA as [|? ? (H1 & _ & _) HA']; subst. pose proof (IH HA'). lia.
Qed.

Lemma noreserve34 : mmap_noreserve_b (Z_to_bv 64 34) = false.
Proof. vm_compute. reflexivity. Qed.

Definition grant_ok34 (mo : Model) (nZ : Z) (a : word) : Prop :=
  (bv_unsigned a mod page_size = 0)%Z /\ (0 < bv_unsigned a)%Z
  /\ (bv_unsigned a + nZ <= alloc_top (m_vmmaps mo))%Z
  /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a (Z_to_bv 64 nZ) = true
  /\ mmap_noreserve_backed_ok (Z_to_bv 64 34) mo nZ = true.

Section Rule1.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Theorem ast_mmap_anon_rw : forall A Pm PM (G : word -> Prop) (K : word -> machine_state -> Prop) (KM : word -> Model -> Prop) len,
  0 < len < 2^64 ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 11 = Z_to_bv 64 len
       /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 34 /\ areg ms 15 = Z_to_bv 64 0
       /\ forall a, G a -> K a (nretA ms (mkEffect a [] [(a, Z_to_bv 64 (page_round_up_Z len))]))) ->
  (forall mo, PM mo -> model_ivs_wf mo /\ lazy_in_maps mo
       /\ vm_gap_available (m_vmmaps mo) (page_round_up_Z len) = true
       /\ eager_used mo + page_round_up_Z len + A_bytes A <= vm_limit (m_vmmaps mo)
       /\ forall a, grant_ok34 mo (page_round_up_Z len) a -> G a /\ KM a (mdl_mmap_rw mo a (Z_to_bv 64 (page_round_up_Z len)))) ->
  (forall mo, PM mo -> alloc_top (m_vmmaps mo) <= 2^47) ->
  (forall ms mo, Pm ms -> PM mo ->
     place_declined_b (m_kernel mo) (m_vmmaps mo) (areg ms 10) (page_round_up_Z len) = false
     /\ exists a, RefNodes.grant_ok_na_pin (areg ms 10) mo a (page_round_up_Z len) = true) ->
  cps segs (AST segtop A Pm PM) (fun c => exists a, G a /\ AST segtop A (K a) (KM a) c).
Proof using Hwx Hsegs.
  intros A Pm PM G K KM len Hlen Hm HM HAT Hpl T [ms mo] Hc Hk.
  pose proof Hc as (Hmc & HPm & HPMmo & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  destruct (Hm _ HPm) as (Hsvc & H11 & H12 & H13 & H15 & HKa). rewrite restrict_svc in Hsvc. rewrite restrict_areg in H11, H12, H13, H15.
  destruct (HM _ HPMmo) as (Hwf & Hlim & Hgap & Hbud & HKM).
  destruct (Hpl _ _ HPm HPMmo) as (Hdecl & a0 & Hp0). rewrite restrict_areg in Hdecl, Hp0.
  set (nZ := page_round_up_Z len) in *. set (n := Z_to_bv 64 nZ) in *.
  assert (HnZ : 0 <= nZ) by (unfold nZ; pose proof (page_round_up_Z_ge_all len); lia).
  assert (HnZpos : 0 < nZ)
    by (unfold nZ; pose proof (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.page_round_up_Z_ge len); lia).
  assert (HnZal : nZ mod page_size = 0)
    by exact (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.page_round_up_Z_aligned len).
  destruct (proj1 (vm_gap_available_iff _ _) Hgap) as (ag & G1 & G2 & G3 & G4).
  pose proof (alloc_top_room (m_vmmaps mo)) as Hroom. unfold two_pow_64, stack_max_size in Hroom.
  assert (Hnsmall : nZ < 2^64) by (pose proof (u64_range ag); lia).
  assert (Hbacked : mmap_noreserve_backed_ok (Z_to_bv 64 34) mo nZ = true).
  { unfold mmap_noreserve_backed_ok. rewrite noreserve34. apply Z.leb_le.
    pose proof (vm_backing_used_le' A mo HAwf HMInv). pose proof (A_bytes_nonneg A HAwf). lia. }
  assert (Hnr : mmap_grant_refusable (Z_to_bv 64 34) mo nZ = false).
  { unfold mmap_grant_refusable. rewrite Hbacked, Hgap. reflexivity. }
  assert (HI34 : forall a, RefNodes.grant_ok_na_pin (areg ms 10) mo a nZ = true -> grant_ok34 mo nZ a).
  { intros a Ha. exact (pin_g34 (areg ms 10) mo nZ a HnZpos HnZal Ha Hbacked). }
  pose (I := {a : word | RefNodes.grant_ok_na_pin (areg ms 10) mo a nZ = true}).
  apply (ast_node_mm segs segtop A A Pm PM I (exist _ a0 Hp0) (fun i => K (proj1_sig i)) (fun i => KM (proj1_sig i))
           ms mo (Z_to_bv 64 222) (fun i => proj1_sig i) (fun i => [(proj1_sig i, n)]) (fun _ => [])
           (fun i => mdl_mmap_rw mo (proj1_sig i) n) T Hc Hsvc).
  - intros tail Htl [a Ha]. cbn [proj1_sig].
    exact (rw34_grant (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo len Hlen H11 H12 H13 H15 Hdecl a Ha Hbacked).
  - intros tail Htl o Ho.
    destruct (rw34_cases (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo len Hlen H11 H12 H13 H15 Hdecl o Ho) as [(r & Er & ->) | (a & Ha & _ & ->)].
    + right. exists (mkEffectU r [] [] [] [] []), mo. split; [reflexivity|]. split; [exact Hh|].
      exact (rw34_spurious (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo len Hlen H11 H12 H13 H15 Hdecl a0 r Hp0 Hbacked Er).
    + left. exists (exist _ a Ha). reflexivity.
  - intros tail Htl [a Ha].
    exact (rw34_grant_ns (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo len Hlen H11 H12 H13 H15 Hdecl a Ha).
  - intros [a Ha]. cbn [proj1_sig]. destruct (HI34 a Ha) as (A1 & A2 & A3 & A4 & A5).
    split; [exact HAwf|]. split; [|split; [rewrite mdl_mmap_rw_halted; exact Hh| split; [rewrite mdl_mmap_rw_lazy; exact Hr| exact Ht]]].
    apply (MInv_transport A mo _ HMInv); [reflexivity| reflexivity|].
    pose proof (u64_range a). assert (Hn : bv_unsigned n = nZ) by (unfold n; apply unsigned_lit; lia).
    pose proof (eager_used_mmap_rw_le mo a n (proj1 Hwf) ltac:(lia)) as Hle. rewrite mdl_mmap_rw_vmmaps. cbn [vm_limit]. lia.
  - intros [a Ha] x Hx. cbn [proj1_sig] in *. destruct (HI34 a Ha) as (A1 & A2 & A3 & A4 & A5).
    rewrite zeros_cover_one in Hx. apply andb_prop in Hx as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
    pose proof (u64_range a). assert (Hn : bv_unsigned n = nZ) by (unfold n; apply unsigned_lit; lia).
    unfold HID, mkH. rewrite mdl_mmap_rw_lazy, (lazy_off_free mo a n x Hlim A4 A1 ltac:(lia)). cbn [andb orb].
    apply Z.leb_gt. pose proof (HAT mo HPMmo). lia.
  - intros i x Hx. discriminate Hx.
  - intros i x _ _. reflexivity.
  - intros i x _. reflexivity.
  - intros [a Ha]. cbn [proj1_sig]. apply HKa. exact (proj1 (HKM a (HI34 a Ha))).
  - intros [a Ha]. cbn [proj1_sig]. exact (proj2 (HKM a (HI34 a Ha))).
  - intros [a Ha] c' Hc'. cbn [proj1_sig] in Hc'. apply Hk. exists a. split; [exact (proj1 (HKM a (HI34 a Ha)))| exact Hc'].
Qed.

End Rule1.

Section Rules234.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Lemma req_facts : forall mo addr len, 0 < len < 2^64 -> 0 < addr -> addr mod page_size = 0 ->
  addr + page_round_up_Z len <= alloc_top (m_vmmaps mo) ->
  bv_unsigned (Z_to_bv 64 addr) = addr /\ bv_unsigned (Z_to_bv 64 (page_round_up_Z len)) = page_round_up_Z len
  /\ 0 < page_round_up_Z len /\ page_round_up_Z len mod 4096 = 0 /\ addr + page_round_up_Z len < 2^64.
Proof.
  intros mo addr len Hlen Hpos Hal Htop.
  pose proof (alloc_top_room (m_vmmaps mo)) as Hroom. unfold two_pow_64, stack_max_size in Hroom.
  pose proof (page_round_up_Z_ge_all len). pose proof (page_round_up_Z_aligned' len) as Hnl. unfold page_size in Hnl.
  repeat split; try (apply unsigned_lit); lia.
Qed.

Theorem ast_mmap_fixed_commit : forall A Pm PM K KM addr len,
  0 < len < 2^64 -> 0 < addr -> addr mod page_size = 0 ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
       /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 50 /\ areg ms 15 = Z_to_bv 64 0
       /\ K (nretA ms (mkEffect (Z_to_bv 64 addr) [] [(Z_to_bv 64 addr, Z_to_bv 64 (page_round_up_Z len))]))) ->
  (forall mo, PM mo -> model_ivs_wf mo
       /\ addr + page_round_up_Z len <= alloc_top (m_vmmaps mo)
       /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true
       /\ map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true
       /\ eager_used mo + overlap_sum (vm_maps (m_vmmaps mo)) addr (addr + page_round_up_Z len) + A_bytes A <= vm_limit (m_vmmaps mo)
       /\ KM (mdl_fixed flags50 mo (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)))) ->
  (forall mo, PM mo -> alloc_top (m_vmmaps mo) <= 2^47) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM addr len Hlen Hpos Hal Hm HM HAT T [ms mo] Hc Hk.
  pose proof Hc as (Hmc & HPm & HPMmo & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  destruct (Hm _ HPm) as (Hsvc & H10 & H11 & H12 & H13 & H15 & HK). rewrite restrict_svc in Hsvc. rewrite restrict_areg in H10, H11, H12, H13, H15.
  destruct (HM _ HPMmo) as (Hwf & Htop & Hrf & Hmcn & Hbud & HKM).
  destruct (req_facts mo addr len Hlen Hpos Hal Htop) as (Ea & En & HnP & Hnl & Hend).
  set (nZ := page_round_up_Z len) in *. set (a := Z_to_bv 64 addr) in *. set (n := Z_to_bv 64 nZ) in *.
  pose proof Hwf as (Wm & Wn & Wl & _). unfold page_size in Hal.
  assert (Hbok : mmap_fixed_rw_budget_ok flags50 mo a n = true).
  { apply mmap_fixed_rw_budget_ok_commit_intro; [exact noreserve50| exact Hwf|]. rewrite Ea, En.
    pose proof (vm_backing_used_le' A mo HAwf HMInv). lia. }
  assert (Hlo : addr mod 4096 = 0) by exact Hal. assert (Hhi : (addr + nZ) mod 4096 = 0) by (rewrite Zplus_mod, Hlo, Hnl; reflexivity).
  assert (Fcore : mmap_flags_core flags50 = 50) by (vm_compute; reflexivity).
  assert (Fal : bv_unsigned a mod page_size = 0) by (rewrite Ea; unfold page_size; exact Hal).
  assert (Fpos : 0 < bv_unsigned a) by (rewrite Ea; exact Hpos).
  assert (Flen : 0 < len) by lia.
  assert (Ftop : bv_unsigned a + page_round_up_Z len <= alloc_top (m_vmmaps mo)) by (rewrite Ea; exact Htop).
  apply (ast_node_mm segs segtop A A Pm PM unit tt (fun _ => K) (fun _ => KM) ms mo (Z_to_bv 64 222)
           (fun _ => a) (fun _ => [(a, n)]) (fun _ => []) (fun _ => mdl_fixed flags50 mo a n) T Hc Hsvc).
  - intros tail Htl [].
    exact (fixedrw_grant_spec (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo flags50 a len Fcore H10 Fal Fpos H11 Flen H12 H13 H15 Ftop Hrf Hmcn Hbok).
  - intros tail Htl o Ho.
    destruct (fixedrw_spec_cases (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo flags50 a len Fcore H10 Fal Fpos H11 Flen H12 H13 H15 Ftop Hrf Hmcn o Ho)
      as [(e & m' & -> & Hm' & Er) | ->].
    + right. exists e, m'. split; [reflexivity|]. split; [rewrite Hm'; exact Hh|].
      exact (fixedrw_spurious (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo flags50 a len Fcore H10 Fal Fpos H11 Flen H12 H13 H15 Ftop Hrf Hmcn e Hbok Er).
    + left. exists tt. reflexivity.
  - intros tail Htl [].
    exact (fixedrw_grant_ns (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo flags50 a len Fcore H10 Fal Fpos H11 Flen H12 H13 H15 Ftop Hrf Hmcn).
  - intros []. split; [exact HAwf|]. split; [|split; [rewrite mdl_fixed_halted; exact Hh|]].
    + apply (MInv_cut A A mo _ addr (addr + nZ) HMInv (fun p H => H) Hlo Hhi); [rewrite mdl_fixed_mat, Ea, En; reflexivity| |].
      * intros p Hp Hin. rewrite mdl_fixed_lazy50, Ea, En. apply page_in_ranges_subtract_keep; [exact Wl| lia| exact Hp| exact Hin].
      * pose proof (eager_used_fixed50_le mo a n Hwf) as Hle. rewrite Ea, En in Hle.
        rewrite mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_limit]. lia.
    + split; [rewrite mdl_fixed_lazy50; apply ranges_from_b_subtract; assumption| exact Ht].
  - intros [] x Hx. rewrite zeros_cover_one, Ea, En in Hx. apply andb_prop in Hx as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
    apply (HID_cut_in A mo _ addr (addr + nZ) x Wl Hlo Hhi); [pose proof (HAT mo HPMmo); lia| rewrite mdl_fixed_lazy50, Ea, En; reflexivity| lia].
  - intros [] x Hx. discriminate Hx.
  - intros [] x Hx _. rewrite zeros_cover_one, Ea, En in Hx. apply andb_false_iff in Hx.
    apply (HID_cut_out A mo _ addr (addr + nZ) x Wl Hlo Hhi ltac:(lia)); [rewrite mdl_fixed_lazy50, Ea, En; reflexivity|].
    destruct Hx as [Hx|Hx]; [apply Z.leb_gt in Hx| apply Z.ltb_ge in Hx]; lia.
  - intros [] x Hx. rewrite mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_noaccess]. rewrite Ea, En.
    apply noaccess_cut_out; [exact Wn| exact Hlo| exact Hhi| lia|].
    destruct (Z.le_gt_cases addr (bv_unsigned x)); [|left; lia]. destruct (Z.lt_ge_cases (bv_unsigned x) (addr + nZ)); [|right; lia].
    exfalso. rewrite (HID_cut_in A mo _ addr (addr + nZ) x Wl Hlo Hhi) in Hx; [discriminate Hx| pose proof (HAT mo HPMmo); lia| |lia].
    rewrite mdl_fixed_lazy50, Ea, En. reflexivity.
  - intros []. exact HK.
  - intros []. exact HKM.
  - intros [] c' Hc'. exact (Hk c' Hc').
Qed.

Lemma page_allowedb_cons_in : forall lo hi A (p : word), lo <= bv_unsigned p -> bv_unsigned p + 4096 <= hi ->
  page_allowedb ((lo, hi) :: A) p = true.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Rules234"] "h01bh12ivh21Ah32H1h42H2h52hih62loh71pp;2p;1p;3p;4p;6g009Uj2HTg00:5j1GTg008Tj1?Tg0092j1FTg00;2j26Tg00Fij24Tg00]Qj1ATg00<9j22Tg00;\j21Tg00=3j25Tg00:Uj3>Tg00<Vj3=Tg00B<j38Tg00>Nj27Tg00>kj2DTg00GEj2;Tg01bmj49Tg004Gj6:Tg00cGj4CTg00bgj3BTg02f>j2@Tg007oj1<Tg00Abj3ETf0R0#<#<p=3g00?jR1g00ReR27E0p=0g00V5R31H33R4#Gg00?E#3#3#3R5#?R6#Ff3R71660'4f1R8,66%35#3#3#AR5'2/47P1P21667R9/25R:f5R;'1R<,50A>330R=f4R>,66R?'112?5A=330R?'1'5X14=84>R@'7#0X01P1P21520/7@#0X011D12f2R2,66R6/25R5/1>R1%0114:;[145>%0<[1;5>P0C9E:11;6R0%00f6R5/49[14;61159#0[1;;6P8C9E:g00@JR8,26/1>,5011=91298/1?'5X14R?=847'7#0eP3P3P;P>CC=B47R7984?#0e1@72#0eW4W3W7W2X53W6o"). Qed.

Lemma page_allowedb_cons_out : forall lo hi A (p : word), (bv_unsigned p + 4096 <= lo \/ hi <= bv_unsigned p) -> lo < hi ->
  page_allowedb ((lo, hi) :: A) p = page_allowedb A p.
Proof.
ltac2:(KReplay.run1 (kr_t_NodesA_mm ()) ["Rules234"] "p'0h02H1h12ivh21bi001bh32b0h42H0h54__p1h64__x1h74__x2h84__x3h91Ah:1Hh;3Hlhh<7__arithh=4__ffh>8__varmaph?5__with@2hihA2lohB1pp;2p;1p;3p;4p;7p;6p;8g009Uj2`Tg00:5j1FTg007oj1<Tg008Tj1_Tg0092j1VTg00;2j23Tg00]Qj1RTg00<9j22Tg00Fij21Tg00`6j2?Tg00\Uj25Tg00ifj2ATg00;\j20Tg00heR0j3BTg00:Uj3WTg00<Vj3UTg00=3j28Tg00B<j37Tg00HZj1STg00I:j2@Tg00J6j4QTg00JTj1PTg00K2j1OTg00K]j2=Tg00]oj2MTg00Olj3LTg00POj1KTg00Lkj1JTg0185j7ITg015Xj6NTg00MMj2HTg00>kj2DTg00Moj2GTg00Abj3;Tg00N[j3TTg00O:j4^Tg00cGj4]Tg00bgj3\Tg02f>j2ETg00>Nj2XTg00L@j4YTg00Q]j7ZTg00RAj8[Tf0R1#<#<p=6g00?jR2f3R3f2R4'8f1R5'X;;1p=4g00V5R6P5g00W?P1CYp=:P5g00SER7g00SdR8P8g00TDR9P1g00TdFZp=9P3P7P8P8P9P4P5P1G[p=>A;251p=C1`66R:#Fg00?ER;#<R<#<#6#6R=#_R>#V13>1R?%6=#6#6#RR='2/13114?'?f4R?/53f5R@13>4RA'A11@A15A@10@ARB3Bf6RC13>3RD'0P2P0f7RE13>?RF'115FEP513>C/2=RFf8RG'0RHAW661RI13>ERJ'012J=RJAU661RK'0'8X1:=7:EREPEC4P513>@RE,1G1AFGRL11FG15GF;BHRHf9RF,0JRJP2P013>G/2=RMf:RN'1RO15NMRMg00ReRPP5f;RQ,3>RR,0I12R=/0K'8X1:=7:QRSPSC4P513>F/2=RF/1QRTp-0RUg00VSRV#S%FVP61@64P51@63CQ%P6%O6RV1=6;RW1M6=5L6RX%K;,=6R;':,9V%J8RYPV1=6<R</:W,9VPYPVPVP7P8P8P91:X<,9V1:;W,9VFIPYPVP7P8P8P9P@ENC>C>C>1HV9P1P41D2P1G14=;2Pdg00Wf=T65C^b=b>b?X66X76X86W5121=/141145124=/1311?4'?PC[[[^66^76^86^5UP1f<RU,3>R>,0I12>=/0K'8X1:=7:U9;2Pf=f>PRP5P@PNO7b<PPPPPSPSC4eW0P1O115QFRF1D2SRQPPg018YRNPSPSC4eW0P1O1n200210000000021100011000b3b2W4P1O115EGPLPHPJP2P0POPMPNP5PSPSC4P5PQPNPPPSPSC4eX0TP1O1PQPNPNPSPSC4eX0FP1O1n200210000000021100011000b3b2W4P1O1n200210000000021100011000b3b2PBg00@JRB,2A/0?10ID12DB/0K'8X1:RK=7:3RBPBC4eP6P6P@P?C]=\:3R?97:K/CBe1E?41E34'CeW;W:WBW9X@6XA6o"). Qed.

Theorem ast_mmap_fixed_remap : forall A Pm PM K KM addr len,
  0 < len < 2^64 -> 0 < addr -> addr mod page_size = 0 -> segtop <= addr ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
       /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 16434 /\ areg ms 15 = Z_to_bv 64 0
       /\ K (nretA ms (mkEffect (Z_to_bv 64 addr) [] [(Z_to_bv 64 addr, Z_to_bv 64 (page_round_up_Z len))]))) ->
  (forall mo, PM mo -> model_ivs_wf mo
       /\ addr + page_round_up_Z len <= alloc_top (m_vmmaps mo)
       /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true
       /\ map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true
       /\ eager_used mo + page_round_up_Z len + A_bytes A <= vm_limit (m_vmmaps mo)
       /\ KM (mdl_fixed flags16434 mo (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)))) ->
  (forall mo, PM mo -> alloc_top (m_vmmaps mo) <= 2^47) ->
  cps segs (AST segtop A Pm PM) (AST segtop ((addr, addr + page_round_up_Z len) :: A) K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM addr len Hlen Hpos Hal Hseg Hm HM HAT T [ms mo] Hc Hk.
  pose proof Hc as (Hmc & HPm & HPMmo & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  destruct (Hm _ HPm) as (Hsvc & H10 & H11 & H12 & H13 & H15 & HK). rewrite restrict_svc in Hsvc. rewrite restrict_areg in H10, H11, H12, H13, H15.
  destruct (HM _ HPMmo) as (Hwf & Htop & Hrf & Hmcn & Hbud & HKM).
  destruct (req_facts mo addr len Hlen Hpos Hal Htop) as (Ea & En & HnP & Hnl & Hend).
  set (nZ := page_round_up_Z len) in *. set (a := Z_to_bv 64 addr) in *. set (n := Z_to_bv 64 nZ) in *.
  set (A' := (addr, addr + nZ) :: A) in *.
  pose proof Hwf as (Wm & Wn & Wl & _). unfold page_size in Hal.
  assert (Hlo : addr mod 4096 = 0) by exact Hal. assert (Hhi : (addr + nZ) mod 4096 = 0) by (rewrite Zplus_mod, Hlo, Hnl; reflexivity).
  assert (Fal : bv_unsigned a mod page_size = 0) by (rewrite Ea; unfold page_size; exact Hal).
  assert (Fnl : bv_unsigned n mod page_size = 0) by (rewrite En; unfold page_size; exact Hnl).
  assert (FnP : 0 < bv_unsigned n) by (rewrite En; exact HnP).
  assert (Fend : bv_unsigned a + bv_unsigned n <= 2^64) by (rewrite Ea, En; lia).
  (* noreserve: the remap charges no backing, so the budget only needs the current backing to fit *)
  assert (Hbok : mmap_fixed_rw_budget_ok flags16434 mo a n = true).
  { apply mmap_fixed_rw_budget_ok_recommit_intro; [exact noreserve16434| exact Hwf| exact Fal| exact Fnl| exact FnP| exact Fend|].
    pose proof (vm_backing_used_le' A mo HAwf HMInv). lia. }
  assert (Fcore : mmap_flags_core flags16434 = 50) by (vm_compute; reflexivity).
  assert (Fpos : 0 < bv_unsigned a) by (rewrite Ea; exact Hpos).
  assert (Flen : 0 < len) by lia.
  assert (Ftop : bv_unsigned a + page_round_up_Z len <= alloc_top (m_vmmaps mo)) by (rewrite Ea; exact Htop).
  (* the remapped range becomes one lazy interval *)
  assert (Hlz : m_vm_lazy (mdl_fixed flags16434 mo a n) = (a, n) :: maps_subtract (m_vm_lazy mo) addr (addr + nZ)).
  { rewrite mdl_fixed_lazy16434, (lazy_interior_aligned a n Fal Fnl FnP Fend), Ea, En. reflexivity. }
  (* the new range is allowed in A', so its bytes are never hidden *)
  assert (HID_in : forall x, addr <= bv_unsigned x < addr + nZ -> HID A' (mdl_fixed flags16434 mo a n) x = false).
  { intros x Hx. unfold HID, mkH. destruct (page_of_byte_in_aligned' x addr (addr + nZ) Hlo Hhi Hx) as [P1 P2].
    unfold A'. rewrite (page_allowedb_cons_in addr (addr + nZ) A (page_base x) P1 P2).
    rewrite andb_false_r. cbn [orb]. apply Z.leb_gt. pose proof (HAT mo HPMmo). lia. }
  apply (ast_node_mm segs segtop A A' Pm PM unit tt (fun _ => K) (fun _ => KM) ms mo (Z_to_bv 64 222)
           (fun _ => a) (fun _ => [(a, n)]) (fun _ => []) (fun _ => mdl_fixed flags16434 mo a n) T Hc Hsvc).
  - intros tail Htl [].
    exact (fixedrw_grant_spec (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo flags16434 a len Fcore H10 Fal Fpos H11 Flen H12 H13 H15 Ftop Hrf Hmcn Hbok).
  - intros tail Htl o Ho.
    destruct (fixedrw_spec_cases (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo flags16434 a len Fcore H10 Fal Fpos H11 Flen H12 H13 H15 Ftop Hrf Hmcn o Ho)
      as [(e & m' & -> & Hm' & Er) | ->].
    + right. exists e, m'. split; [reflexivity|]. split; [rewrite Hm'; exact Hh|].
      exact (fixedrw_spurious (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo flags16434 a len Fcore H10 Fal Fpos H11 Flen H12 H13 H15 Ftop Hrf Hmcn e Hbok Er).
    + left. exists tt. reflexivity.
  - intros tail Htl [].
    exact (fixedrw_grant_ns (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo flags16434 a len Fcore H10 Fal Fpos H11 Flen H12 H13 H15 Ftop Hrf Hmcn).
  - intros []. split; [|split; [|split; [rewrite mdl_fixed_halted; exact Hh|]]].
    + unfold A', A_wf. constructor; [|exact HAwf]. cbn [fst snd]. unfold page_size. split; [lia|]. split; assumption.
    + apply (MInv_cut A A' mo _ addr (addr + nZ) HMInv).
      * intros p Hp. unfold A', page_allowedb in Hp |- *. cbn [existsb]. rewrite Hp. apply orb_true_r.
      * exact Hlo.
      * exact Hhi.
      * rewrite mdl_fixed_mat, Ea, En. reflexivity.
      * intros p Hp Hin. rewrite Hlz.
        rewrite (page_in_ranges_cons_out' p a n);
          [apply page_in_ranges_subtract_keep; [exact Wl| lia| exact Hp| exact Hin]| rewrite Ea, En; unfold page_size; exact Hp].
      * pose proof (eager_used_fixed16434_le mo a n Hwf Fal Fnl FnP Fend) as Hle.
        rewrite mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_limit]. unfold A'. cbn [A_bytes fst snd]. lia.
    + split; [| exact Ht]. rewrite Hlz. apply ranges_from_b_cons; [rewrite Ea; exact Hseg|].
      apply ranges_from_b_subtract; assumption.
  - intros [] x Hx. rewrite zeros_cover_one, Ea, En in Hx. apply andb_prop in Hx as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
    apply HID_in. lia.
  - intros [] x Hx. discriminate Hx.
  - intros [] x Hx _. rewrite zeros_cover_one, Ea, En in Hx. apply andb_false_iff in Hx.
    assert (Hxo : bv_unsigned x < addr \/ addr + nZ <= bv_unsigned x)
      by (destruct Hx as [Hx|Hx]; [apply Z.leb_gt in Hx| apply Z.ltb_ge in Hx]; lia).
    pose proof (page_of_byte_out_aligned' x addr (addr + nZ) Hlo Hhi Hxo) as Hpo.
    unfold mkH. rewrite Hlz. unfold A'.
    rewrite (page_allowedb_cons_out addr (addr + nZ) A (page_base x) Hpo ltac:(lia)).
    rewrite (page_in_ranges_cons_out' (page_base x) a n); [| rewrite Ea, En; unfold page_size; exact Hpo].
    rewrite (page_in_ranges_subtract_out' (page_base x) _ addr (addr + nZ) Wl ltac:(lia)); [reflexivity|].
    unfold page_size. exact Hpo.
  - intros [] x Hx. rewrite mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_noaccess]. rewrite Ea, En.
    apply noaccess_cut_out; [exact Wn| exact Hlo| exact Hhi| lia|].
    destruct (Z.le_gt_cases addr (bv_unsigned x)); [|left; lia]. destruct (Z.lt_ge_cases (bv_unsigned x) (addr + nZ)); [|right; lia].
    exfalso. rewrite (HID_in x) in Hx; [discriminate Hx| lia].
  - intros []. exact HK.
  - intros []. exact HKM.
  - intros [] c' Hc'. exact (Hk c' Hc').
Qed.

Theorem ast_munmap : forall A Pm PM K KM addr len,
  0 < len < 2^64 -> 0 <= addr -> addr mod page_size = 0 -> addr + page_round_up_Z len <= TASK_SIZE ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 215) /\ areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
       /\ K (nretA ms (mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 addr, Z_to_bv 64 (page_round_up_Z len))] [] []))) ->
  (forall mo, PM mo -> model_ivs_wf mo
       /\ map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)) = true
       /\ eager_used mo + overlap_sum (map_remove (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr)) addr (addr + page_round_up_Z len)
            + A_bytes A <= vm_limit (m_vmmaps mo)
       /\ KM (mdl_munmap mo (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z len)))) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM addr len Hlen Hpos Hal Htask Hm HM T [ms mo] Hc Hk.
  pose proof Hc as (Hmc & HPm & HPMmo & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  destruct (Hm _ HPm) as (Hsvc & H10 & H11 & HK). rewrite restrict_svc in Hsvc. rewrite restrict_areg in H10, H11.
  destruct (HM _ HPMmo) as (Hwf & Hhas & Hbud & HKM).
  pose proof (page_round_up_Z_ge_all len). pose proof (page_round_up_Z_aligned' len) as Hnl. unfold page_size in Hnl, Hal. unfold TASK_SIZE in Htask.
  set (nZ := page_round_up_Z len) in *. set (a := Z_to_bv 64 addr) in *. set (n := Z_to_bv 64 nZ) in *.
  assert (Ea : bv_unsigned a = addr) by (apply unsigned_lit; lia). assert (En : bv_unsigned n = nZ) by (apply unsigned_lit; lia).
  pose proof Hwf as (Wm & Wn & Wl & _).
  assert (Hlo : addr mod 4096 = 0) by exact Hal. assert (Hhi : (addr + nZ) mod 4096 = 0) by (rewrite Zplus_mod, Hlo, Hnl; reflexivity).
  (* munmap has two answers now (the unmap; an injected errno that leaves the model as it
     was): the unmap is the node's one successor, the errno answer a spurious refusal at the filtered step *)
  assert (Emdl : MmapSim.munmap_model a n mo = mdl_munmap mo a n) by reflexivity.
  assert (Hchar : forall (sg : list Segment) (r0 : word -> option byte) o,
                    syscall_spec (sys_input sg (set_rom r0 ms) (Z_to_bv 64 215)) mo o ->
                    o = Ok (mkEffectU (Z_to_bv 64 0) [] [] [(a, n)] [] []) (mdl_munmap mo a n) []
                    \/ exists e, In e munmap_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) mo []).
  { intros sg r0 o Ho. rewrite <- Emdl. apply (munmap_char_fo sg (set_rom r0 ms) mo a len o H10 H11 Hlen);
      [rewrite Ea; unfold page_size; exact Hlo| rewrite Ea; unfold TASK_SIZE; lia| exact Hhas| exact Ho]. }
  assert (Hgrant : forall (sg : list Segment) (r0 : word -> option byte),
                     syscall_spec (sys_input sg (set_rom r0 ms) (Z_to_bv 64 215)) mo
                     (Ok (mkEffectU (Z_to_bv 64 0) [] [] [(a, n)] [] []) (mdl_munmap mo a n) [])).
  { intros sg r0. rewrite <- Emdl. apply (munmap_grant_fo sg (set_rom r0 ms) mo a len H10 H11 Hlen);
      [rewrite Ea; unfold page_size; exact Hlo| rewrite Ea; unfold TASK_SIZE; lia| exact Hhas]. }
  assert (Hspur : forall (sg : list Segment) (r0 : word -> option byte) e, In e munmap_errnos ->
                    spurious_refusal_cfg rz_cfg (sys_input sg (set_rom r0 ms) (Z_to_bv 64 215)) mo
                      (mkEffect (errno_ret e) [] [])).
  { intros sg r0 e. apply (munmap_errno_spurious_fo sg (set_rom r0 ms) mo a len e H10 H11 Hlen);
      [rewrite Ea; unfold page_size; exact Hlo| rewrite Ea; unfold TASK_SIZE; lia| exact Hhas]. }
  apply (ast_node_mm segs segtop A A Pm PM unit tt (fun _ => K) (fun _ => KM) ms mo (Z_to_bv 64 215)
           (fun _ => Z_to_bv 64 0) (fun _ => []) (fun _ => [(a, n)]) (fun _ => mdl_munmap mo a n) T Hc Hsvc).
  - intros tail Htl []. exact (Hgrant _ _).
  - intros tail Htl o Ho. destruct (Hchar _ _ o Ho) as [-> | (e & HIn & ->)].
    + left. exists tt. reflexivity.
    + right. exists (mkEffect (errno_ret e) [] []), mo. split; [reflexivity|]. split; [exact Hh| exact (Hspur _ _ e HIn)].
  - intros tail Htl [].
    exact (munmap_grant_ns_fo (segs ++ tail) (set_rom (Common.PropExec.seg_rom (segs ++ tail)) ms) mo a n).
  - intros []. split; [exact HAwf|]. split; [|split; [rewrite mdl_munmap_halted; exact Hh|]].
    + apply (MInv_cut A A mo _ addr (addr + nZ) HMInv (fun p H => H) Hlo Hhi); [rewrite mdl_munmap_mat, Ea, En; reflexivity| |].
      * intros p Hp Hin. rewrite mdl_munmap_lazy, Ea, En. apply page_in_ranges_subtract_keep; [exact Wl| lia| exact Hp| exact Hin].
      * pose proof (eager_used_munmap_le mo a n Hwf) as Hle. rewrite Ea, En in Hle.
        rewrite mdl_munmap_vmmaps. cbn [vm_limit]. lia.
    + split; [rewrite mdl_munmap_lazy; apply ranges_from_b_subtract; assumption| exact Ht].
  - intros [] x Hx. discriminate Hx.
  - intros [] x Hx. rewrite zeros_cover_one, Ea, En in Hx. apply andb_prop in Hx as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
    apply (HID_cut_in A mo _ addr (addr + nZ) x Wl Hlo Hhi); [unfold TASK_SIZE in *; lia| rewrite mdl_munmap_lazy, Ea, En; reflexivity| lia].
  - intros [] x _ Hx. rewrite zeros_cover_one, Ea, En in Hx. apply andb_false_iff in Hx.
    apply (HID_cut_out A mo _ addr (addr + nZ) x Wl Hlo Hhi ltac:(lia)); [rewrite mdl_munmap_lazy, Ea, En; reflexivity|].
    destruct Hx as [Hx|Hx]; [apply Z.leb_gt in Hx| apply Z.ltb_ge in Hx]; lia.
  - intros [] x Hx. rewrite mdl_munmap_vmmaps. cbn [vm_noaccess]. rewrite Ea, En.
    apply noaccess_cut_out; [exact Wn| exact Hlo| exact Hhi| lia|].
    destruct (Z.le_gt_cases addr (bv_unsigned x)); [|left; lia]. destruct (Z.lt_ge_cases (bv_unsigned x) (addr + nZ)); [|right; lia].
    exfalso. rewrite (HID_cut_in A mo _ addr (addr + nZ) x Wl Hlo Hhi) in Hx; [discriminate Hx| unfold TASK_SIZE in *; lia| |lia].
    rewrite mdl_munmap_lazy, Ea, En. reflexivity.
  - intros []. exact HK.
  - intros []. exact HKM.
  - intros [] c' Hc'. exact (Hk c' Hc').
Qed.

End Rules234.

Lemma model_ivs_wf_mmap_rw : forall mo a n, model_ivs_wf mo -> bv_unsigned a + bv_unsigned n <= 2^64 ->
  model_ivs_wf (mdl_mmap_rw mo a n).
Proof.
  intros mo a n Hwf Han. pose proof Hwf as (Wm & Wn & _). unfold mdl_mmap_rw.
  apply model_ivs_wf_with_vmmaps; [exact Hwf| | exact Wn| reflexivity]. cbn [vm_maps]. apply ivs_wf_cons; [exact Han| exact Wm].
Qed.

Lemma model_ivs_wf_fixed : forall flags mo a n, model_ivs_wf mo -> bv_unsigned a + bv_unsigned n <= 2^64 ->
  model_ivs_wf (mdl_fixed flags mo a n).
Proof.
  intros flags mo a n Hwf Han. pose proof Hwf as (Wm & Wn & _). unfold mdl_fixed.
  apply model_ivs_wf_with_mmap_replacement; [exact Han|].
  apply model_ivs_wf_with_vmmaps; [exact Hwf| exact Wm| | reflexivity]. unfold mmap_fixed_rw_next. cbn [vm_noaccess].
  apply maps_subtract_wf; [exact Wn| pose proof (u64_range n); lia].
Qed.

Lemma model_ivs_wf_munmap : forall mo a n, model_ivs_wf mo -> model_ivs_wf (mdl_munmap mo a n).
Proof.
  intros mo a n Hwf. pose proof Hwf as (Wm & Wn & _). unfold mdl_munmap, with_mmap_destroyed.
  apply model_ivs_wf_vm_forget_range; [pose proof (u64_range n); lia|].
  apply model_ivs_wf_with_vmmaps; [exact Hwf| cbn [vm_maps]; apply maps_subtract_wf; [exact Wm| pose proof (u64_range n); lia]| | reflexivity].
  cbn [vm_noaccess].
  apply maps_subtract_wf; [exact Wn| pose proof (u64_range n); lia].
Qed.

Lemma iv_subtract_pieces' : forall (a sz : word) lo hi q,
  iv_wf (a, sz) -> In q (iv_subtract a sz lo hi) ->
  bv_unsigned a <= bv_unsigned (fst q) /\ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned a + bv_unsigned sz
  /\ (bv_unsigned (fst q) + bv_unsigned (snd q) <= lo \/ hi <= bv_unsigned (fst q)).
Proof.
  intros a sz lo hi q Hwf Hin. unfold iv_wf, B, S in Hwf. cbn [fst snd] in Hwf.
  pose proof (u64_range a) as Ra. pose proof (u64_range sz) as Rs.
  unfold iv_subtract in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - destruct (bv_unsigned a <? lo) eqn:El; [|destruct Hin]. apply Z.ltb_lt in El.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite unsigned_lit by lia. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:Er; [|destruct Hin]. apply Z.ltb_lt in Er.
    destruct Hin as [<-|[]]. cbn [fst snd]. rewrite !unsigned_lit by lia. lia.
Qed.

Lemma maps_subtract_pieces' : forall l lo hi q, ivs_wf l -> In q (maps_subtract l lo hi) ->
  exists r, In r l /\ bv_unsigned (fst r) <= bv_unsigned (fst q)
            /\ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst r) + bv_unsigned (snd r)
            /\ (bv_unsigned (fst q) + bv_unsigned (snd q) <= lo \/ hi <= bv_unsigned (fst q)).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi q Hwf Hin; [destruct Hin|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. cbn [maps_subtract] in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - exists (a, sz). split; [left; reflexivity|]. cbn [fst snd]. exact (iv_subtract_pieces' a sz lo hi q Ha Hin).
  - destruct (IH lo hi q Hl Hin) as (r & Hr & H). exists r. split; [right; exact Hr| exact H].
Qed.

Lemma lazy_in_maps_mmap_rw : forall mo a n, lazy_in_maps mo -> lazy_in_maps (mdl_mmap_rw mo a n).
Proof.
  intros mo a n H iv Hin Hpos. rewrite mdl_mmap_rw_lazy in Hin. destruct (H iv Hin Hpos) as (e & He & E1 & E2).
  exists e. rewrite mdl_mmap_rw_vmmaps. cbn [vm_maps]. split; [right; exact He| split; assumption].
Qed.

Lemma lazy_in_maps_fixed50 : forall mo a n, model_ivs_wf mo -> lazy_in_maps mo -> lazy_in_maps (mdl_fixed flags50 mo a n).
Proof.
  intros mo a n (_ & _ & Wl & _) H iv Hin Hpos. rewrite mdl_fixed_lazy50 in Hin.
  destruct (maps_subtract_pieces' _ _ _ iv Wl Hin) as (r & Hr & P1 & P2 & _).
  destruct (H r Hr ltac:(lia)) as (e & He & E1 & E2). exists e. rewrite mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_maps].
  split; [exact He| lia].
Qed.

