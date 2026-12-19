(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: brk_grants_grow states the grant as brk_page_range of the page-rounded breaks, brk_grow_ok_grow, brk_grow_ok_aligned_grow and growable charge the page-rounded growth (brk_grow_bytes), and the whole-run lemmas (alloc_omni_run, alloc_obs_iff, alloc_no_error_run and the two equivalence lemmas) read the launch's run_segments and the initial state built from the whole ProcInput, the mmap base and the vDSO run state, as LPS 727298f3's theories/Common/AllocSim.v has them; the case comments are written out. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/AS/AllocSim.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 11 of its 913 lines of code are new or changed and 327 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run OmniRun.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Mm.Mmap.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import SimInv ExitSim PropExec CatSim CatExec WallSim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_c_AllocSim () := "I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula07I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z3subK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof03C4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_Z".
Ltac2 kr_t_AllocSim () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsKrespectful_per_obligation_1C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalC47Corelib7Classes9MorphismsGrewrite_relation_eq_domC47Corelib7Classes9MorphismsCeq_rewrite_relationC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8nil_consC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC45stdpp9bitvector;definitions7bv_wrapI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec9u64_rangeI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z9mod_smallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec=bv_wrap64_modC45stdpp9bitvector;definitions6bv_addC45stdpp9bitvector;definitions?bv_add_unsignedC56Stdlib6ZArith6BinInt1Z2leK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z7add_0_rI47Corelib7Numbers7BinNums1N00C45stdpp9bitvector;definitions6bv_subC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega7EnvRing5PExpr04C46Stdlib6ZArith4ZdivBZminus_mod_idemp_lC45stdpp9bitvector;definitions?bv_sub_unsignedK46Stdlib9micromega=RingMicromega3Op201C47Corelib4Init5Logic3notK45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase;nat_to_wordC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega;ZifyClasses;rew_iff_revC35stdpp7tactics<f_equal_helpC46Stdlib6ZArith4ZdivAZplus_mod_idemp_rC46Stdlib6ZArith4ZdivAZplus_mod_idemp_lC45stdpp9bitvector;definitions@Z_to_bv_unsignedC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2I47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z8inj_succK47Corelib4Init5Logic4True01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics?LinuxProcessSem3Run;apply_zerosc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim4zmemC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3ltbC47Corelib4Init9Datatypes4andbK47Corelib4Init9Datatypes6option01C47Corelib4Init9Datatypes3orbC46Stdlib4Bool4Bool;orb_false_rC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC46Stdlib5Lists4List7existsbC46Stdlib5LogicHFunctionalExtensionalityIfunctional_extensionalityK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z6leb_gtC56Stdlib6ZArith6BinInt1Z6ltb_geK47Corelib7Numbers7BinNums8positive01C46Stdlib4Bool4Bool<andb_false_rc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim8zmem_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec7rdn_extK46Stdlib9micromega5Tauto8GFormula06I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec3rdnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec7seg_romC56Stdlib6ZArith6BinInt1Z6ltb_ltC47Corelib4Init5Logic5proj2C56Stdlib6ZArith6BinInt1Z6leb_leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS7CatExec6wbytesC47Corelib4Init9Datatypes6lengthc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim<word_add_0_rC47Corelib4Init5Logic6eq_symC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim>word_add_nat_SC47Corelib4Init9Datatypes8list_indC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsI4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedC4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS6CatSim7fd1chanC4ELinuxProcessSemantics?LinuxProcessSem5State;with_vmmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@forget_vm_rangesC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_forget_rangeC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fdC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State=maps_subtractC4ELinuxProcessSemantics?LinuxProcessSem5StateBpage_outside_rangeC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedC46Stdlib5Lists4List6filterK4ELinuxProcessSemantics?LinuxProcessSem5State7VmState01C4ELinuxProcessSemantics?LinuxProcessSem5State4m_ioC4ELinuxProcessSemantics?LinuxProcessSem5State6m_fsysC4ELinuxProcessSemantics?LinuxProcessSem5State6m_procC4ELinuxProcessSemantics?LinuxProcessSem5State5m_limC4ELinuxProcessSemantics?LinuxProcessSem5State6m_timeK4ELinuxProcessSemantics?LinuxProcessSem5State5Model01C4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupK4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec7fp_regsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec6fp_csrK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state01K4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01C4ELinuxProcessSemantics?LinuxProcessSem5State7eff_retC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_regsC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8ms_fregsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics9ms_pc_valC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_resvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_fcsrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_copiesC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_writesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec6regupdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec6v_addiC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec4mkstC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec6b_npc4C47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec:bv_eqb_neqC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_effectC4ELinuxProcessSemantics?LinuxProcessSem3Run@advance_past_svcC45stdpp9bitvector;definitions4BvWfI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00I47Corelib4Init5Logic5False00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_gprI4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome00C5ELinuxProcessSemantics?LinuxProcessSem3Sys8Dispatch:lookup_armC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputC5ELinuxProcessSemantics?LinuxProcessSem3Sys8Dispatch7sa_specC4ELinuxProcessSemantics?LinuxProcessSem5Monad9unmodeledC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap8brk_specC47Corelib4Init5Logic3iffC47Corelib7Classes?RelationClasses;reflexivityC4ELinuxProcessSemantics?LinuxProcessSem5State8in_sysnoc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimEin_sysno_sys_input214C4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specI4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I5ELinuxProcessSemantics?LinuxProcessSem3Sys8Dispatch7SpecArm00C5ELinuxProcessSemantics?LinuxProcessSem3Sys<SyscallTable:spec_tableC47Corelib7Classes?RelationClasses=iff_ReflexiveC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap:brk_unmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap>brk_model_nextc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimCfd1chan_with_vmmapsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimHfd1chan_forget_vm_rangesc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim9brk_modelC7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap9check_brkK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result01C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap8brk_r_okc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimAbrk_resolution_okC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude:listNN_eqbC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude=listNN_eqb_eqC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap9brk_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap>brk_page_rangeC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap=with_brk_nextK47Corelib4Init5Logic3and01I6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result00K6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result02I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I47Corelib4Init9Datatypes:comparison00I4ELinuxProcessSemantics?LinuxProcessSem5State7VmState00K47Corelib4Init9Datatypes:comparison01K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim@syscall_spec_brkC47Corelib4Init5Logic5proj1C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4MmapEcheck_brk_complete_okc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim@check_brk_ok_invC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimBcheck_brk_ok_introC7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4MmapBcheck_brk_sound_okK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim:brk_ok_iffK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome02C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4MmapLcheck_brk_complete_unmodeledK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result03I47Corelib4Init5Logic2ex00C5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap7min_brkC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;brk_grow_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec;bv_eqb_reflC46Stdlib4Bool4Bool:orb_true_rC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC4ELinuxProcessSemantics?LinuxProcessSem5State;region_freeC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap=brk_budget_okC56Stdlib6ZArith6BinInt1Z:ltb_irreflC46Stdlib4Bool4Bool;andb_true_lc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim<brk_ok_introK47Corelib4Init5Logic2ex01C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC47Corelib4Init9Datatypes4negbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap:brk_grantsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim?brk_unmaps_keepC7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4MmapDpage_round_up_Z_monoc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim8vm_modelC4ELinuxProcessSemantics?LinuxProcessSem5State>vm_backed_mapsC4ELinuxProcessSemantics?LinuxProcessSem5State:live_bytesC4ELinuxProcessSemantics?LinuxProcessSem5State7mkModelC4ELinuxProcessSemantics?LinuxProcessSem5StateAmaps_subtract_allC56Stdlib6ZArith6BinInt1Z3mulC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_backed_bytesC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_backing_usedC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim;brk_grow_okK4ELinuxProcessSemantics?LinuxProcessSem5State;InputStream01K4ELinuxProcessSemantics?LinuxProcessSem5State7FdState01K4ELinuxProcessSemantics?LinuxProcessSem5State7IoState01K4ELinuxProcessSemantics?LinuxProcessSem5State7FsState01K4ELinuxProcessSemantics?LinuxProcessSem5State8LimState01K4ELinuxProcessSemantics?LinuxProcessSem5State9TimeState01C4ELinuxProcessSemantics?LinuxProcessSem5State9vmst_mapsK4ELinuxProcessSemantics?LinuxProcessSem5State5Creds01K4ELinuxProcessSemantics?LinuxProcessSem5State9ProcState01C4ELinuxProcessSemantics?LinuxProcessSem5State;overflow_idC4ELinuxProcessSemantics?LinuxProcessSem5State:net_silentC4ELinuxProcessSemantics?LinuxProcessSem5State>default_nofileC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z9div_smallC56Stdlib6ZArith6BinInt1Z7div_addK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega5Tauto8GFormula03c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimDround8_le_page_roundC56Stdlib6ZArith6BinInt1Z<eq_decidableK46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02C46Stdlib4Bool4Bool=andb_true_iffC4ELinuxProcessSemantics?LinuxProcessSem5State:iv_overlapC46Stdlib4Bool4Bool=negb_true_iffC46Stdlib4Bool4Bool>andb_false_iffK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimFpage_round_up_Z_boundsC45stdpp9bitvector;definitionsCZ_to_bv_bv_unsignedc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimGpage_round_up_Z_alignedc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim@brk_grow_ok_growc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim>brk_zeros_growC56Stdlib6ZArith6BinInt1Z4of_Nc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimBregion_free_prefixC4ELinuxProcessSemantics?LinuxProcessSem2Fs9bv_eqb_eqc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim8brk_r_okC4ELinuxProcessSemantics?LinuxProcessSem5State<reserved_topI47Corelib5Lists7ListDef6Forall00K47Corelib5Lists7ListDef6Forall01C56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z3maxK47Corelib5Lists7ListDef6Forall02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimEregion_free_above_topC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spK4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapDmaps_subtract_rangesc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim@brk_grants_queryc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimDbrk_model_next_queryC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib7Classes>Morphisms_Prop@and_iff_morphismC46Stdlib4Bool4Bool<orb_true_iffC47Corelib7Classes>Morphisms_Prop?or_iff_morphismC47Corelib4Init5Logic6or_indC47Corelib4Init5Logic7and_indC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes?RelationClasses>iff_Transitivec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimBword_neq0_unsignedc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim;u_add_smallc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimAbrk_r_ok_grow_iffc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim2T1c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim8growablec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim2T2c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim@brk_grow_ok_keepC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z7add_0_lc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimCword_add_sub_cancelC46Stdlib5Lists4List9app_nil_rC4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizeC47Corelib4Init9Datatypes8prod_indI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS6CatSim6msteps00i99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim;to_outcomes00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01k99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim;to_outcomes02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS6CatSim:msteps_indc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSimFforget_vm_ranges_frameK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01I4ELinuxProcessSemantics?LinuxProcessSem3Run5sstep00C4ELinuxProcessSemantics?LinuxProcessSem3Run?mi_account_stepK4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesC4ELinuxProcessSemantics?LinuxProcessSem5StateJmaterialize_model_accessesc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim>brk_step_shapeC4ELinuxProcessSemantics?LinuxProcessSem5StateRmaterialize_model_accesses_no_lazyC4ELinuxProcessSemantics?LinuxProcessSem5State8m_killedK4ELinuxProcessSemantics?LinuxProcessSem5State5event03K4ELinuxProcessSemantics?LinuxProcessSem5State5event04C4ELinuxProcessSemantics?LinuxProcessSem5StateIm_killed_of_m_halted_nonec99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AllocSim@brk_no_unmodeledI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to00K4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope bv_scope.

Section WithFP1.
Context {fx : FPState}.

Lemma u_add_small : forall a b : word,
  (bv_unsigned a + bv_unsigned b < 2 ^ 64)%Z ->
  bv_unsigned (a + b) = (bv_unsigned a + bv_unsigned b)%Z.
Proof.
  intros a b H. rewrite bv_add_unsigned, bv_wrap64_mod. apply Z.mod_small.
  pose proof (u64_range a). pose proof (u64_range b). lia.
Qed.

Lemma word_add_0_r : forall a : word, a + Z_to_bv 64 0 = a.
Proof.
  intro a. apply bv_eq.
  rewrite bv_add_unsigned.
  change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
  rewrite Z.add_0_r, bv_wrap64_mod. apply Z.mod_small. apply u64_range.
Qed.

Lemma word_add_sub_cancel : forall r t : word, r + t - r = t.
Proof.
  intros r t. apply bv_eq.
  rewrite bv_sub_unsigned, bv_add_unsigned, !bv_wrap64_mod.
  rewrite Zminus_mod_idemp_l.
  replace (bv_unsigned r + bv_unsigned t - bv_unsigned r)%Z
    with (bv_unsigned t) by lia.
  apply Z.mod_small. apply u64_range.
Qed.

Lemma word_neq0_unsigned : forall r : word,
  r <> Z_to_bv 64 0 -> (bv_unsigned r <> 0)%Z.
Proof.
  intros r Hne Hu. apply Hne. apply bv_eq. rewrite Hu. reflexivity.
Qed.

Lemma word_add_nat_S : forall (a : word) k,
  (a + 1) + nat_to_word k = a + nat_to_word (S k).
Proof.
  intros a k. apply bv_eq. unfold nat_to_word.
  rewrite !bv_add_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
  change (bv_unsigned (1 : word)) with 1%Z.
  rewrite Zplus_mod_idemp_l, !Zplus_mod_idemp_r.
  f_equal. lia.
Qed.

Definition zmem (mem : word -> option byte) (b l : word) : word -> option byte :=
  fun a => if Z.leb (bv_unsigned b) (bv_unsigned a)
              && Z.ltb (bv_unsigned a) (bv_unsigned b + bv_unsigned l)
           then Some (Z_to_bv 8 0) else mem a.

Lemma apply_zeros_nil : forall mem, apply_zeros mem [] = mem.
Proof. reflexivity. Qed.

Lemma apply_zeros_one : forall mem b l,
  apply_zeros mem [(b, l)] = zmem mem b l.
Proof.
  intros mem b l. apply functional_extensionality. intro a.
  unfold apply_zeros, zeros_cover, zmem. cbn [existsb fst snd].
  rewrite orb_false_r. reflexivity.
Qed.

Lemma zmem_out : forall mem b l a,
  (bv_unsigned a < bv_unsigned b \/ bv_unsigned b + bv_unsigned l <= bv_unsigned a)%Z ->
  zmem mem b l a = mem a.
Proof.
  intros mem b l a Hd. unfold zmem.
  destruct Hd as [Hd | Hd].
  - assert (E : (bv_unsigned b <=? bv_unsigned a)%Z = false) by (apply Z.leb_gt; lia).
    rewrite E. reflexivity.
  - assert (E : (bv_unsigned a <? bv_unsigned b + bv_unsigned l)%Z = false)
      by (apply Z.ltb_ge; lia).
    rewrite E, andb_false_r. reflexivity.
Qed.

Lemma rdn_zmem_out : forall segs mem b l (a : word) n,
  (bv_unsigned a + Z.of_nat n <= 2 ^ 64)%Z ->
  (bv_unsigned a + Z.of_nat n <= bv_unsigned b
   \/ bv_unsigned b + bv_unsigned l <= bv_unsigned a)%Z ->
  rdn segs (zmem mem b l) a n = rdn segs mem a n.
Proof.
  intros segs mem b l a n Hnw Hd. apply rdn_ext; [exact Hnw|].
  intros x Hx. apply zmem_out. lia.
Qed.

Lemma rdn_zmem_in1 : forall segs mem b l (a : word),
  (bv_unsigned b <= bv_unsigned a < bv_unsigned b + bv_unsigned l)%Z ->
  rdn segs (zmem mem b l) a 1 = Some [Z_to_bv 8 0].
Proof.
  intros segs mem b l a [Hlo Hhi]. cbn [rdn]. unfold zmem.
  rewrite (proj2 (Z.leb_le _ _) Hlo), (proj2 (Z.ltb_lt _ _) Hhi).
  reflexivity.
Qed.

Lemma wbytes_app : forall {bs1 bs2 : list byte} m (a : word),
  wbytes m a (bs1 ++ bs2) = wbytes (wbytes m a bs1) (a + nat_to_word (length bs1)) bs2.
Proof.
  induction bs1 as [|b bs1 IH]; intros bs2 m a.
  - cbn [app wbytes length].
    replace (a + nat_to_word 0) with a; [reflexivity|].
    symmetry. exact (word_add_0_r a).
  - cbn [app wbytes length].
    rewrite IH, word_add_nat_S. reflexivity.
Qed.

Lemma with_vmmaps_fds : forall h m, m_fds (with_vmmaps h m) = m_fds m.
Proof. reflexivity. Qed.
Lemma with_vmmaps_fs : forall h m, m_fs (with_vmmaps h m) = m_fs m.
Proof. reflexivity. Qed.
Lemma with_vmmaps_halted : forall h m, m_halted (with_vmmaps h m) = m_halted m.
Proof. reflexivity. Qed.
Lemma with_vmmaps_vm : forall h m, m_vmmaps (with_vmmaps h m) = h.
Proof. reflexivity. Qed.
Lemma with_vmmaps_lazy : forall h m,
  m_vm_lazy (with_vmmaps h m) = m_vm_lazy m.
Proof. reflexivity. Qed.

Lemma fd1chan_with_vmmaps : forall h m, fd1chan m -> fd1chan (with_vmmaps h m).
Proof. intros h m H. unfold fd1chan in *. exact H. Qed.

Lemma fd1chan_forget_vm_ranges : forall ranges m,
  fd1chan m -> fd1chan (forget_vm_ranges ranges m).
Proof.
  induction ranges as [|[a n] ranges IH]; intros m H; cbn [forget_vm_ranges].
  - exact H.
  - apply IH. unfold fd1chan, vm_forget_range, with_vm_backing in *.
    cbn [m_fds m_fd] in *. exact H.
Qed.

Lemma adv_brk : forall regs pc x8 mem rom r zs,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := Some x8;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |} (mkEffect r [] zs))
  = mkst (regupd regs 10 r) (v_addi pc 4) (apply_zeros mem zs) rom.
Proof.
  intros regs pc x8 mem rom r zs.
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros apply_writes].
  unfold mkst, regupd.
  rewrite b_npc4. reflexivity.
Qed.

Lemma in_sysno_sys_input214 : forall segs ms x8,
  in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Lemma in_arg0_sys_input214 : forall segs ms x8,
  in_arg (sys_input segs ms x8) 0 = ms_gpr ms 0.
Proof. reflexivity. Qed.

Lemma syscall_spec_brk : forall segs ms x8 model o,
  bv_unsigned x8 = 214%Z ->
  (syscall_spec (sys_input segs ms x8) model o
   <-> brk_spec (ms_gpr ms 0) (sys_input segs ms x8) model o).
Proof.
  intros segs ms x8 model o Hno. unfold syscall_spec, dispatch.
  rewrite in_sysno_sys_input214, Hno. reflexivity.
Qed.

Definition vm_model (h : VmMaps) : Model :=
  mkModel [] h IEof [] None None None.

Definition brk_grow_ok (h : VmMaps) (req r : word) : bool :=
  Mmap.brk_grow_ok (vm_model h) req r.

Definition brk_r_ok (h : VmMaps) (req r : word) : Prop :=
  Mmap.brk_r_ok (vm_model h) req r = true.

Definition brk_resolution_ok (m : Model) (req r : word) : Prop :=
  Mmap.brk_r_ok m req r = true.

Definition brk_model (req r : word) (m : Model) : Model :=
  with_brk_next m req r.

Lemma fd1chan_brk_model : forall req r m,
  fd1chan m -> fd1chan (brk_model req r m).
Proof.
  intros req r m H. unfold brk_model, with_brk_next. cbv zeta.
  apply fd1chan_forget_vm_ranges, fd1chan_with_vmmaps, H.
Qed.

Lemma check_brk_ok_inv : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs ->
  eff = mkEffectU (eff_ret eff) []
          (brk_zeros req (eff_ret eff) (vm_brk (m_vmmaps m)))
          (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps m))) [] []
  /\ evs = []
  /\ brk_resolution_ok m req (eff_ret eff)
  /\ m' = brk_model req (eff_ret eff) m.
Proof.
  intros req [r ws zs us cs copyins] m m' evs H.
  unfold check_brk in H.
  destruct ws as [|? ?]; [|discriminate].
  destruct cs as [|? ?]; [|discriminate].
  destruct copyins as [|? ?]; [|discriminate].
  destruct (Mmap.brk_r_ok m req r) eqn:HR; [|cbn [andb] in H; discriminate].
  destruct (listNN_eqb zs (brk_zeros req r (vm_brk (m_vmmaps m)))) eqn:HZ;
    [|cbn [andb] in H; discriminate].
  destruct (listNN_eqb us (brk_unmaps r (vm_brk (m_vmmaps m)))) eqn:HU;
    [|cbn [andb] in H; discriminate].
  cbn [andb] in H.
  apply listNN_eqb_eq in HZ. subst zs.
  apply listNN_eqb_eq in HU. subst us.
  inversion H; clear H; subst.
  cbn [eff_ret]. unfold brk_resolution_ok, brk_model.
  repeat split; try reflexivity. exact HR.
Qed.

Lemma check_brk_ok_intro : forall req r m,
  brk_resolution_ok m req r ->
  check_brk req (mkEffectU r [] (brk_zeros req r (vm_brk (m_vmmaps m)))
                              (brk_unmaps r (vm_brk (m_vmmaps m))) [] []) m
  = CheckOk (brk_model req r m) [].
Proof.
  intros req r m HR. unfold brk_resolution_ok in HR.
  unfold check_brk. rewrite HR.
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl).
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl).
  unfold brk_model. reflexivity.
Qed.

Lemma brk_ok_iff : forall segs ms x8 model eff model' evs,
  bv_unsigned x8 = 214%Z ->
  (syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) <->
   (eff = mkEffectU (eff_ret eff) []
            (brk_zeros (ms_gpr ms 0) (eff_ret eff) (vm_brk (m_vmmaps model)))
            (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps model))) [] []
    /\ evs = []
    /\ brk_resolution_ok model (ms_gpr ms 0) (eff_ret eff)
    /\ model' = brk_model (ms_gpr ms 0) (eff_ret eff) model)).
Proof.
  intros segs ms x8 model eff model' evs Hno. split.
  - intro H. apply (proj1 (syscall_spec_brk _ _ _ _ _ Hno)) in H.
    apply check_brk_complete_ok in H.
    apply check_brk_ok_inv in H. exact H.
  - intros (Heff & -> & Hok & ->).
    apply (proj2 (syscall_spec_brk _ _ _ _ _ Hno)). apply check_brk_sound_ok.
    rewrite Heff at 1. cbn [eff_ret].
    apply check_brk_ok_intro. exact Hok.
Qed.

Lemma brk_ok_intro : forall segs ms x8 model r,
  bv_unsigned x8 = 214%Z ->
  brk_resolution_ok model (ms_gpr ms 0) r ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                        (brk_unmaps r (vm_brk (m_vmmaps model))) [] [])
        (brk_model (ms_gpr ms 0) r model) []).
Proof.
  intros segs ms x8 model r Hno Hok.
  apply (brk_ok_iff segs ms x8 model _ _ _ Hno). cbn [eff_ret]. auto.
Qed.

Lemma brk_no_unmodeled : forall segs ms x8 model,
  bv_unsigned x8 = 214%Z ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof.
  intros segs ms x8 model Hno H.
  apply (proj1 (syscall_spec_brk _ _ _ _ _ Hno)) in H.
  apply (check_brk_complete_unmodeled _ _ _ (mkEffect (Z_to_bv 64 0) [] [])) in H.
  unfold check_brk in H.
  destruct (Mmap.brk_r_ok model (ms_gpr ms 0) (Z_to_bv 64 0)
            && listNN_eqb []
                 (brk_zeros (ms_gpr ms 0) (Z_to_bv 64 0) (vm_brk (m_vmmaps model)))
            && listNN_eqb []
                 (brk_unmaps (Z_to_bv 64 0) (vm_brk (m_vmmaps model))));
    discriminate.
Qed.

Lemma brk_receptive : forall segs ms x8 model,
  bv_unsigned x8 = 214%Z ->
  exists eff model',
    syscall_spec (sys_input segs ms x8) model (Ok eff model' []).
Proof.
  intros segs ms x8 model Hno.
  pose (r := vm_brk (m_vmmaps model)).
  exists (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps model)))
                        (brk_unmaps r (vm_brk (m_vmmaps model))) [] []),
         (brk_model (ms_gpr ms 0) r model).
  apply brk_ok_intro; [exact Hno|].
  unfold brk_resolution_ok, Mmap.brk_r_ok, r. cbv zeta.
  destruct (w_is0 (ms_gpr ms 0)
            || Z.ltb (bv_unsigned (ms_gpr ms 0))
                     (bv_unsigned (min_brk (m_vmmaps model)))).
  - apply bv_eqb_refl.
  - destruct (Z.ltb (bv_unsigned (ms_gpr ms 0))
                    (bv_unsigned (vm_brk (m_vmmaps model)))).
    + rewrite bv_eqb_refl, orb_true_r. reflexivity.
    + rewrite bv_eqb_refl, orb_true_r, andb_true_l.
      unfold brk_grow_ok, Mmap.brk_grow_ok, Mmap.brk_budget_ok.
      now rewrite Z.ltb_irrefl, andb_false_r.
Qed.

Lemma brk_zeros_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  brk_zeros req r old =
    brk_page_range (page_round_up_Z (bv_unsigned old))
                   (page_round_up_Z (bv_unsigned r)).
Proof.
  intros req r old Hreq Hold Hlt. unfold brk_zeros, brk_is_grow.
  assert (E1 : w_is0 req = false)
    by (unfold w_is0; apply bv_eqb_neq; exact Hreq).
  assert (E2 : (0 <? bv_unsigned old)%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned old <? bv_unsigned r)%Z = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2, E3. reflexivity.
Qed.

Lemma brk_grants_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  brk_grants req r old =
    brk_page_range (page_round_up_Z (bv_unsigned old))
                   (page_round_up_Z (bv_unsigned r)).
Proof.
  intros req r old Hreq Hold Hlt. unfold brk_grants, brk_is_grow.
  assert (E1 : w_is0 req = false)
    by (unfold w_is0; apply bv_eqb_neq; exact Hreq).
  assert (E2 : (0 <? bv_unsigned old)%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned old <? bv_unsigned r)%Z = true) by (apply Z.ltb_lt; lia).
  rewrite E1, E2, E3. reflexivity.
Qed.

Lemma brk_zeros_query : forall r old, brk_zeros (Z_to_bv 64 0) r old = [].
Proof.
  intros r old. unfold brk_zeros, brk_is_grow, w_is0.
  rewrite bv_eqb_refl. reflexivity.
Qed.

Lemma brk_grants_query : forall r old, brk_grants (Z_to_bv 64 0) r old = [].
Proof.
  intros r old. unfold brk_grants, brk_is_grow, w_is0.
  rewrite bv_eqb_refl. reflexivity.
Qed.

Lemma brk_zeros_keep : forall req old, brk_zeros req old old = [].
Proof.
  intros req old. unfold brk_zeros, brk_is_grow.
  rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

Lemma brk_grants_keep : forall req old, brk_grants req old old = [].
Proof.
  intros req old. unfold brk_grants, brk_is_grow.
  rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

Lemma brk_unmaps_keep : forall old, brk_unmaps old old = [].
Proof.
  intros old. unfold brk_unmaps. cbv zeta.
  destruct (0 <? bv_unsigned old)%Z eqn:E; [|reflexivity].
  unfold brk_page_range. rewrite Z.ltb_irrefl. reflexivity.
Qed.

Lemma brk_unmaps_query : forall h r,
  r = vm_brk h -> brk_unmaps r (vm_brk h) = [].
Proof. intros h r ->. apply brk_unmaps_keep. Qed.

Lemma brk_unmaps_grow : forall r old,
  (bv_unsigned old <= bv_unsigned r)%Z -> brk_unmaps r old = [].
Proof.
  intros r old H. unfold brk_unmaps. cbv zeta.
  destruct (0 <? bv_unsigned old)%Z eqn:E0; [|reflexivity].
  assert (E : (page_round_up_Z (bv_unsigned r)
               <? page_round_up_Z (bv_unsigned old))%Z = false)
    by (apply Z.ltb_ge, page_round_up_Z_mono, H).
  unfold brk_page_range. rewrite E. reflexivity.
Qed.

Lemma brk_grow_ok_grow : forall h req r,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned (vm_brk h))%Z -> (bv_unsigned (vm_brk h) < bv_unsigned r)%Z ->
  brk_grow_ok h req r
  = ((if (page_round_up_Z (bv_unsigned (vm_brk h))
          <? page_round_up_Z (bv_unsigned r))%Z
      then (page_round_up_Z (bv_unsigned r) <=? alloc_top h)%Z
           && region_free (vm_reserved h ++ vm_maps h)
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned (vm_brk h))))
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned r) + page_size
                             - page_round_up_Z (bv_unsigned (vm_brk h))))
      else true)
     && (vm_backed_bytes h + brk_grow_bytes h r <=? vm_limit h)%Z)%bool.
Proof.
  intros h req r Hreq H0 Hlt.
  assert (Hmaps : m_vmmaps (vm_model h) = h) by reflexivity.
  assert (Hbacked : vm_backing_used (vm_model h) = vm_backed_bytes h).
  { unfold vm_backing_used, vm_model.
    cbv [mkModel m_vmmaps m_vm m_vm_lazy m_vm_materialized
         vmst_lazy vmst_materialized].
    change ((live_bytes (vm_backed_maps h) + 0)%Z =
            live_bytes (vm_backed_maps h)).
    apply Z.add_0_r. }
  unfold brk_grow_ok, Mmap.brk_grow_ok, Mmap.brk_budget_ok.
  rewrite Hmaps, Hbacked.
  assert (E2 : (0 <? bv_unsigned (vm_brk h))%Z = true) by (apply Z.ltb_lt; lia).
  assert (E3 : (bv_unsigned (vm_brk h) <? bv_unsigned r)%Z = true)
    by (apply Z.ltb_lt; lia).
  rewrite E2, E3. reflexivity.
Qed.

Lemma brk_grow_ok_keep : forall h req,
  brk_grow_ok h req (vm_brk h) = true.
Proof.
  intros h req. unfold brk_grow_ok, Mmap.brk_grow_ok, Mmap.brk_budget_ok.
  cbv [vm_model mkModel m_vmmaps m_vm vm_backing_used m_vm_lazy
       m_vm_materialized vmst_lazy vmst_materialized].
  cbn [vmst_maps vm_backed_bytes maps_subtract_all].
  rewrite Z.ltb_irrefl, andb_false_r. reflexivity.
Qed.

Lemma page_round_up_Z_aligned : forall z,
  (0 <= z)%Z -> (z mod page_size = 0)%Z -> page_round_up_Z z = z.
Proof.
  intros z Hz Hmod. unfold page_round_up_Z, page_size in *.
  pose proof (Z.div_mod z 4096 ltac:(lia)) as Hdiv.
  replace (z + 4096 - 1)%Z with
    (4095 + (z / 4096) * 4096)%Z by lia.
  rewrite Z.div_add by lia.
  rewrite Z.div_small by lia. lia.
Qed.

Lemma page_round_up_Z_bounds : forall z,
  (0 <= z)%Z ->
  (z <= page_round_up_Z z <= z + page_size - 1)%Z.
Proof.
  intros z Hz. unfold page_round_up_Z, page_size.
  pose proof (Z.div_mod (z + 4096 - 1) 4096 ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma round8_le_page_round : forall z,
  (0 <= z)%Z ->
  ((((z + 7) / 8) * 8) <= page_round_up_Z z)%Z.
Proof.
  ltac2:(KReplay.run1 (kr_c_AllocSim ()) [] "p%1p%2p%3p%4p'2g0000S10g000NS11g000jS12f0O2S13g001HS14g001iS15f1g002FS16g002dS17Q17g003IS18O1O1O1S19O2S1:Q16g003nS1;Q1;Q1;Q18O1O1S1<O1S1=O1S1>g004SS1?g0053S1@O1g005_S1AQ1@O1g006?S1BQ10O1g006]S1CQ10O1g007;S1Dg007_S1EQ10O1g008JS1Fg008iS1GQ1Gg009IS1Hg009iS1IQ1EQ10O1Q1FQ1GQ1GQ1Hg00:MS1JQ10g00;8S1KQ10Q1>O2S1Lg00;[S1MQ1KQ10Q12O2S1NO4g00<BS1OO7O6S1Pg00<bQ1EQ10O1Q1HO2S1Qg00=Df0f2g00>6S1Rg00>PS1Sg00?0S1TO2g00?PS1UQ1Sg00?jf0f2O2Q1TO3dg00@VQ10Q12f1O3O4S1Vi204__ffpB2120i218__varmappB2121i225__witpB2122Q1UQ10Q1>Q12O3S1Wg00A5S1XpB1000S1Yf0i237__arithpB2123O3Q1UQ10Q1:Q15g00ARS1ZQ1>g00AoS1[Q1:Q1>O2S1\O2g00BLS1]Q1:Q1>O2O2O3g00BlS1^Q15f2Q19O2S1_Q1>g00CSS1`Q1_Q1>O2Q11Q12Q1_O2Q11Q12Q1>O2S1aQ11Q12Q1]Q15f4Q19O2S1bQ1>O2O2pB1000pB1000g00DDS1cQ15f3Q19O2S1dQ1>O2Q11Q12Q1dO2S1eQ1aQ11Q12Q1[Q15f5Q19O2S1fQ1>O2S1gO2pB1000pB1000Q14Q1bQ1>O2g00E5S1hQ1WO1S1iQ1UQ10Q1fQ15Q1ZQ1>Q1gO2Q1]Q1fQ1>O2S1jO2O3pB1000Q1^Q1fQ1>O2g00ENS1kQ12Q1>O2S1lg00EjS1mQ11Q12Q1]Q15f6Q19O2S1nQ1>O2S1oO2S1pQ1kQ1oQ1>O2O2pB1000g00FES1qQ1nQ1>O2Q1kQ1>Q12O2S1rQ1mQ1kQ1>Q1]Q15f7Q19O2S1sQ1>O2S1tO2Q11Q1tQ12O2O2pB1000g00FlS1uQ1sQ1>O2Q1WQ1UQ10Q1[Q15f8Q19O2S1vQ1>O2S1wQ12O3pB1000g00GRS1xQ1vQ1>O2Q1WQ1UQ10Q1]Q15f9Q19O2S1yQ1>O2Q1yO3pB1000Q1[Q1yQ1>O2S1zQ10Q1]Q15f:Q19O2S1{Q1>O2S1|Q10Q1?Q1@O1Q1AQ1@O1Q1BQ10O1Q1CQ10O1Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q1Ng00H8S1}Q1LO4Q1OO7S1~Q1QQ1VpB2120pB2121pB2122Q1lf0pB2123i241rpB2124i251qpB2125i262H3pB2126i272H2pB2127i282H1pB2128i292H0pB2129i2:1HpB212:i2;6__sat9pB212;i2<7__sat10pB212<O3Q1mQ11Q12Q1]Q1_Q1>O2S20O2Q1kQ20Q1>O2O2Q14g00H_S21Q15f3Q16Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1=O1O1O1O1O1O1S22O1O1O1O1S23O2Q16Q18O1O2S24Q23Q1`Q1dQ1>O2Q1eQ1aQ11Q12Q1jO2pB1000pB1000Q1cQ1bQ1>O2Q11Q12Q1bO2S25Q1aQ11Q12Q1[Q1nQ1>O2S26O2pB1000pB1000Q14Q1fQ1>O2Q1iQ1UQ10Q1nQ15Q1ZQ1>Q26O2Q1oO2O3pB1000Q1^Q1nQ1>O2Q1lQ1mQ11Q12Q1tO2S27Q1kQ1tQ1>O2O2pB1000Q1qQ1sQ1>O2Q1rQ1mQ1kQ1>Q1]Q1vQ1>O2S28O2Q11Q28Q12O2O2pB1000Q1uQ1vQ1>O2Q1WQ1UQ10Q1zQ12O3pB1000Q1xQ1yQ1>O2Q1WQ1UQ10Q1|Q1{O3pB1000Q1[Q1{Q1>O2S29Q10Q1]Q15f;Q19O2S2:Q1>O2S2;Q10Q1mQ13Q1kf0Q1>O2S2<Q1hQ1UQ10Q23Q12O3S2=O1S2>f9Q11Q12f2O2S2?Q1kf3Q1>O2S2@Q1?Q1@O1Q1AQ1@O1Q1BQ10O1Q1CQ10O1Q1DQ1EQ10O1Q1FQ1GQ1GQ1HQ1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q1KQ10Q23O2S2AQ1MQ1NO4Q1OO7O6S2BQ1QQ1VpB2120pB2121pB2122Q2=Q1XpB1000S2Cf0pB2123i2=2H5pB012=i2>2H4pB012>f1f0O2n2001000000121000000pB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<O3Q1UQ10Q24Q15Q1ZQ23Q1[Q24Q23O2O2Q1]Q24Q23O2O2O3Q1^Q21Q15f4Q23O2Q16Q18O1O2S2DQ23Q1`Q1bQ1>O2Q25Q1aQ1ppB1000pB1000Q1cQ1fQ1>O2Q11Q12Q1fO2S2EQ1aQ11Q12Q1[Q1sQ1>O2S2FO2pB1000pB1000Q1`Q21Q15f6Q23O2Q16Q18O1O2S2GQ23O2Q11Q12Q2GO2Q11Q12Q23O2S2HQ11Q12Q1]Q21Q15f8Q23O2Q16Q18O1O2S2IQ23O2O2pB1000pB1000Q1cQ21Q15f7Q23O2Q16Q18O1O2S2JQ23O2Q11Q12Q2JO2S2KQ2HQ11Q12Q1[Q21Q15f9Q23O2Q16Q18O1O2S2LQ23O2S2MO2pB1000pB1000Q14Q2IQ23O2Q2>Q1UQ10Q2LQ15Q1ZQ23Q2MO2Q1]Q2LQ23O2S2NO2O3pB1000Q1^Q2LQ23O2Q1kQ12Q23O2S2OQ1mQ11Q12Q1]Q21Q15f:Q23O2Q16Q18O1O2S2PQ23O2S2QO2S2RQ1kQ2QQ23O2O2pB1000Q1qQ2PQ23O2Q1kQ23Q12O2S2SQ1mQ1kQ23Q1]Q21Q15f;Q23O2Q16Q18O1O2S2TQ23O2S2UO2Q11Q2UQ12O2O2pB1000Q1uQ2TQ23O2Q2=Q1UQ10Q1[Q21Q15f<Q23O2Q16Q18O1O2S2VQ23O2Q12O3pB1000Q1xQ2VQ23O2Q2=Q1UQ10Q1]Q21Q15f=Q23O2Q16Q18O1O2S2WQ23O2S2XQ2WO3pB1000Q1[Q2WQ23O2Q10Q1]Q21Q15f>Q23O2Q16Q18O1O2S2YQ23O2Q10Q14Q15f?Q19O2S2ZQ1>O2Q1iQ1UQ10Q15f@Q19O2S2[Q15Q1ZQ1>Q1[Q2[Q1>O2O2Q1]Q2[Q1>O2O2O3pB1000Q1^Q2[Q1>O2Q1lQ1mQ11Q12Q1]Q15fAQ19O2S2\Q1>O2S2]O2Q1kQ2]Q1>O2O2pB1000Q1qQ2\Q1>O2Q1rQ1mQ1kQ1>Q1]Q15fBQ19O2S2^Q1>O2S2_O2Q11Q2_Q12O2O2pB1000Q1uQ2^Q1>O2Q1WQ1UQ10Q1[Q15fCQ19O2S2`Q1>O2Q12O3pB1000Q1xQ2`Q1>O2Q1WQ1UQ10Q1]Q15fDQ19O2S2aQ1>O2S2bQ2aO3pB1000Q1[Q2aQ1>O2Q10Q1]Q15fEQ19O2S2cQ1>O2Q10Q1mQ13Q2<Q2OfCQ2?Q2@Q1?Q1@O1Q1AQ1@O1Q1BQ10O1Q1CQ10O1Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q1NQ1}Q2AO4Q1OO7S2dQ1QQ1VpB2120pB2121pB2122Q2Of0pB2123i2?3H11pB012?i2@3H10pB012@f1f0O2n2001000000121000000i2A2r0pB212Ai2B2q0pB212Bi2C2H9pB212Ci2D2H7pB212Di2E2H6pB212EpB212=pB212>pB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<i2F7__sat11pB212Fi2G7__sat12pB212GO3Q1mQ11Q12Q1]Q2DQ23O2S2eO2Q1kQ2eQ23O2O2Q1`Q1fQ1>O2Q2EQ1aQ27pB1000pB1000Q1cQ1nQ1>O2Q11Q12Q1nO2S2fQ1aQ11Q12Q1wO2pB1000pB1000Q1`Q2JQ23O2Q2KQ2HQ11Q12Q2NO2pB1000pB1000Q1cQ2IQ23O2Q11Q12Q2IO2S2gQ2HQ11Q12Q1[Q2PQ23O2S2hO2pB1000pB1000Q14Q1yQ1>O2Q1iQ1UQ10Q1{Q15Q1ZQ1>Q29O2Q1|O2O3pB1000Q1^Q1{Q1>O2Q1lQ1mQ11Q12Q2;O2Q1kQ2;Q1>O2O2pB1000Q1qQ2:Q1>O2Q1rQ1mQ1kQ1>Q1]Q15f<Q19O2S2iQ1>O2S2jO2Q11Q2jQ12O2O2pB1000Q1uQ2iQ1>O2Q1WQ1UQ10Q1[Q15f=Q19O2S2kQ1>O2Q12O3pB1000Q1xQ2kQ1>O2Q1WQ1UQ10Q1]Q15f>Q19O2S2lQ1>O2S2mQ2lO3pB1000Q1[Q2lQ1>O2S2nQ10Q1]Q2ZQ1>O2Q10Q14Q21Q15f@Q23O2Q16Q18O1O2S2oQ23O2S2pQ2>Q1UQ10Q21Q15fAQ23O2Q16Q18O1O2S2qQ15Q1ZQ23Q1[Q2qQ23O2S2rO2Q1]Q2qQ23O2S2sO2O3pB1000S2tQ1^Q2qQ23O2S2uQ2OQ1mQ11Q12Q1]Q21Q15fBQ23O2Q16Q18O1O2S2vQ23O2S2wO2Q1kQ2wQ23O2O2pB1000S2xQ1qQ2vQ23O2S2yQ2SQ1mQ1kQ23Q1]Q21Q15fCQ23O2Q16Q18O1O2S2zQ23O2S2{O2Q11Q2{Q12O2O2pB1000S2|Q1uQ2zQ23O2S2}Q2=Q1UQ10Q1[Q21Q15fDQ23O2Q16Q18O1O2S2~Q23O2S30Q12O3pB1000S31Q1xQ2~Q23O2S32Q2=Q1UQ10Q1]Q21Q15fEQ23O2Q16Q18O1O2S33Q23O2S34Q33O3pB1000S35Q1[Q33Q23O2S36Q10Q1]Q21Q15fFQ23O2Q16Q18O1O2Q23O2S37Q10Q1mQ13Q1kf0Q23O2Q1mQ11fHQ1Zf9Q1>O2S38O2Q11Q38Q15fHQ19O2S39O2O2fBQ2?Q1kf3Q23O2S3:Q1mQ11Q12f;O2Q1kf;Q1>O2Q1mQ11fLQ1Zf=Q1>O2S3;O2Q11Q3;Q15fLQ19O2S3<O2O2fHQ11Q12f=O2Q1kf>Q1>O2Q10Q10Q10g00I<S3=Q1@g00I\S3>g00JHS3?Q10g00K1S3@Q10g00KZS3AQ3AQ3AQ3Ag00L9S3BO1O1S3CO1S3DO1S3EO2S3FQ3?Q10g00LXS3GQ10g00MAQ10g00MbQ18O1O2S3HQ3@Q10Q3CO2S3IO3S3JQ3@Q10Q3BO2S3KO3O3g00N@S3LO2Q3=Q1@Q3>Q3?Q10Q3@Q10Q3DO2S3MQ3?Q10Q3IQ3KO3O3Q3LO2Q1?Q1@O1O3S3NO3Q1AQ1@O1g00NlS3OQ10g00OJS3PQ10f2O2S3Qf1Q3PQ10f3O2S3RO4Q1CQ10O1g00OhS3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3SQ1EQ10O1Q1FQ1GQ1GQ1HQ1~g00PLS3TQ1GO1g00PnS3UQ1EQ10O1Q1FQ1GQ1GQ1HQ1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q1Ng00QRS3Vg00R9S3WQ10Q17Q18O1O2S3XO4Q1OO7S3YQ1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3XQ1}Q1LO4Q1OO7O7O8Q3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3SQ1EQ10O1Q1FQ1GQ1GQ1HQ1PQ3TQ1GO1Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10g00R\S3ZQ10Q3WQ10Q18O2S3[Q1KQ10Q19O2S3\O3S3]Q1MQ3ZQ10g00S?S3^Q10Q1LQ3WQ10Q1;Q18O1O2S3_O3Q3XO3O4Q1OO7O8Q3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q1NQ3VQ3[O4Q1OO7S3`Q3TQ1GO1Q3UQ1EQ10O1Q1FQ1GQ1GQ1HQ1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3[Q3VQ3^Q10Q3_Q1LO3S3aO4Q1OO7Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3aQ3VQ3]O4Q1OO7O7O8O8O8Q1QQ1VpB2120pB2121pB2122i2H4__x1pB012Hi2I4__x2pB012Ii2J4__x3pB012JQ10Q10Q10Q1lQ1mQ11Q12f3O2Q2@O2pB1000Q1YQ1UQ10Q1_Q15Q1ZQ1>f3O2S3bf4O2O3pB1000Q2?Q1mQ11f3Q1Zf4Q1>O2S3cO2Q11Q3cQ1dO2O2pB1000pB1000pB1000pB112HpB112IpB112Jf0f@fAfPfEfFfOO6pB2123i2K3H13pB012Ki2L3H12pB012Lf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB212ApB212BpB212CpB212DpB212EpB212=pB212>pB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212FpB212GQ1mQ11f5Q1ZQ1gQ1>O2S3dO2Q11Q3dQ1fO2O2Q1`Q1nQ1>O2Q2fQ1aQ11Q12Q28O2pB1000pB1000Q1cQ1sQ1>O2Q11Q12Q1sO2Q1aQ11Q12Q1zO2pB1000pB1000Q1`Q2IQ23O2Q2gQ2HQ2RpB1000pB1000Q1cQ2LQ23O2Q11Q12Q2LO2Q2HQ11Q12Q1[Q2TQ23O2S3eO2pB1000pB1000Q14Q2PQ23O2Q2>Q1UQ10Q2TQ15Q1ZQ23Q3eO2Q2UO2O3pB1000Q1^Q2TQ23O2Q2OQ1mQ11Q12Q1]Q2VQ23O2S3fO2Q1kQ3fQ23O2O2pB1000Q1qQ2VQ23O2Q2SQ1mQ1kQ23Q2XO2Q11Q2XQ12O2O2pB1000Q1uQ2WQ23O2Q2=Q1UQ10Q1[Q2YQ23O2Q12O3pB1000Q1xQ2YQ23O2Q2=Q1UQ10Q1]Q21Q15f?Q23O2Q16Q18O1O2S3gQ23O2S3hQ3gO3pB1000Q1[Q3gQ23O2Q10Q1]Q2oQ23O2S3iQ10Q14Q2\Q1>O2Q1iQ1UQ10Q2^Q15Q1ZQ1>Q1[Q2^Q1>O2O2Q2_O2O3pB1000Q1^Q2^Q1>O2Q1lQ1mQ11Q12Q1]Q2`Q1>O2S3jO2Q1kQ3jQ1>O2O2pB1000Q1qQ2`Q1>O2Q1rQ1mQ1kQ1>Q2bO2Q11Q2bQ12O2O2pB1000Q1uQ2aQ1>O2Q1WQ1UQ10Q1[Q2cQ1>O2Q12O3pB1000Q1xQ2cQ1>O2Q1WQ1UQ10Q1]Q15fFQ19O2S3kQ1>O2Q3kO3pB1000Q1[Q3kQ1>O2Q10Q1]Q15fGQ19O2S3lQ1>O2S3mQ10Q1mQ11Q12f7O2S3nQ1kf7Q23O2S3oQ11fIQ1Zf9Q23O2O2fCQ11Q12f9O2S3pQ1kf:Q23O2S3qQ1mQ11Q12f4O2S3rQ1kf4Q1>O2S3sQ11fMQ1Zf=Q23O2O2fIQ11Q12f6O2S3tQ1kf7Q1>O2S3up-0Q10Q10Q10Q3NQ1AQ1@O1Q3OQ10Q3Qf1Q3OQ10Q3Rf3Q1BQ10O1O4O4Q1CQ10O1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3SQ1EQ10O1Q1FQ1GQ1GQ1HQ2dQ3TQ1GO1Q3UQ1EQ10O1Q1FQ1GQ1GQ1Hg00SbS3vQ1EQ10O1Q1FQ1GQ1GQ1Hf5O6Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3WQ10Q17Q1;Q18O1O1O2S3wQ1}Q2AO4Q1OO7S3xO7O8Q3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3SQ1EQ10O1Q1FQ1GQ1GQ1HQ2BQ3TQ1GO1Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10g00TFS3yQ10Q3ZQ10Q3[Q2AO3Q1KQ10Q16Q18O1O2S3zO3Q1MQ3ZQ10Q3^Q10Q2AQ3_O3Q3wO3S3{O4Q1OO7O8Q3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3`Q3TQ1GO1Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3[Q3VQ3^Q10Q3_Q2AO3S3|O4Q1OO7O8O8O8Q1QQ1VpB2120pB2121pB2122pB012HpB012IpB012Ji2M4__p1pB012Mp-0Q10Q10Q10Q2OQ1mf4Q3:O2pB1000Q2CQ1UQ10Q21Q15f2Q23O2Q16Q18O1O2Q15Q1ZQ23f3O2S3}f4O2O3pB1000Q2?Q11f3Q1Zf4Q23O2O2pB1000pB1000pB1000pB112HpB112IpB112JpB112Mf0Q11Q12f@O2S3~f@fAfQfEfFfPO7pB2123pB012KpB012Lf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB212ApB212BpB212CpB212DpB212EpB212=pB212>pB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212FpB212GQ11f6Q1ZQ1[Q2GQ23O2Q23O2O2Q2FQ10Q1[Q2IQ23O2Q10Q1RQ10Q2MO2Q1UQ10f0Q2MO3S40eQ40Q1RQ10Q29O2Q1UQ10f2Q29O3S41eQ41Q1`Q2:Q1>O2Q11Q12Q2:O2Q1aQ11Q12Q1]Q2kQ1>O2O2pB1000pB1000Q1cQ2iQ1>O2Q11Q12Q2iO2S42Q1aQ11Q12Q2nO2pB1000pB1000Q1`Q2WQ23O2Q11Q12Q2WO2Q2HQ11Q12Q3hO2pB1000pB1000Q1cQ2YQ23O2Q11Q12Q2YO2S43Q2HQ11Q12Q1[Q2oQ23O2S44O2pB1000pB1000Q14Q3gQ23O2Q2>Q1UQ10Q2oQ15Q1ZQ23Q44O2Q3iO2O3pB1000Q1^Q2oQ23O2Q2OQ1mQ11Q12Q2sO2Q1kQ2sQ23O2O2pB1000Q1qQ2qQ23O2Q2SQ1mQ1kQ23Q2wO2Q11Q2wQ12O2O2pB1000Q1uQ2vQ23O2Q2=Q1UQ10Q1[Q2zQ23O2Q12O3pB1000Q1xQ2zQ23O2Q2=Q1UQ10Q1]Q2~Q23O2Q2~O3pB1000Q30Q10Q34Q10Q14Q3kQ1>O2Q1iQ1UQ10Q3lQ15Q1ZQ1>Q1[Q3lQ1>O2O2Q3mO2O3pB1000Q1^Q3lQ1>O2Q1lQ1mQ11Q12Q1]Q39Q1>O2S45O2Q1kQ45Q1>O2O2pB1000Q1qQ39Q1>O2Q1rQ1mQ1kQ1>Q1]Q15fIQ19O2S46Q1>O2S47O2Q11Q47Q12O2O2pB1000Q1uQ46Q1>O2Q1WQ1UQ10Q1[Q15fJQ19O2S48Q1>O2Q12O3pB1000Q1xQ48Q1>O2Q1WQ1UQ10Q1]Q15fKQ19O2S49Q1>O2Q49O3pB1000Q1[Q49Q1>O2S4:Q10Q1]Q3<Q1>O2S4;Q10Q1mQ3nQ3oQ11fFQ1ZQ16Q22O1S4<fEO2O2fHQ3pQ3qQ1mQ3rQ3sQ11fJQ1ZQ4<fIO2O2fNQ3tQ3up-0p-0Q10Q10Q10Q10Q10Q3=Q1@Q3>Q3?Q10Q3@Q10Q3AQ3EO1S4=O2S4>Q3?Q10Q3FQ3?Q10Q3MQ3?Q10Q3Jg00TiQ10g00URQ10Q1>O2Q3KO3S4?O3O3O3O3Q3LO2Q1?Q1@O1O3Q1AQ1@O1Q3OQ10Q3OQ10Q3PQ10f4O2f2Q1BQ10O1O4f1Q3OQ10Q3PQ10f5O2f3Q1BQ10O1O4O4S4@Q1CQ10O1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3SQ1EQ10O1Q1FQ1GQ1GQ1HQ1~Q3TQ1GO1Q3UQ1EQ10O1Q1FQ1GQ1GQ1HQ1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q1NQ3VQ3WQ10Q1<O2S4AO4Q1OO7Q3vQ1EQ10O1Q1FQ1GQ1GQ1Hf7O6O7O8S4BQ3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3SQ1EQ10O1Q1FQ1GQ1GQ1HQ2dQ3TQ1GO1Q3UQ1EQ10O1Q1FQ1GQ1GQ1HQ3vQ1EQ10O1Q1FQ1GQ1GQ1Hf8O6Q3xO7O8S4CQ3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3yQ10Q3ZQ10Q3XQ2AO3Q3zO3Q1MQ3{O4Q1OO7S4DQ3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3ZQ10Q3XQ3\O3Q1MQ3ZQ10Q3^Q10Q1LQ3[O3Q4AO3O4Q1OO7S4EQ3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3YQ3TQ1GO1Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3[Q3VQ3^Q10Q1KQ10Q4<O2Q3_O3O4Q1OO7O8O8O8O8O8Q1QQ1VpB2120pB2121pB2122pB012HpB012IpB012Ji2N4__x4pB012Ni2O4__x5pB012OpB012Mi2P4__p2pB012Pp-0p-0Q10Q10Q10Q10Q10Q1lQ1mQ3rf6O2pB1000S4FQ2OQ1mf8Q1kf6Q23O2O2pB1000S4GQ1UQ10Q2DQ15Q3}f6O2O3S4HQ1UQ10Q1fQ15Q3bf6O2O3S4IQ3tQ11f5Q1ZQ4<f6O2O2pB1000pB1000pB1000pB1000pB1000pB112HpB112IpB112JpB112NpB112OpB112MpB112Pf0Q3~Q1kf9Q1>O2S4Jf@f9fVfMfNf>fEfRfTfUO<pB2123pB012KpB012Lf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB212ApB212BpB212CpB212DpB212EpB212=pB212>pB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212FpB212Gi2Q6heq_q8pB212Qi2R6heq_qppB212RQ11f1Q1ZQ4<f0O2O2Q1RQ10Q2hO2Q1UQ10f1Q2hO3S4KeQ4KQ1RQ10Q1[Q2:Q1>O2S4LO2Q1UQ10f3Q4LO3S4MeQ4MQ1`Q2iQ1>O2Q42Q1aQ11Q12Q2mO2pB1000pB1000Q1cQ2kQ1>O2Q11Q12Q2kO2Q1aQ11Q12Q1[Q2ZQ1>O2O2pB1000pB1000Q1`Q2YQ23O2Q43Q2HQ11Q12Q3iO2pB1000pB1000Q1cQ3gQ23O2Q11Q12Q3gO2Q2HQ11Q12Q2rO2pB1000pB1000Q2pQ2tQ2uQ2xQ2yQ2|Q2}Q31Q32Q35Q36Q10Q37Q10Q14Q3lQ1>O2Q1iQ1UQ10Q39Q15Q1ZQ1>Q1[Q39Q1>O2O2Q45O2O3pB1000Q1^Q39Q1>O2Q1lQ1mQ11Q12Q47O2Q1kQ47Q1>O2O2pB1000Q1qQ46Q1>O2Q1rQ1mQ1kQ1>Q1]Q48Q1>O2S4NO2Q11Q4NQ12O2O2pB1000Q1uQ48Q1>O2Q1WQ1UQ10Q4:Q12O3pB1000Q1xQ49Q1>O2Q1WQ1UQ10Q4;Q3<O3pB1000Q1[Q3<Q1>O2Q10Q1]Q15fMQ19O2Q1>O2Q10Q1mQ3nQ3oQ11Q1ZfGQ1>O2Q1ZfFQ23O2O2fIQ3pQ3qQ1mQ3rQ3sQ11Q1ZfKQ1>O2Q1ZfJQ23O2O2fOQ3tQ3up-0p-0Q10Q10Q10Q10Q10Q3=Q1@g00V;Q3KQ3>Q3?Q10Q4?Q3?Q10Q3@Q10Q3AQ4=O1O2Q3?Q10Q4>Q3?Q10Q3FQ3GQ10Q3HQ3MO3O3O3O3O3Q3LO2O2Q1?Q1@O1O3Q1AQ1@O1Q4@Q1CQ10O1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ4BQ3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ4CQ3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ4DQ3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ4EQ3TQ1GO1Q3SQ1EQ10O1Q1FQ1GQ1GQ1HQ3YQ3TQ1GO1Q1IQ1EQ10O1Q1FQ1GQ1GQ1HQ1JQ10Q3^Q10Q3[Q1LO3Q3VQ3|O4Q1OO7O8O8O8O8O8Q1QQ1VpB2120pB2121pB2122pB012HpB012IpB012JpB012NpB012OpB012MpB012Pp-0p-0Q10Q10Q10Q10Q10Q4FQ4GQ4HQ4IQ3tQ11Q1Zf5Q1>O2Q1Zf6Q23O2O2pB1000pB1000pB1000pB1000pB1000pB112HpB112IpB112JpB112NpB112OpB112MpB112Pf0Q3~Q4Jf@f9fWfNfOf>fEfSfUfVO<pB2123pB012KpB012Lf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB212ApB212BpB212CpB212DpB212EpB212=pB212>pB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212FpB212GpB212QpB212Ri2S2HqpB212Si2T2qppB212Ti2U2q8pB212Ui2V6HpceilpB212Vi2W6H8ceilpB212Wi2X5HpmodpB212Xi2Y2HppB212Yi2Z5H8modpB212Zi2[2H8pB212[Q11Q1ZQ1\Q1>O2g00Vgf1O1O2ei2\2HzpB012\i2]1zpB012]o").
Qed.

Lemma round8_le_page_grant : forall old n,
  (0 <= old)%Z -> (0 <= n)%Z ->
  (old mod page_size = 0)%Z ->
  ((((n + 7) / 8) * 8) <= page_round_up_Z (old + n) - old)%Z.
Proof.
  intros old n Hold Hn Hmod.
  unfold page_round_up_Z, page_size in *.
  pose proof (Z.div_mod old 4096 ltac:(lia)) as Holddiv.
  replace (old + n + 4096 - 1)%Z with
    ((n + 4096 - 1) + (old / 4096) * 4096)%Z by lia.
  rewrite Z.div_add by lia.
  pose proof (round8_le_page_round n Hn).
  unfold page_round_up_Z in *. lia.
Qed.

Lemma region_free_prefix : forall maps b small big,
  (bv_unsigned small <= bv_unsigned big)%Z ->
  region_free maps b big = true -> region_free maps b small = true.
Proof.
  induction maps as [|[a sz] maps IH]; intros b small big Hle Hfree;
    [reflexivity|].
  cbn [region_free] in Hfree |- *.
  apply andb_true_iff in Hfree as [Hhead Htail].
  apply andb_true_iff. split; [|eapply IH; eassumption].
  apply negb_true_iff in Hhead. apply negb_true_iff.
  unfold iv_overlap in Hhead |- *.
  apply andb_false_iff in Hhead. apply andb_false_iff.
  destruct Hhead as [Hhead|Hhead]; [left|right];
    apply Z.ltb_ge in Hhead; apply Z.ltb_ge; lia.
Qed.

Lemma brk_grow_ok_aligned_grow : forall h req r,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned (vm_brk h))%Z ->
  (bv_unsigned (vm_brk h) < bv_unsigned r)%Z ->
  (bv_unsigned (vm_brk h) mod page_size = 0)%Z ->
  brk_grow_ok h req r
  = (((page_round_up_Z (bv_unsigned r) <=? alloc_top h)%Z
      && region_free (vm_reserved h ++ vm_maps h) (vm_brk h)
           (Z_to_bv 64 (page_round_up_Z (bv_unsigned r) + page_size
                        - bv_unsigned (vm_brk h))))
     && (vm_backed_bytes h + brk_grow_bytes h r <=? vm_limit h)%Z)%bool.
Proof.
  intros h req r Hreq Hpos Hlt Halign.
  rewrite brk_grow_ok_grow by assumption.
  rewrite (page_round_up_Z_aligned (bv_unsigned (vm_brk h))) by lia.
  assert (Hround : (bv_unsigned (vm_brk h)
                    < page_round_up_Z (bv_unsigned r))%Z).
  { pose proof (page_round_up_Z_bounds (bv_unsigned r) ltac:(lia)). lia. }
  rewrite (proj2 (Z.ltb_lt _ _) Hround).
  replace (Z_to_bv 64 (bv_unsigned (vm_brk h))) with (vm_brk h).
  - reflexivity.
  - symmetry. apply Z_to_bv_bv_unsigned.
Qed.

Lemma brk_zeros_aligned_grow : forall req r old,
  req <> Z_to_bv 64 0 ->
  (0 < bv_unsigned old)%Z -> (bv_unsigned old < bv_unsigned r)%Z ->
  (bv_unsigned old mod page_size = 0)%Z ->
  brk_zeros req r old =
    [(old, Z_to_bv 64 (page_round_up_Z (bv_unsigned r) - bv_unsigned old))].
Proof.
  intros req r old Hreq Hpos Hlt Halign.
  rewrite brk_zeros_grow by assumption.
  rewrite (page_round_up_Z_aligned (bv_unsigned old)) by lia.
  unfold brk_page_range.
  assert (Hround : (bv_unsigned old < page_round_up_Z (bv_unsigned r))%Z).
  { pose proof (page_round_up_Z_bounds (bv_unsigned r) ltac:(lia)). lia. }
  rewrite (proj2 (Z.ltb_lt _ _) Hround).
  rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma brk_aligned_grant_ok :
  forall (res : list (word * word)) (r w g : word) (top ceil : Z),
  bv_unsigned (r + w) = (bv_unsigned r + bv_unsigned w)%Z ->
  bv_unsigned (r + w) = top ->
  g = Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r) ->
  (ceil + page_size < 2 ^ 64)%Z ->
  (page_round_up_Z (bv_unsigned (r + w)) <= ceil)%Z ->
  region_free res r
    (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                 - bv_unsigned r)) = true ->
     bv_unsigned g = (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r)%Z
  /\ (bv_unsigned w <= bv_unsigned g)%Z
  /\ (bv_unsigned r + bv_unsigned g <= ceil)%Z
  /\ (top <= ceil)%Z
  /\ region_free res r w = true
  /\ region_free res r g = true.
Proof.
  intros res r w g top ceil Hnowrap Htop Hg Hacp Hceil Hfree.
  pose proof (u64_range r). pose proof (u64_range w).
  pose proof (page_round_up_Z_bounds (bv_unsigned (r + w))
                (proj1 (u64_range (r + w)))).
  assert (Hps : (0 < page_size)%Z) by (vm_compute; reflexivity).
  
  assert (Hu : forall z, (0 <= z)%Z -> (z < 2 ^ 64)%Z ->
                 bv_unsigned (Z_to_bv 64 z) = z).
  { intros z Hlo Hhi. rewrite Z_to_bv_unsigned.
    unfold bv_wrap, bv_modulus. apply Z.mod_small.
    split; [exact Hlo | exact Hhi]. }
  assert (HgU : bv_unsigned g
                = (page_round_up_Z (bv_unsigned (r + w)) - bv_unsigned r)%Z)
    by (subst g; apply Hu; lia).
  repeat split; rewrite ?HgU; try lia.
  
  - apply (region_free_prefix res r w
             (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                          - bv_unsigned r)));
      [rewrite Hu by lia; lia | exact Hfree].
  - apply (region_free_prefix res r g
             (Z_to_bv 64 (page_round_up_Z (bv_unsigned (r + w)) + page_size
                          - bv_unsigned r)));
      [rewrite HgU, Hu by lia; lia | exact Hfree].
Qed.

Definition growable (reserved : list (word * word)) (lim top : Z) (t r : word)
    : Prop :=
  r <> Z_to_bv 64 0 /\ (bv_unsigned r + bv_unsigned t < 2 ^ 64)%Z /\
  (t = Z_to_bv 64 0 \/
   (((if (page_round_up_Z (bv_unsigned r)
          <? page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z
      then (page_round_up_Z (bv_unsigned r + bv_unsigned t)
            <=? top)%Z
           && region_free reserved
                (Z_to_bv 64 (page_round_up_Z (bv_unsigned r)))
                (Z_to_bv 64 (page_round_up_Z
                               (bv_unsigned r + bv_unsigned t)
                              + page_size - page_round_up_Z (bv_unsigned r)))
      else true)
     && (Z.max 0 (page_round_up_Z (bv_unsigned r + bv_unsigned t)
                  - page_round_up_Z (bv_unsigned r)) <=? lim)%Z)%bool = true)).

Definition T1 (reserved : list (word * word)) (lim top : Z) (t : word)
    (bufs : list (list byte))
    (r : word) : (list (list byte) * word) -> Prop :=
  fun o => (o = ([], Z_to_bv 64 4)
            /\ (r = Z_to_bv 64 0
                \/ (2 ^ 64 <= bv_unsigned r + bv_unsigned t)%Z
                \/ t <> Z_to_bv 64 0))
        \/ (growable reserved lim top t r /\ o = (bufs, Z_to_bv 64 0)).

Definition T2 (want : word) (bufs : list (list byte)) (r2 : word)
    : (list (list byte) * word) -> Prop :=
  fun o => (r2 = want /\ o = (bufs, Z_to_bv 64 0))
        \/ (r2 <> want /\ o = ([], Z_to_bv 64 4)).

Lemma brk_r_ok_query_iff : forall h r,
  brk_r_ok h (Z_to_bv 64 0) r <-> r = vm_brk h.
Proof.
  intros h r. unfold brk_r_ok, Mmap.brk_r_ok.
  cbv [vm_model mkModel m_vmmaps m_vm]. cbv zeta.
  unfold w_is0. rewrite bv_eqb_refl. cbn [orb].
  apply bv_eqb_eq.
Qed.

Lemma reserved_top_above : forall reserved (r : Z),
  (reserved_top reserved <= r)%Z ->
  Forall (fun p : word * word =>
            (bv_unsigned (fst p) + bv_unsigned (snd p) <= r)%Z) reserved.
Proof.
  induction reserved as [|[a sz] l IH]; intros r Hr; cbn [reserved_top] in *.
  - constructor.
  - constructor; [cbn [fst snd]; lia | apply IH; lia].
Qed.

Lemma region_free_above_top : forall reserved (lo n : word),
  (reserved_top reserved <= bv_unsigned lo)%Z ->
  region_free reserved lo n = true.
Proof.
  induction reserved as [|[a sz] l IH]; intros lo n Hr;
    cbn [reserved_top] in *; [reflexivity|].
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E. cbn [andb negb]. apply IH. lia.
Qed.

Lemma region_free_above : forall (l : list (word * word)) (lo n : word),
  Forall (fun p => (bv_unsigned (fst p) + bv_unsigned (snd p)
                    <= bv_unsigned lo)%Z) l ->
  region_free l lo n = true.
Proof.
  induction l as [|[a sz] l IH]; intros lo n Hf; [reflexivity|].
  inversion Hf as [|? ? Ha Hl]; subst. cbn [fst snd] in Ha.
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned lo <? bv_unsigned a + bv_unsigned sz)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E. cbn [andb negb]. apply IH. exact Hl.
Qed.

Lemma region_free_below : forall (l : list (word * word)) (lo n : word),
  Forall (fun p => (bv_unsigned lo + bv_unsigned n
                    <= bv_unsigned (fst p))%Z) l ->
  region_free l lo n = true.
Proof.
  induction l as [|[a sz] l IH]; intros lo n Hf; [reflexivity|].
  inversion Hf as [|? ? Ha Hl]; subst. cbn [fst snd] in Ha.
  cbn [region_free]. unfold iv_overlap.
  assert (E : (bv_unsigned a <? bv_unsigned lo + bv_unsigned n)%Z = false)
    by (apply Z.ltb_ge; lia).
  rewrite E, andb_false_r. cbn [negb andb]. apply IH. exact Hl.
Qed.

Lemma growable_aligned_grow : forall reserved lim top (t r : word),
  (bv_unsigned r mod page_size = 0)%Z ->
  (reserved_top reserved <= bv_unsigned r)%Z ->
  (0 < bv_unsigned t)%Z ->
  (bv_unsigned r + bv_unsigned t + page_size - 1 <= top)%Z ->
  (bv_unsigned t <= lim)%Z ->
  ((if (page_round_up_Z (bv_unsigned r)
        <? page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z
    then (page_round_up_Z (bv_unsigned r + bv_unsigned t)
          <=? top)%Z
         && region_free reserved
              (Z_to_bv 64 (page_round_up_Z (bv_unsigned r)))
              (Z_to_bv 64 (page_round_up_Z
                             (bv_unsigned r + bv_unsigned t)
                            + page_size - page_round_up_Z (bv_unsigned r)))
    else true)
   && (bv_unsigned t <=? lim)%Z)%bool = true.
Proof.
  intros reserved lim top t r Halign Htop Hpos Hceil Hlim.
  pose proof (proj1 (u64_range r)) as Hr0.
  rewrite (page_round_up_Z_aligned (bv_unsigned r)); [|lia|exact Halign].
  assert (Hru := page_round_up_Z_bounds
    (bv_unsigned r + bv_unsigned t) ltac:(lia)).
  assert (Hltpage :
    (bv_unsigned r < page_round_up_Z (bv_unsigned r + bv_unsigned t))%Z)
    by lia.
  rewrite (proj2 (Z.ltb_lt _ _) Hltpage).
  apply andb_true_iff. split; [apply andb_true_iff; split|].
  - apply Z.leb_le. lia.
  - rewrite Z_to_bv_bv_unsigned. apply region_free_above_top. exact Htop.
  - apply Z.leb_le. exact Hlim.
Qed.

Lemma brk_aslr_max_val : brk_aslr_max = 1073741824%Z.
Proof. reflexivity. Qed.

Lemma brk_model_next_query : forall h r,
  r = vm_brk h ->
  brk_model_next h (Z_to_bv 64 0) r
  = mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h)
      (vm_start_brk h) r (vm_limit h) (vm_mmap_base h) (vm_init_sp h).
Proof.
  intros h r ->. unfold brk_model_next, brk_maps_next.
  rewrite Z.ltb_irrefl, andb_false_r.
  rewrite brk_grants_query, brk_unmaps_keep. reflexivity.
Qed.

Lemma brk_model_query : forall r m,
  r = vm_brk (m_vmmaps m) ->
  brk_model (Z_to_bv 64 0) r m
  = with_vmmaps
      (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
        (vm_noaccess (m_vmmaps m)) (vm_start_brk (m_vmmaps m)) r
        (vm_limit (m_vmmaps m)) (vm_mmap_base (m_vmmaps m))
        (vm_init_sp (m_vmmaps m))) m.
Proof.
  intros r m ->. unfold brk_model, with_brk_next. cbv zeta.
  rewrite brk_unmaps_keep. cbn [forget_vm_ranges].
  rewrite brk_model_next_query by reflexivity. reflexivity.
Qed.

Lemma brk_r_ok_grow_iff : forall reserved lim s r maps noaccess mb sp req r2,
  (0 < bv_unsigned req)%Z ->
  (bv_unsigned s <= bv_unsigned req)%Z ->
  (bv_unsigned r <= bv_unsigned req)%Z ->
  (brk_r_ok (mkVmMapsFull reserved maps noaccess s r lim mb sp) req r2 <->
   (r2 = req \/ r2 = r)
   /\ brk_grow_ok (mkVmMapsFull reserved maps noaccess s r lim mb sp) req r2 = true).
Proof.
  intros reserved lim s r maps noaccess mb sp req r2 Hpos Hs Hreq.
  unfold brk_r_ok, Mmap.brk_r_ok.
  cbv [vm_model mkModel m_vmmaps m_vm]. cbv zeta.
  assert (E0 : w_is0 req = false).
  { unfold w_is0, bv_eqb.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
    apply Z.eqb_neq. lia. }
  rewrite E0.
  assert (Hmin : (bv_unsigned req <?
                   bv_unsigned (min_brk (mkVmMapsFull reserved maps noaccess s r lim mb sp)))%Z
                 = false).
  { apply Z.ltb_ge. unfold min_brk. cbn [vm_start_brk]. lia. }
  cbn [vmst_maps]. rewrite Hmin. cbn [orb vm_brk].
  rewrite (proj2 (Z.ltb_ge (bv_unsigned req) (bv_unsigned r)) ltac:(lia)).
  rewrite andb_true_iff, orb_true_iff, !bv_eqb_eq. tauto.
Qed.

Lemma T1_iff_T2 : forall reserved lim s (mb sp : word) t bufs r,
  r <> Z_to_bv 64 0 -> (bv_unsigned s <= bv_unsigned r)%Z ->
  (bv_unsigned r + bv_unsigned t < 2 ^ 64)%Z ->
  forall o, T1 reserved lim (bv_unsigned sp - stack_max_size) t bufs r o <->
    (exists r2, brk_r_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2
                /\ T2 (r + t) bufs r2 o).
Proof.
  intros reserved lim s mb sp t bufs r Hr0 Hs Hnw o.
  pose proof (u64_range r) as Hur. pose proof (u64_range t) as Hut.
  pose proof (word_neq0_unsigned r Hr0) as Hur0.
  assert (Huadd : bv_unsigned (r + t) = (bv_unsigned r + bv_unsigned t)%Z)
    by (apply u_add_small; exact Hnw).
  assert (Hwant0 : r + t <> Z_to_bv 64 0).
  { intro He. apply (f_equal bv_unsigned) in He.
    rewrite Huadd in He.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in He. lia. }
  assert (Bridge : forall r2,
             brk_r_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2 <->
             (r2 = r + t \/ r2 = r)
             /\ brk_grow_ok (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t) r2
                = true)
    by (intro r2; apply brk_r_ok_grow_iff with (maps := []) (noaccess := []); lia).
  split.
  - intros [[-> Hcase] | [Hg ->]].
    + 
      assert (Ht0 : t <> Z_to_bv 64 0)
        by (destruct Hcase as [Hc | [Hc | Hc]]; [congruence | lia | exact Hc]).
      pose proof (word_neq0_unsigned t Ht0) as Hut0.
      exists r. split.
      * apply Bridge. split; [right; reflexivity|].
        exact (brk_grow_ok_keep (mkVmMapsFull reserved [] [] s r lim mb sp) (r + t)).
      * right. split; [| reflexivity].
        intro He. apply (f_equal bv_unsigned) in He.
        rewrite Huadd in He. lia.
    + 
      destruct Hg as (_ & _ & Hb).
      exists (r + t). split.
      * apply Bridge. split; [left; reflexivity|].
        destruct (Z.eq_dec (bv_unsigned t) 0) as [Hz | Hz].
        { assert (Ht0 : t = Z_to_bv 64 0)
            by (apply bv_eq; rewrite Hz; reflexivity).
          rewrite Ht0, word_add_0_r.
          exact (brk_grow_ok_keep (mkVmMapsFull reserved [] [] s r lim mb sp) r). }
        destruct Hb as [Hb | Hb];
          [exfalso; apply Hz; rewrite Hb; reflexivity |].
        rewrite brk_grow_ok_grow;
          cbn [vm_brk vm_reserved vm_maps vm_limit vm_live_bytes live_bytes];
          [| exact Hwant0 | lia | lia].
        unfold brk_grow_bytes. cbn [vm_brk].
        rewrite app_nil_r, Huadd, Z.add_0_l.
        exact Hb.
      * left. split; reflexivity.
  - intros (r2 & Hrok & Hb).
    apply Bridge in Hrok. destruct Hrok as (Hcase & Hgrow).
    destruct Hb as [[-> ->] | [Hne ->]].
    + 
      right. split; [| reflexivity].
      split; [exact Hr0 | split; [exact Hnw |]].
      destruct (Z.eq_dec (bv_unsigned t) 0) as [Hz | Hz];
        [left; apply bv_eq; rewrite Hz; reflexivity | right].
      rewrite brk_grow_ok_grow in Hgrow;
        cbn [vm_brk vm_reserved vm_maps vm_limit vm_live_bytes live_bytes] in *;
        [| exact Hwant0 | lia | lia].
      unfold brk_grow_bytes in Hgrow. cbn [vm_brk] in Hgrow.
      rewrite app_nil_r, Huadd, Z.add_0_l in Hgrow.
      exact Hgrow.
    + 
      left. split; [reflexivity |].
      right. right.
      intro Ht0. subst t.
      rewrite word_add_0_r in Hne, Hcase.
      destruct Hcase as [Hc | Hc]; exact (Hne Hc).
Qed.

Lemma T2_fail_iff : forall want bufs r2,
  r2 <> want -> forall o, T2 want bufs r2 o <-> o = ([], Z_to_bv 64 4).
Proof.
  intros want bufs r2 Hne o. unfold T2. tauto.
Qed.

Lemma T2_succ_iff : forall want bufs o,
  T2 want bufs want o <-> o = (bufs, Z_to_bv 64 0).
Proof.
  intros want bufs o. unfold T2. tauto.
Qed.

Section WithSegs.
Variable segs : list Segment.

Inductive to_outcomes : machine_state -> Model -> ((list (list byte) * word) -> Prop) -> Prop :=
| tou_wexit : forall ms model bufs code (U : (list (list byte) * word) -> Prop),
    fd1chan model ->
    to_wallexit segs (Z_to_bv 64 1) bufs code ms ->
    bufs_modeled bufs ->
    (forall o, U o <-> o = (bufs, code)) ->
    to_outcomes ms model U
| tou_step : forall ms ms' model U,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_outcomes ms' model U ->
    to_outcomes ms model U
| tou_brk : forall ms model x8
    (T : SyscallEffect -> Model -> (list (list byte) * word) -> Prop)
    (U : (list (list byte) * word) -> Prop),
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 214%Z ->
    (forall eff model' evs,
       syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
       to_outcomes (advance_past_svc (apply_effect ms eff)) model' (T eff model')) ->
    (forall o, U o <->
       (exists eff model' evs,
          syscall_spec (sys_input segs ms x8) model (Ok eff model' evs)
          /\ T eff model' o)) ->
    to_outcomes ms model U.

Lemma tou_msteps : forall ms ms' model U,
  msteps segs ms ms' -> to_outcomes ms' model U -> to_outcomes ms model U.
Proof.
  intros ms ms' model U H; induction H; [auto|].
  intro Ht. eapply tou_step; eauto.
Qed.

Lemma forget_vm_ranges_frame : forall ranges model,
  m_halted (forget_vm_ranges ranges model) = m_halted model /\
  m_fs (forget_vm_ranges ranges model) = m_fs model /\
  m_fds (forget_vm_ranges ranges model) = m_fds model /\
  (m_vm_lazy model = [] -> m_vm_lazy (forget_vm_ranges ranges model) = []).
Proof.
  induction ranges as [|[a n] ranges IH]; intros model; cbn [forget_vm_ranges].
  - auto.
  - specialize (IH (vm_forget_range (bv_unsigned a)
      (bv_unsigned a + bv_unsigned n) model)).
    destruct IH as (Hhalt & Hfs & Hfds & Hlazy).
    unfold vm_forget_range, with_vm_backing in Hhalt, Hfs, Hfds, Hlazy.
    cbn [m_halted m_fs m_fds m_vm_lazy] in Hhalt, Hfs, Hfds, Hlazy.
    repeat split; try assumption.
    intro Hempty. apply Hlazy. rewrite Hempty. reflexivity.
Qed.

Lemma brk_step_shape : forall ms x8 model eff model' evs,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  bv_unsigned x8 = 214%Z ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  evs = [] /\ m_halted model' = None /\ m_fs model' = m_fs model
  /\ m_fds model' = m_fds model
  /\ m_vm_lazy model' = m_vm_lazy model.
Proof.
  intros ms x8 model eff model' evs Hh Hlazy Hno Hs.
  apply (brk_ok_iff segs ms x8 model eff model' evs Hno) in Hs.
  destruct Hs as (_ & -> & _ & ->).
  unfold brk_model, with_brk_next. cbv zeta.
  destruct (forget_vm_ranges_frame
    (brk_unmaps (eff_ret eff) (vm_brk (m_vmmaps model)))
    (with_vmmaps
      (brk_model_next (m_vmmaps model) (ms_gpr ms 0) (eff_ret eff)) model))
    as (Hhalt & Hfs & Hfds & Hlazy').
  repeat split.
  - rewrite Hhalt. unfold with_vmmaps. cbn [m_halted]. exact Hh.
  - rewrite Hfs. unfold with_vmmaps. reflexivity.
  - rewrite Hfds. unfold with_vmmaps. reflexivity.
  - rewrite Hlazy. apply Hlazy'.
    unfold with_vmmaps. cbn [m_vm_lazy]. exact Hlazy.
Qed.

Lemma sstep_brk_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 214%Z ->
  sstep segs (mkCfg ms model) evs st ->
  exists eff model',
    syscall_spec (sys_input segs ms x8) model (Ok eff model' []) /\
    evs = [] /\
    st = SNext (mkCfg (advance_past_svc (apply_effect ms eff)) model').
Proof.
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hss.
  inversion Hss; subst; try congruence.
  - 
    assert (Hx : x0 = x8) by congruence; subst x0.
    destruct (brk_step_shape ms x8 model eff model' evs Hh Hlazy Hno H3)
      as (He & _ & _ & _ & Hlazy').
    subst evs.
    rewrite (materialize_model_accesses_no_lazy _ _
      (eq_trans Hlazy' Hlazy)) in H7.
    inversion H7; subst model''.
    exists eff, model'; auto.
  - 
    exfalso.
    match goal with
    | Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec)
        as (He & _ & _ & _ & Hlazy'); subst evs0;
      rewrite (materialize_model_accesses_no_lazy _ _ (eq_trans Hlazy' Hlazy)) in Hmat;
      discriminate
    end.
  - 
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hhalt : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec) as (_ & Hm & _ & _);
      congruence
    end.
  - 
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hkill : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (brk_step_shape ms x8 model eff model' evs0 Hh Hlazy Hno Hspec) as (_ & Hm & _ & _);
      assert (Hhn : m_halted model' = None) by congruence;
      rewrite (m_killed_of_m_halted_none _ Hhn) in Hkill; discriminate
    end.
  - 
    exfalso.
    match goal with
    | Hsvc' : ms_svc_pending ms = Some ?x,
      Hspec : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (brk_no_unmodeled segs ms x8 model Hno Hspec)
    end.
Qed.

Definition outcome_trace (fs : Fs.Fs) (o : list (list byte) * word) : list event :=
  wevents (fst o) ++ [ExitEv (snd o) fs].

Definition outcomes_post (fs : Fs.Fs) (U : (list (list byte) * word) -> Prop) : post :=
  fun tr o => exists out, U out /\ tr = outcome_trace fs out /\ exits_with (snd out) tr o.

End WithSegs.

End WithFP1.
