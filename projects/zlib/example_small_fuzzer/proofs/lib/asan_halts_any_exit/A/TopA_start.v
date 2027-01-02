(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start over the launch input ProcInput, the CONFIG_RSEQ flag and the m_channel_reader fact). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/TopA_start.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 117 of its 154 lines of code are new or changed and 183 lines of the source are left out. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_example_small_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec.
Local Instance topa_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import
  ShapeAlg SpinAlg AgentLib AsanAcct AsanAcctImages AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanSound2 AsanPlanImages AsanInit AsanTablesA
  AsanNodesIface AsanNodesMmA AsanNodesMmB SumsAsanClose AsanNodesStartX AsanNodesStartXAsan AsanSmearA AsanHeapSortA AsanStartup.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require R30qAdapt.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require TopLevel.
Ltac2 kr_t_TopA_start () := "C47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg4t_eqI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg5t_nilC47Corelib4Init5Logic3iffC47Corelib4Init5Logic9False_indK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg6t_exitK:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5shape02C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS2WpC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS2sdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg6t_emitK:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5shape03c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_start:holes_onlyC47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes9andb_propI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg6t_alt2I47Corelib4Init5Logic2or00C47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes>Morphisms_Prop?or_iff_morphismC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib4Init5Logic6or_indK47Corelib4Init5Logic2or01K47Corelib4Init5Logic3and01K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5shape04C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS:AxSymExec33AX26edenotC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3lebK:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5shape05K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5shape06C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP9shape_indI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C47Corelib7Classes?RelationClasses>iff_TransitiveI47Corelib4Init9Datatypes3nat00I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS:AxSymExec33AX23env00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg4TSetI:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5shape00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5shape01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP6spiece00C47Corelib7Classes?RelationClasses=iff_ReflexiveI:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS:AxSymExec33AX24expr00K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5shape07I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State;fs_seed_tmpC4ELinuxProcessSemantics?LinuxProcessSem5State:init_modelI:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS5cs_ok00K4ELinuxProcessSemantics?LinuxProcessSem5State9ProcInput01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP4a_ssC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS:AxSymExec33AX26s_regsC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AxSymExec3Sound4AX2S7regs_okC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS:AxSymExec33AX25s_logK47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS2MrC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP2knC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AxSymExec3Sound4AX2S7know_okC4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedK47Corelib4Init9Datatypes6option02C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP4a_fdC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS6fds_okC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP8a_tidsetC4ELinuxProcessSemantics?LinuxProcessSem5State5m_tidC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem3RunAsegments_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP6a_mapsC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS:maps_matchC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5a_yloC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS7hole_okI47Corelib5Lists7ListDef6Forall00I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS4seps00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>BackingAlgebra<model_ivs_wfC47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init9Datatypes3fstK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP6img_loC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP6img_hiC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topC4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS6in_ivsC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP7am_kindC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS8amap_denC46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP7am_baseC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP6am_lenC4ELinuxProcessSemantics?LinuxProcessSem5State9page_baseC4ELinuxProcessSemantics?LinuxProcessSem5State>page_in_rangesC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS9sum_sizesC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP7a_totszC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlacement<ledger_splitI47Corelib4Init5Logic2ex00C4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5a_brkC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanAcct:eager_usedC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP7a_eagerC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS6allowAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanAcct7A_bytesC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP8a_abytesI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanAcct4MInv00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS3hidC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS8in_ghostC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS5in_swK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS9AxSymRun39env_agreeC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS2uEC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS<lazy_in_mapsC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedI46Stdlib5Lists4List5NoDup00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanAcct=page_allowedbK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanAcct4MInv01K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS5cs_ok01C4ELinuxProcessSemantics?LinuxProcessSem5State;mkProcInputC4ELinuxProcessSemantics?LinuxProcessSem5State>default_nofileK4ELinuxProcessSemantics?LinuxProcessSem5State6VaSize02K47Corelib7Numbers7BinNums1Z01I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP6atable00I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP3acs00I4ELinuxProcessSemantics?LinuxProcessSem5State;InputStream00I4ELinuxProcessSemantics?LinuxProcessSem5State8NetQueue00I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS:AxSymExec33AX26sentry00I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP4amap00I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5mkind00K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5mkind03K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5mkind04K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5mkind02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlacement;kHighMemBegC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP5e_sp0C4ELinuxProcessSemantics?LinuxProcessSem5State<sp_window_hiC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeK47Corelib4Init5Logic2eq01I4ELinuxProcessSemantics?LinuxProcessSem5State9ProcInput00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_startCinit_model_vm_limitK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_startEinit_model_eager_usedK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z4of_NC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP7a_entryC4ELinuxProcessSemantics5Riscv7Prelude;bvmap_emptyK45stdpp9bitvector;definitions2bv01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec6regupdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec8wrap_memC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec4mkstK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit2R0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit5FULL0C4ELinuxProcessSemantics?LinuxProcessSem3RunBinit_machine_stateC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec9init_mkstC4ELinuxProcessSemantics?LinuxProcessSem5State7in_argvC4ELinuxProcessSemantics?LinuxProcessSem5State7in_envpC4ELinuxProcessSemantics?LinuxProcessSem5State6in_uidC4ELinuxProcessSemantics?LinuxProcessSem5State8in_hwcapC4ELinuxProcessSemantics?LinuxProcessSem3Run;init_configC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS6cfg_ofI47Corelib7Numbers7BinNums1N00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8PhdrInfo00I4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9EntryDraw00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8PropExec3fx0I4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound>asanreflect_fxK46Stdlib9micromega7EnvRing5PExpr01C4ELinuxProcessSemantics?LinuxProcessSem5StateBsource_alloc_limitC4ELinuxProcessSemantics?LinuxProcessSem5StateBtarget_alloc_limitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit5LIMITC56Stdlib6ZArith6BinInt1Z7le_reflK4ELinuxProcessSemantics?LinuxProcessSem<MemImageType5Image01C4ELinuxProcessSemantics?LinuxProcessSem3Run;valid_entryC4ELinuxProcessSemantics?LinuxProcessSem3RunBvalid_input_eitherC4ELinuxProcessSemantics?LinuxProcessSem5State5in_fsK4ELinuxProcessSemantics?LinuxProcessSem3Run9ExecEntry01C4ELinuxProcessSemantics?LinuxProcessSem3Run:valid_argvC4ELinuxProcessSemantics?LinuxProcessSem3Run:valid_envpC4ELinuxProcessSemantics?LinuxProcessSem2Fs8valid_fsC4ELinuxProcessSemantics?LinuxProcessSem3Run;valid_credsC4ELinuxProcessSemantics?LinuxProcessSem3Run8valid_idC4ELinuxProcessSemantics?LinuxProcessSem5State6in_gidC4ELinuxProcessSemantics?LinuxProcessSem3Run=valid_sigmaskC4ELinuxProcessSemantics?LinuxProcessSem3Run=valid_urandomC4ELinuxProcessSemantics?LinuxProcessSem3Run8valid_spC4ELinuxProcessSemantics?LinuxProcessSem3Run9valid_brkC4ELinuxProcessSemantics?LinuxProcessSem3Run?valid_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem3Run@entry_stack_fitsC47Corelib7Classes9MorphismsDiff_impl_subrelationC4ELinuxProcessSemantics?LinuxProcessSem3Run@valid_entry_sv48C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit5SINV0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit5argH0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit2E0C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP;init_acs_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit3inpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit:init_cs_okc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_start9cs_ok_limc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_start9cs_ok_inpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit:argH0_highC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit;argH0_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit;SINV0_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanInit;SINV0_agreeC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS:holes_stmtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS<AsanNodesMmB?node_exit_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanStartupEasan_node_x_sound_allC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanSound2?node_join_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanStartup9XN0_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanStartup9XE0_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanStartup9XB0_soundC47Corelib7Classes?RelationClasses;reflexivityc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_start=sd_holes_onlyK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS7SpinAlg9srealizes03c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_start<init_cfg_genC4ELinuxProcessSemantics?LinuxProcessSem3Run5en_spC4ELinuxProcessSemantics?LinuxProcessSem3Run6en_brkC4ELinuxProcessSemantics?LinuxProcessSem3Run<en_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem3Run7en_drawI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS7SpinAlg9srealizes00C4ELinuxProcessSemantics?LinuxProcessSem5State;in_image_fsC4ELinuxProcessSemantics?LinuxProcessSem2Fs@fs_keys_relativeC4ELinuxProcessSemantics?LinuxProcessSem5State9in_nofileC4ELinuxProcessSemantics?LinuxProcessSem3Run<valid_nofileC4ELinuxProcessSemantics?LinuxProcessSem3Run;valid_hwcapC4ELinuxProcessSemantics?LinuxProcessSem5State:in_va_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS<AsanNodesMmB>node_sys_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS<AsanNodesMmB?node_brk2_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS<AsanNodesMmB@node_brk2s_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS<AsanNodesMmADnode_mmap2_sound_OBLC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS<AsanNodesMmAEnode_mmapin_sound_OBLC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS<AsanNodesMmAHnode_mprotect2_sound_OBLC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS=AsanPlanSound3APS;check_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages5ASEGSC79OSSVerify4zlibDexample_small_fuzzer6images4Asan1M7init_pcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages3APHI4ELinuxProcessSemantics?LinuxProcessSem5State6VaSize00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanTablesA6ASAN_AC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP3NX0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages<asan_res_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages<asan_hull_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages>asan_shadow_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages<asan_in_hullC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages=asan_res_hullC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages?asan_hull_coverC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanStartup3XN0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanStartup3XE0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanStartup3XB0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages7asan_wxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanTablesA;asan_a_initI4ELinuxProcessSemantics?LinuxProcessSem3Run9ExecEntry00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType5Image00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages>asan_img_factsC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP4CEILI:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8AsanPlan2AP7loopctx00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_start@asan_startup_limc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A:TopA_start?LIMIT_le_target".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Fixpoint holes_only (s : shape) : bool :=
  match s with
  | SHole _ => true
  | SCase _ _ a b => (holes_only a && holes_only b)%bool
  | SAlt2 a b => (holes_only a && holes_only b)%bool
  | _ => false
  end.

Lemma sd_holes_only : forall (HOLES : nat -> env -> Fs.Fs -> TSet) (D : TSet) (E : env) (fs : Fs.Fs) (T : TSet) (s : shape),
  (forall h, t_eq (HOLES h E fs) T) -> holes_only s = true -> t_eq (sd HOLES D E fs s) T.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_start ()) [] "p'0h02Hsh11Hh22trh32H1h42H2h52H3h63IHah73IHbh81ah91bi001bh:1eh;1hh<5lemmah=1sh>1Bh?1Dh@1EhA2H0hB2H4hC2HHhD5HOLEShE2IHhF1ThG2b0hH1chI2fdhJ2fshK3midhL2pshM2s'p;2p;3p;1p;6p;5p;4p;;p;9p-1R0g0000R1p4p710p9P0p1000cp4p710p9P0p1001OR2p4p710p9P0P2p4p7210p9P0P2p4p73110p9P0g001mR0p4p710p9p1002gp4p70p1003Wp4p710R2p8g0045R3p4p70P2p8p1004cp4p7210P2p8p1005Op4p70P2p8g006Ej22Tg007[j39Tg0085j1ITg008Uj6[Tg0091R2j1XTg00:HR4j24Tg00:aj2:Tg00;@j15Tg00;ej1MTg00<Cj2=Tg00<ij3Jj2^Tg00>Aj1ETg00?]j3FTg00A:j50j6;Tg00BWj3Zj2YTg00Coj3CTg00EKj17Tg00Fhj2WTg00GFj3VTg00GiR5j2UTg00HDj2?j3RTg00I\R6j26Tg00J6j3TTP1j4>Tg00JlR1j6STg00K]j2LTg00LIj4NTg00M0l;KTg00Mkj6OTg00NGj3PTg00Naj4QTg00O<j2@Tg00PXj2HTg00R6j2BTg00R`j2ATg00S=j4GTg00TYj1DTg00V5l9]TP0l9\Tg00WSR0f0R7#7g00X3R839p=3f5R9f4R:f3R;f2R<f1R=D0/27p=1A9078p=8p-0R>P4g00XSP9P:P;P<P=P7M9\p=<g00YDR?g00YcR@g00[@RA\3[[g00\VRBf6RCP7P:P;O3/2<^;?%37RDf8REf7RFPCP9P=P:E1[RGX=Bg00^2RH=908RIg00^R#IRJP0PHP0P>P7g00_HRHg00_en0110000020000X:0g00`AP8P=E[RKPH%X=P9P=O1RL'4/:7b1W2122;eW0g00`]R2#3PFPCP9P:P2P;E1[eg00b9R2PKPHg00bW#5#5#5#5#5#5#MRM/=;?JF=PCP=O1'4/:7b1X2J1=M=/^9/2:eX0I%E7#3PEPFPCP9%E=P:E1[eWHg00c<#If:RNf9ROPEPFP=PCE1\DRPPKPHf;RQ?FC9f=RRf<RSPQPNP:D0RT;Z=POP=O1'4/:7b1X2JAFO:;PQPNPOPEP<D0'Y/2FeX0IAC;<=#3PQPNPOPEAC:;<PFE1[eWEXMBWLXI2%7;RU%7='W#8RV%7:RW%7<RX;V7RY%8W%8X'URXP5%39RW%8URUPRPSPQPNPCD0/?T/2OP7%3FRT%3CRZfAR[f@R\f?R]f>R^PNP7E;PRP7O1R_'4fBR`P[P\P]PQP=E;RaP`P[P\P]POP=E;Rb'6P^P=O1Rc/6bRdPaPcP7PbPbP>P4g00dY9T>4RaPbC>ESPcPc1L>cReE<W<POP<P7O2P[P\P]P^PEP7E;/4_Pd16ccP>P>^>>P4P>P>P4P4CNP6P1PcP>P4PaPcC>PbPcP7M;KPcPcPeE<W<PFP=P7O2POP<O1ReP[P\P]P^PND0Rc/2RPEP<O1P`P[P\P]POP^E1P]P<O1Rb/6bRaP\P;O1R4[1644\bP4P4P4P7XB4R>P>P7EOX5aAP447X5bCQbAb1O2O2P[P\P]P^PED0=Rc7/4_eX2JP\P]P^PRPOD0P\P]P^PRPFD0'?/2SeW4W3P=P7O2n2001000000121000000b0W01@;=#3PQPNPOPE1@:<PFE1[eX7PX9BX6GX8Bg00eIPSPQPNPOP=PEE1\DPYPXP5PWPUP0PA1HRE,BM/AFP]P^PRPSPCD0P]P^PRPSP:D0n0100000020000/2QP71H\Q,BM/ANP0P0P0PAP7fDRMfCR^P`P[PQD0PMP^P`P[POD0n0100000020000/2\P7PePFP=O1n0110000020000bGX4ZX3TP=P7O2n2001000000120000000b0X0VP9P:P;P=CG#3PRPSPQPNPCP9P:P<CGPOE1[eW7X9BX6PX8BXK2W:A9088P<P=O1W0%D7#3PEPFPCP9%D=P:E1[eX;?PKPHPEP=O1/4L/:7b1X2J12C;eX0Ig00fgRI#3PFPCP9P:PIP;E1[eP=M9]WCW=XFAXJ3X@@X?AWDo"). Qed.

Lemma init_model_vm_limit : forall res brk0 mbase sp lim inp, vm_limit (m_vmmaps (init_model res brk0 mbase sp lim inp)) = lim.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_start ()) [] "h04brk0h13inph23limh35mbaseh43resh52spp;1p;2g00;@j10Tg00;ej15Tg00hCj12Tg00imj21Tg0085j14Tg02Y[j23Tg00bW#0#0#0#0#0#0#5#2R0/10#4g00b9R1g02Z5f1,31W1W2X50X30X00W4o"). Qed.

Lemma init_model_eager_used : forall res brk0 mbase sp lim lim' inp,
  eager_used (init_model res brk0 mbase sp lim inp) = eager_used (init_model res brk0 mbase sp lim' inp).
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_start ()) [] "h04brk0h13inph23limh34lim'h45mbaseh53resh62spp;1p;2p;6g00;@j10Tg00;ej17Tg00hCj12Tg00imj21Tg0085j16Tg00kGj65Tg01jRj13Tg02Y[j24Tg00bW#0#0#0#0#0#0#7#2R0/10#6g00b9R1g02Z5f6f5f4f3f1f0E5#3,41W1X31W2X60X40X00W5o"). Qed.

Lemma LIMIT_le_target : AsanInit.LIMIT <= target_alloc_limit.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_start ()) [] "h07__arithh14__ffh28__varmaph35__witp;1p;2p;4p;7p;3g014Uj1BTg0085j1ATg02dYj16Tg02`Nj15Tg02`lj1@Tg01Q2j13Tg03IAj24Tg00;@j11Tg02gBj47Tg02gmj78Tg02b:j29Tg02Y[j2?Tg02b\j2>Tg007[j3;Tg02cHj3<Tg02cgj4=Tg01DKj22Tf0R0#1#1p=:%10#1#1#1p=0g02k[R1#B%A1g00b9R1#6%51%@1R2g02i\g02j;R3P3g02j[R3P1g00bW#:#0#0#0#0#0#0#0#0R4#3R5,41g02i5%14#0#3R4,41C7g02k;F81923P0f2R3g00WSR2g00X3R6'?1>03=;26dg02F8f15<1C=b1b2b31254P0b0g03Idg03JeR0'2eg03Kf/20eo"). Qed.

Lemma LIMIT_le_source : AsanInit.LIMIT <= source_alloc_limit.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_start ()) [] "p;1p;2g03M=j11Tg01DKj20Tg03IdR0#1g03Kf/00eo"). Qed.


Local Ltac ts_feed H tac :=
  match type of H with
  | ?P -> _ => let N := fresh "N" in assert (N : P); [ tac | specialize (H N); clear N ]
  end.
Local Ltac ts_close :=
  first [ eassumption | exact asan_wx | exact asan_in_hull | exact asan_res_len | exact asan_res_hull
        | exact asan_hull_ok | exact asan_shadow_ok | exact asan_hull_cover ].

Section StartupGen.

  Variable IT0 : itab.
  Hypothesis IT0_ok : itab_sound ASEGS IT0.
  Variable HS_asan : Z -> nat -> option acs.
  Variable startup_plan : Z -> plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert : forall b : bool,
    check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_asan (rseq_z b)) KC0 BFUEL FUEL None (asan_a_init (rseq_z b))
          (startup_plan (rseq_z b))
    = COk startup_shape.
  Hypothesis Hshape : holes_only startup_shape = true.

  Variable T : list (list byte) -> Fs.Fs -> TSet.
  Hypothesis T_nil : forall argv fs, T argv fs [].
  
  Hypothesis T_holes : forall (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte)) (fs : Fs.Fs)
      (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue) (nof sigm : word) (abt : bool)
      (urnd : InputStream) (kb : KernelBuild) (efn : list byte) (sigdef : bool),
    valid_sp sp -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp argv envp ->
    valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    holes_stmt ASEGS (vdso_segments (recorded_kernel kb) sp mbase) ASAN_A NX0 AsanInit.LIMIT (HS_asan (rseq_z (kb_rseq kb)))
               (SINV0 APH Tgt_example_small_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
                      nof sigm abt urnd kb efn sigdef)
               (argH0 sp rdraw argv envp kb efn)
               (fun _ _ fs' => T argv fs') fs.

  Theorem asan_startup_lim : forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage ASEGS Tgt_example_small_fuzzer_asan.M.init_pc APH) en inp -> valid_input_either inp ->
    srealizes (ASEGS ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
              (init_config (ASEGS ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
                           Tgt_example_small_fuzzer_asan.M.init_pc APH (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)
                           lim inp)
              (T (in_argv inp) (in_fs inp)).
Proof using IT0_ok startup_cert Hshape T_nil T_holes.
  
  intros lim Hlim [sp brk0 mbase rdraw] inp Hv Hi.
  pose proof Hi as (Hva & Hve & Hfs & Hkeys & Hreal & [Huid Hgid] & Hnof & Hsigm & Hhw & Hvasz & Hurnd & Hlaunch
                    & Hrdr & Hsigt & Hkern).
  rewrite (valid_entry_sv48 _ _ _ Hvasz) in Hv.
  destruct Hv as (Hsp & Hbrk & Hmb & Hfit & Hlau).
  destruct inp as [argv envp ifs stdin uid gid groups net nof sigm hw abt vasz urnd tmp kern efn rdr sigdef sigt].
  cbn [in_argv in_envp in_uid in_hwcap in_va_size in_channel_reader in_sigpipe_terminal in_kernel en_sp en_brk
       en_mmap_base en_draw] in *.
  subst vasz rdr sigt.
  rewrite Hkern in Hlaunch, Hlau |- *.
  pose (inp0 := AsanInit.inp argv envp (fs_seed_tmp ifs tmp) stdin uid gid hw groups net nof sigm abt urnd kern efn sigdef).
  pose (VS := vdso_segments (in_kernel inp0) sp mbase).
  assert (Hlaunch0 : valid_launch inp0) by exact Hlaunch.
  assert (Hlau0 : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) inp0) by exact Hlau.
  assert (VSnx : Forall (fun s => seg_executable s = false) VS) by exact (TopLevel.vdso_nonexec (in_kernel inp0) sp mbase).
  assert (VSres : segments_reserved VS = []) by exact (TopLevel.run_segments_reserved [] inp0 sp mbase).
  assert (BOOT : srealizes (ASEGS ++ VS)
                   (init_config (ASEGS ++ VS) Tgt_example_small_fuzzer_asan.M.init_pc APH sp brk0 mbase rdraw lim inp0)
                   (T argv (fs_seed_tmp ifs tmp))); [| exact BOOT].
  unfold inp0.
  pose proof asan_img_facts as IMG.
  pose proof (init_cs_ok ASEGS ASAN_A APH Tgt_example_small_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp
                (fs_seed_tmp ifs tmp) stdin uid gid hw groups net IMG eq_refl Hsp Hbrk Hmb Hva Hve Hfit Huid
                nof sigm abt urnd lim Hlim kern efn sigdef Hlaunch0 Hlau0) as HC.
  pose proof (argH0_high Tgt_example_small_fuzzer_asan.M.init_pc sp rdraw argv envp Hsp Hva kern efn) as AH.
  pose proof (argH0_agree sp rdraw argv envp kern efn) as AA.
  pose proof (SINV0_frame APH Tgt_example_small_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp (fs_seed_tmp ifs tmp)
                stdin uid gid hw groups net nof sigm abt urnd kern efn sigdef) as SF.
  pose proof (SINV0_agree APH Tgt_example_small_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp (fs_seed_tmp ifs tmp)
                stdin uid gid hw groups net nof sigm abt urnd kern efn sigdef) as SA.
  
  pose proof (check_sound ASEGS VS VSnx IT0 IT0_ok ASAN_A NX0 AsanInit.LIMIT (rseq_z (kb_rseq kern)) (HS_asan (rseq_z (kb_rseq kern))) XN0 XE0 XB0
                asan_wx asan_in_hull asan_hull_ok asan_shadow_ok
                (SINV0 APH Tgt_example_small_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp (fs_seed_tmp ifs tmp)
                       stdin uid gid hw groups net nof sigm abt urnd kern efn sigdef)
                (argH0 sp rdraw argv envp kern efn) AH AA SF SA
                (fun _ _ fs' => T argv fs') (fun _ _ _ _ _ => eq_refl) (fun _ _ fs' => T_nil argv fs')
                (fs_seed_tmp ifs tmp) KC0) as CS.
  ts_feed CS ltac:(intros y; eapply AsanNodesMmB.node_sys_sound; ts_close).
  ts_feed CS ltac:(eapply AsanNodesMmB.node_brk2_sound; ts_close).
  ts_feed CS ltac:(eapply AsanNodesMmB.node_brk2s_sound; ts_close).
  ts_feed CS ltac:(eapply node_mmap2_sound_OBL; ts_close).
  ts_feed CS ltac:(intros hole; eapply node_mmapin_sound_OBL; ts_close).
  ts_feed CS ltac:(eapply node_mprotect2_sound_OBL; ts_close).
  ts_feed CS ltac:(eapply AsanNodesMmB.node_exit_sound; ts_close).
  
  ts_feed CS ltac:(exact (asan_node_x_sound_all sp rdraw brk0 argv envp (fs_seed_tmp ifs tmp) Hsp Hva Hve uid hw Hfit mbase
                            (fs_seed_tmp ifs tmp) stdin Tgt_example_small_fuzzer_asan.M.init_pc gid groups net kern nof sigm
                            abt urnd efn sigdef Hlaunch0 Hlau0 _ (fun E M H => H) SF SA VS VSnx)).
  ts_feed CS ltac:(eapply node_join_sound; ts_close).
  ts_feed CS ltac:(apply XN0_sound).
  ts_feed CS ltac:(apply XE0_sound).
  ts_feed CS ltac:(apply XB0_sound).
  ts_feed CS ltac:(exact (T_holes sp rdraw brk0 mbase argv envp (fs_seed_tmp ifs tmp) stdin uid gid hw groups net nof sigm abt
                            urnd kern efn sigdef Hsp Hva Hve Hfit Hlaunch0 Hlau0)).
  pose proof (CS FUEL BFUEL None (startup_plan (rseq_z (kb_rseq kern))) (asan_a_init (rseq_z (kb_rseq kern))) startup_shape
                (startup_cert (kb_rseq kern)) _ _ _ _ t_nil HC I eq_refl) as R.
  
  rewrite (init_cfg_eq_run ASEGS ASAN_A APH Tgt_example_small_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp
             (fs_seed_tmp ifs tmp) stdin uid gid hw groups net eq_refl nof sigm abt urnd lim kern efn sigdef VS VSres).
  eapply srz_conseq; [exact R | apply sd_holes_only; [intros h; apply t_eq_refl | exact Hshape]].
Qed.

  Theorem asan_startup_gen : forall en inp,
    valid_entry (mkImage ASEGS Tgt_example_small_fuzzer_asan.M.init_pc APH) en inp -> valid_input_either inp ->
    srealizes (ASEGS ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
              (init_config (ASEGS ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
                           Tgt_example_small_fuzzer_asan.M.init_pc APH (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)
                           target_alloc_limit inp)
              (T (in_argv inp) (in_fs inp)).
Proof using IT0_ok startup_cert Hshape T_nil T_holes.
  intros en inp Hve Hvi.
  exact (asan_startup_lim target_alloc_limit LIMIT_le_target en inp Hve Hvi).
Qed.
End StartupGen.
