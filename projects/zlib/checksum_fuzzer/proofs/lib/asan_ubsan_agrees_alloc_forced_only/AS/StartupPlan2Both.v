(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanPlan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup2_plan_both_r0_1 : plan :=
  PRun [Symbols.AsanUbsan.s___asan_register_globals_p130]
  (PJoin e_sp0 (-2280) 8
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun [Symbols.AsanUbsan.s_main]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 1 )))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_both_r1_2 : plan :=
  PRun [Symbols.AsanUbsan.s___asan_register_globals_p130]
  (PJoin e_sp0 (-2280) 8
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun [Symbols.AsanUbsan.s_main]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 2 )))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_both : plan :=
  PBump 453
  (PSplit (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 4030
  (startup2_plan_both_r0_1)
  (startup2_plan_both_r1_2)).

Definition startup2_plan_both_ranges : list (Z * nat) := [(Symbols.AsanUbsan.s__start_c_p24, 20%nat);
  (Symbols.AsanUbsan.s___do_init_p58, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan19PrintGlobalLocationEPN11__sanitizer20InternalScopedStringERK13__asan_globalb_p120,
    44%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_pc8, 60%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_p228, 52%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_p378, 36%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_p418, 28%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_p568, 4%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_p688, 12%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_p848, 28%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_p9a8, 32%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_pae8, 36%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_pb88, 16%nat);
  (Symbols.AsanUbsan.s___asan_register_globals_pbd8, 20%nat);
  (Symbols.AsanUbsan.s___asan_register_elf_globals, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL22UnpoisonDynamicGlobalsERN11__sanitizer13IntrusiveListINS_13DynInitGlobalEEEb_p228,
    40%nat);
  (Symbols.AsanUbsan.s__ZL18UnpoisonBeforeMainv_pfc, 36%nat);
  (Symbols.AsanUbsan.s__ZL18UnpoisonBeforeMainv_p19c, 16%nat);
  (Symbols.AsanUbsan.s__ZL18UnpoisonBeforeMainv_p20c, 44%nat);
  (Symbols.AsanUbsan.s___asan_after_dynamic_init_p26c, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E18moveFromOldBucketsEPSC_SF__p148,
    56%nat);
  (Symbols.AsanUbsan.s__ZN6__asan18SetCanPoisonMemoryEb_pc, 32%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p228, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p278, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p368, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanTSDGetEv, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24InternalMmapVectorNoCtorIcLb1EE7ReallocEm_pf8, 8%nat);
  (Symbols.AsanUbsan.s___asan_init_p90, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan20SetMallocContextSizeEj_p4, 52%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_p114, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread7DestroyEv_p214, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p19c, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread9stack_topEv_p38, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread12stack_bottomEv_p40, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE_pc4,
    24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_pc0, 12%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p28, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_memcmpEPKvS1_m_p34, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_iserrorEmPi, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer9MmapOrDieEmPKcb, 56%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10UnmapOrDieEPvmb, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10UnmapOrDieEPvmb_p50, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer28MmapAlignedOrDieOnFatalErrorEmmPKc_p224, 56%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer13SignalContext8DescribeEv_p30, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p144, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16MemCpyAccessibleEPvPKvm_p14c, 12%nat);
  (Symbols.AsanUbsan.s__GLOBAL__sub_I_sanitizer_common_libcdep_cpp_p5c, 4%nat);
  (Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119WriteModuleCoverageEPcPKcPKmm_p130, 68%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10StackStore5AllocEmPmS1_, 32%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10StackStore5AllocEmPmS1__p100, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10StackStore9UnlockAllEv_p1c, 40%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy, 20%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE8GetStatsEv_p16c, 84%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb_p178,
    4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb_p1a8,
    44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb_p278,
    4%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy_pa8,
    28%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE_p74,
    60%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10StackTrace20GetNextInstructionPcEm_p54, 28%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_p9c, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_pfc, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_p70, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_pe0, 16%nat);
  (Symbols.AsanUbsan.s___asan_default_options_p4, 4%nat);
  (Symbols.AsanUbsan.s_asan_module_ctor_pc, 12%nat);
  (Symbols.AsanUbsan.s___libc_start_init_p1c, 12%nat);
  (Symbols.AsanUbsan.s_libc_start_main_stage2_p30, 8%nat);
  (Symbols.AsanUbsan.s_memcpy_p3fc, 64%nat);
  (Symbols.AsanUbsan.s_pthread_getattr_np_p16c, 12%nat)]%Z.
