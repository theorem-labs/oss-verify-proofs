(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Asan, with
   offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanPlan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup2_plan_r0_1 : plan :=
  PRun [Symbols.Asan.s___asan_register_globals_p130]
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
  (PRun []
  (PX XMemset []
  (PRun [Symbols.Asan.s_main]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 1 )))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_r1_2 : plan :=
  PRun [Symbols.Asan.s___asan_register_globals_p130]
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
  (PRun []
  (PX XMemset []
  (PRun [Symbols.Asan.s_main]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 2 )))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan : plan :=
  PBump 453
  (PSplit (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 4030
  (startup2_plan_r0_1)
  (startup2_plan_r1_2)).

Definition startup2_plan_ranges : list (Z * nat) := [(Symbols.Asan.s__start_c_p20, 24%nat);
  (Symbols.Asan.s___do_init_p64, 4%nat);
  (Symbols.Asan.s__ZN6__asan19PrintGlobalLocationEPN11__sanitizer20InternalScopedStringERK13__asan_globalb_p11c,
    44%nat);
  (Symbols.Asan.s___asan_register_globals_pc4, 60%nat);
  (Symbols.Asan.s___asan_register_globals_p224, 52%nat);
  (Symbols.Asan.s___asan_register_globals_p374, 56%nat);
  (Symbols.Asan.s___asan_register_globals_p464, 8%nat);
  (Symbols.Asan.s___asan_register_globals_p564, 4%nat);
  (Symbols.Asan.s___asan_register_globals_p694, 8%nat);
  (Symbols.Asan.s___asan_register_globals_p844, 28%nat);
  (Symbols.Asan.s___asan_register_globals_p9a4, 36%nat);
  (Symbols.Asan.s___asan_register_globals_pae4, 36%nat);
  (Symbols.Asan.s___asan_register_globals_pb94, 12%nat);
  (Symbols.Asan.s___asan_register_globals_pbd4, 20%nat);
  (Symbols.Asan.s___asan_unregister_globals_p5c8, 24%nat);
  (Symbols.Asan.s__ZN6__asanL22UnpoisonDynamicGlobalsERN11__sanitizer13IntrusiveListINS_13DynInitGlobalEEEb_p224,
    40%nat);
  (Symbols.Asan.s__ZL18UnpoisonBeforeMainv_p108, 32%nat);
  (Symbols.Asan.s__ZL18UnpoisonBeforeMainv_p198, 16%nat);
  (Symbols.Asan.s__ZL18UnpoisonBeforeMainv_p208, 44%nat);
  (Symbols.Asan.s___asan_after_dynamic_init_p268, 16%nat);
  (Symbols.Asan.s_f_42618, 52%nat);
  (Symbols.Asan.s__ZN6__asan18SetCanPoisonMemoryEb_p8, 32%nat);
  (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p224, 8%nat);
  (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p284, 12%nat);
  (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p364, 16%nat);
  (Symbols.Asan.s__ZN6__asan11AsanTSDInitEPFvPvE_p78, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer24InternalMmapVectorNoCtorIcLb1EE7ReallocEm_pf4, 8%nat);
  (Symbols.Asan.s___asan_init_p8c, 4%nat);
  (Symbols.Asan.s__ZN6__asan20GetMallocContextSizeEv, 48%nat);
  (Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_p110, 16%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread7DestroyEv_p210, 12%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p198, 8%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread9stack_topEv_p34, 12%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv_p3c, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE_pc0,
    24%nat);
  (Symbols.Asan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_pbc, 12%nat);
  (Symbols.Asan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p24, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p28, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_memcmpEPKvS1_m_p30, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer19internal_sigfillsetEPNS_20__sanitizer_sigset_tE_p8, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer10ErrorIsOOMEi_p8, 60%nat);
  (Symbols.Asan.s__ZN11__sanitizer9MmapNamedEPvmiiPKc_p70, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer10UnmapOrDieEPvmb_p4c, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer28MmapAlignedOrDieOnFatalErrorEmmPKc_p220, 60%nat);
  (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p150, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer16MemCpyAccessibleEPvPKvm_p148, 12%nat);
  (Symbols.Asan.s__GLOBAL__sub_I_sanitizer_common_libcdep_cpp_p58, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm, 64%nat);
  (Symbols.Asan.s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm_p120, 32%nat);
  (Symbols.Asan.s__ZN11__sanitizer10StackStore5AllocEmPmS1__p10c, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer10StackStore9UnlockAllEv_p18, 44%nat);
  (Symbols.Asan.s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapINS_6detail12DenseMapPairIjmEEjNS_12DenseMapInfoIS4_EENS3_IS4_jEEEES4_jS6_S7_E18moveFromOldBucketsEPS7_SA__p148,
    20%nat);
  (Symbols.Asan.s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE8GetStatsEv_p168, 84%nat);
  (Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb_p174, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb_p1a4, 48%nat);
  (Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb_p274, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE_p40,
    8%nat);
  (Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE_p70,
    60%nat);
  (Symbols.Asan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_p98, 36%nat);
  (Symbols.Asan.s__ZNK11__sanitizer10StackTrace5PrintEv_pb8, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_p6c, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_pdc, 16%nat);
  (Symbols.Asan.s___asan_default_options, 4%nat);
  (Symbols.Asan.s_asan_module_ctor_pc, 12%nat);
  (Symbols.Asan.s___libc_start_init_p24, 12%nat);
  (Symbols.Asan.s_libc_start_main_stage2_p28, 8%nat);
  (Symbols.Asan.s_memset, 64%nat);
  (Symbols.Asan.s_pthread_getattr_np_p174, 8%nat)]%Z.
