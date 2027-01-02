(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: rec now gives AsanS.t's fields directly: the numbers, then one field per fact,
   each checked by a computation (Link/RecRng.v's rng_ok or le_ok, or eq_refl); the definition vals and the lemma
   vals_ok are removed. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/Rec_Asan.v, SHA-256
   58f5ed102f8f188f7c10d780e186b510d735ea6f0690f5c0e3cd5351889ec209; addresses, sizes and names are this target's; the
   end of the image is a variable or a field, not a number; offsets and lengths of one binary became fields of the
   record, or went to the build's own file; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/Rec_Asan.v,
   SHA-256 a934878d3979a1b0e4ee47688163edc43b09e4d852843e3c4dbd491245081b97; with the module paths and addresses of this
   target. *)
(** The Asan build's AsanS record (generated): each number is a symbol's address or a section's base from the build's
   module of Symbols.v, or a section's base plus an offset read from the binary (a GOT slot, or a code address in
   .text), unless its comment says otherwise. [top] (the end of the image, in whole pages), [x_split], [x_flags],
   [x_fmt_d] and [x_fmt_toobig] stand here as numbers. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Import RecRng.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
Import AsanS.
Open Scope Z_scope.

(** The numbers, then the facts, each fact checked for this build by a computation on the numbers. *)
Definition rec : AsanS.t := {|
  top := mk_top 0x67e000 eq_refl;
  AIA_SIZE := 0x81030 (* a size, not an address *);
  g__ZL7preinit := Symbols.Asan.Sec.s_got + 3424;
  g__ZN11__sanitizer14PageSizeCachedE := Symbols.Asan.Sec.s_got + 64;
  g__ZN11__sanitizer17SanitizerToolNameE := Symbols.Asan.Sec.s_got + 152;
  g__ZN11__sanitizer21common_flags_dont_useE := Symbols.Asan.Sec.s_got + 80;
  g__ZN11__sanitizer22SecondaryAllocatorNameE := Symbols.Asan.Sec.s_got + 72;
  g__ZN11__sanitizer25sealed_report_in_progressE := Symbols.Asan.Sec.s_got + 168;
  g__ZN14__interception11real_memsetE := Symbols.Asan.Sec.s_got + 128;
  g__ZN6__asan10kMidMemBegE := Symbols.Asan.Sec.s_got + 104;
  g__ZN6__asan10kMidMemEndE := Symbols.Asan.Sec.s_got + 112;
  g__ZN6__asan11kHighMemEndE := Symbols.Asan.Sec.s_got + 120;
  g__ZN6__asan21replace_intrin_cachedE := Symbols.Asan.Sec.s_got + 3016;
  g__ZN6__asan28asan_flags_dont_use_directlyE := Symbols.Asan.Sec.s_got + 88;
  g____asan_globals_registered := 0 (* no GOT slot for ___asan_globals_registered in this build *);
  g___asan_shadow_memory_dynamic_address := Symbols.Asan.Sec.s_got + 96;
  g___asan_test_only_reported_buggy_pointer := Symbols.Asan.Sec.s_got + 3072;
  g___cxa_finalize := Symbols.Asan.Sec.s_got + 48;
  g___stack_chk_guard := Symbols.Asan.Sec.s_got + 3376;
  g_stderr := Symbols.Asan.Sec.s_got + 3264;
  g_stdout := Symbols.Asan.Sec.s_got + 3280;
  s_LLVMFuzzerTestOneInput := Symbols.Asan.s_LLVMFuzzerTestOneInput;
  s__Exit := Symbols.Asan.s__Exit;
  s__ZL13printf_commonPvPKcS_ := Symbols.Asan.s__ZL13printf_commonPvPKcS_;
  s__ZL21format_get_value_sizecPKcb := Symbols.Asan.s__ZL21format_get_value_sizecPKcb;
  s__ZL7preinit := Symbols.Asan.s__ZL7preinit;
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
    :=
    Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m;
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_ :=
    Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_;
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ :=
    Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_;
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_
    :=
    Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_;
  s__ZN11__sanitizer10ReportFile5WriteEPKcm := Symbols.Asan.s__ZN11__sanitizer10ReportFile5WriteEPKcm;
  s__ZN11__sanitizer10StackStore5AllocEmPmS1_ := Symbols.Asan.s__ZN11__sanitizer10StackStore5AllocEmPmS1_;
  s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm :=
    Symbols.Asan.s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm;
  s__ZN11__sanitizer10StackTrace12GetCurrentPcEv := Symbols.Asan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv;
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy := Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  s__ZN11__sanitizer11GetPageSizeEv := Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv;
  s__ZN11__sanitizer11mem_is_zeroEPKcm := Symbols.Asan.s__ZN11__sanitizer11mem_is_zeroEPKcm;
  s__ZN11__sanitizer11report_fileE := Symbols.Asan.s__ZN11__sanitizer11report_fileE;
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3_
    :=
    Symbols.Asan.s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3_;
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm
    :=
    Symbols.Asan.s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm;
  s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE :=
    Symbols.Asan.s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE;
  s__ZN11__sanitizer12RunFreeHooksEPv := Symbols.Asan.s__ZN11__sanitizer12RunFreeHooksEPv;
  s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv :=
    Symbols.Asan.s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv;
  s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm :=
    Symbols.Asan.s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm;
  s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE := Symbols.Asan.s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE;
  s__ZN11__sanitizer13internal_mmapEPvmiiiy := Symbols.Asan.s__ZN11__sanitizer13internal_mmapEPvmiiiy;
  s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm :=
    Symbols.Asan.s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm;
  s__ZN11__sanitizer14PageSizeCachedE := Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE;
  s__ZN11__sanitizer14RunMallocHooksEPvm := Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm;
  s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb :=
    Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb;
  s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE :=
    Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE;
  s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy :=
    Symbols.Asan.s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy;
  s__ZN11__sanitizer14internal_atollEPKc := Symbols.Asan.s__ZN11__sanitizer14internal_atollEPKc;
  s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ :=
    Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_;
  s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm :=
    Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm;
  s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv := Symbols.Asan.s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv;
  s__ZN11__sanitizer15internal_memchrEPKvim := Symbols.Asan.s__ZN11__sanitizer15internal_memchrEPKvim;
  s__ZN11__sanitizer15internal_strchrEPKci := Symbols.Asan.s__ZN11__sanitizer15internal_strchrEPKci;
  s__ZN11__sanitizer15internal_strlenEPKc := Symbols.Asan.s__ZN11__sanitizer15internal_strlenEPKc;
  s__ZN11__sanitizer16SetErrnoToENOMEMEv := Symbols.Asan.s__ZN11__sanitizer16SetErrnoToENOMEMEv;
  s__ZN11__sanitizer16internal_iserrorEmPi := Symbols.Asan.s__ZN11__sanitizer16internal_iserrorEmPi;
  s__ZN11__sanitizer16internal_strlcatEPcPKcm := Symbols.Asan.s__ZN11__sanitizer16internal_strlcatEPcPKcm;
  s__ZN11__sanitizer16internal_strnlenEPKcm := Symbols.Asan.s__ZN11__sanitizer16internal_strnlenEPKcm;
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv
    :=
    Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv;
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv
    :=
    Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv;
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
    :=
    Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm;
  s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi := Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi;
  s__ZN11__sanitizer17IncreaseTotalMmapEm := Symbols.Asan.s__ZN11__sanitizer17IncreaseTotalMmapEm;
  s__ZN11__sanitizer17LowLevelAllocator8AllocateEm := Symbols.Asan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm;
  s__ZN11__sanitizer17MonotonicNanoTimeEv := Symbols.Asan.s__ZN11__sanitizer17MonotonicNanoTimeEv;
  s__ZN11__sanitizer17current_verbosityE := Symbols.Asan.s__ZN11__sanitizer17current_verbosityE;
  s__ZN11__sanitizer17internal_snprintfEPcmPKcz := Symbols.Asan.s__ZN11__sanitizer17internal_snprintfEPcmPKcz;
  s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj :=
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj;
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj :=
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj :=
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj;
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj :=
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj;
  s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb :=
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb;
  s__ZN11__sanitizer18IsRssLimitExceededEv := Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv;
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv
    :=
    Symbols.Asan.s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv;
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
    :=
    Symbols.Asan.s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  s__ZN11__sanitizer18internal_allocatorEv := Symbols.Asan.s__ZN11__sanitizer18internal_allocatorEv;
  s__ZN11__sanitizer18internal_sigactionEiPKvPv := Symbols.Asan.s__ZN11__sanitizer18internal_sigactionEiPKvPv;
  s__ZN11__sanitizer19GetHandleSignalModeEi := Symbols.Asan.s__ZN11__sanitizer19GetHandleSignalModeEi;
  s__ZN11__sanitizer19RoundUpToPowerOfTwoEm := Symbols.Asan.s__ZN11__sanitizer19RoundUpToPowerOfTwoEm;
  s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_ :=
    Symbols.Asan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_;
  s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc := Symbols.Asan.s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc;
  s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc :=
    Symbols.Asan.s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
    :=
    Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm;
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
    :=
    Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm;
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
    :=
    Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  s__ZN11__sanitizer20internal_sched_yieldEv := Symbols.Asan.s__ZN11__sanitizer20internal_sched_yieldEv;
  s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc := Symbols.Asan.s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
  s__ZN11__sanitizer21ScopedErrorReportLock4LockEv := Symbols.Asan.s__ZN11__sanitizer21ScopedErrorReportLock4LockEv;
  s__ZN11__sanitizer21common_flags_dont_useE := Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE;
  s__ZN11__sanitizer22AllocatorMayReturnNullEv := Symbols.Asan.s__ZN11__sanitizer22AllocatorMayReturnNullEv;
  s__ZN11__sanitizer22SecondaryAllocatorNameE := Symbols.Asan.s__ZN11__sanitizer22SecondaryAllocatorNameE;
  s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib :=
    Symbols.Asan.s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib;
  s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv := Symbols.Asan.s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv;
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb :=
    Symbols.Asan.s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb;
  s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv := Symbols.Asan.s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv;
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv
    :=
    Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv;
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
    :=
    Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  s__ZN11__sanitizer3DieEv := Symbols.Asan.s__ZN11__sanitizer3DieEv;
  s__ZN11__sanitizer5AbortEv := Symbols.Asan.s__ZN11__sanitizer5AbortEv;
  s__ZN11__sanitizer6PrintfEPKcz := Symbols.Asan.s__ZN11__sanitizer6PrintfEPKcz;
  s__ZN11__sanitizer6ReportEPKcz := Symbols.Asan.s__ZN11__sanitizer6ReportEPKcz;
  s__ZN11__sanitizer8RawWriteEPKc := Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc;
  s__ZN11__sanitizer9Semaphore4PostEj := Symbols.Asan.s__ZN11__sanitizer9Semaphore4PostEj;
  s__ZN11__sanitizer9Semaphore4WaitEv := Symbols.Asan.s__ZN11__sanitizer9Semaphore4WaitEv;
  s__ZN11__sanitizerL10stackStoreE := Symbols.Asan.s__ZN11__sanitizerL10stackStoreE;
  s__ZN11__sanitizerL13MmapFixedImplEmmbPKc := Symbols.Asan.s__ZN11__sanitizerL13MmapFixedImplEmmbPKc;
  s__ZN11__sanitizerL18rss_limit_exceededE := Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE;
  s__ZN11__sanitizerL24internal_allocator_cacheE := Symbols.Asan.s__ZN11__sanitizerL24internal_allocator_cacheE;
  s__ZN11__sanitizerL26internal_alloc_placeholderE := Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE;
  s__ZN11__sanitizerL27internal_allocator_cache_muE := Symbols.Asan.s__ZN11__sanitizerL27internal_allocator_cache_muE;
  s__ZN11__sanitizerL30internal_allocator_initializedE :=
    Symbols.Asan.s__ZN11__sanitizerL30internal_allocator_initializedE;
  s__ZN11__sanitizerL7MFHooksE := Symbols.Asan.s__ZN11__sanitizerL7MFHooksE;
  s__ZN11__sanitizerL8theDepotE := Symbols.Asan.s__ZN11__sanitizerL8theDepotE;
  s__ZN14__interception11real_fwriteE := Symbols.Asan.s__ZN14__interception11real_fwriteE;
  s__ZN14__interception11real_memchrE := Symbols.Asan.s__ZN14__interception11real_memchrE;
  s__ZN14__interception11real_memcpyE := Symbols.Asan.s__ZN14__interception11real_memcpyE;
  s__ZN14__interception11real_memsetE := Symbols.Asan.s__ZN14__interception11real_memsetE;
  s__ZN14__interception12real_strnlenE := Symbols.Asan.s__ZN14__interception12real_strnlenE;
  s__ZN14__interception12real_vprintfE := Symbols.Asan.s__ZN14__interception12real_vprintfE;
  s__ZN14__interception13real_vfprintfE := Symbols.Asan.s__ZN14__interception13real_vfprintfE;
  s__ZN14__interception9real_readE := Symbols.Asan.s__ZN14__interception9real_readE;
  s__ZN6__asan10AsanInitedEv := Symbols.Asan.s__ZN6__asan10AsanInitedEv;
  s__ZN6__asan10AsanTSDGetEv := Symbols.Asan.s__ZN6__asan10AsanTSDGetEv;
  s__ZN6__asan10AsanThread12stack_bottomEv := Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv;
  s__ZN6__asan10AsanThread9stack_topEv := Symbols.Asan.s__ZN6__asan10AsanThread9stack_topEv;
  s__ZN6__asan10kMidMemBegE := Symbols.Asan.s__ZN6__asan10kMidMemBegE;
  s__ZN6__asan10kMidMemEndE := Symbols.Asan.s__ZN6__asan10kMidMemEndE;
  s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan11kHighMemEndE := Symbols.Asan.s__ZN6__asan11kHighMemEndE;
  s__ZN6__asan12ErrorGenericC1Ejmmmmbm := Symbols.Asan.s__ZN6__asan12ErrorGenericC1Ejmmmmbm;
  s__ZN6__asan12PoisonShadowEmmh := Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh;
  s__ZN6__asan15AsanInitFromRtlEv := Symbols.Asan.s__ZN6__asan15AsanInitFromRtlEv;
  s__ZN6__asan15CanPoisonMemoryEv := Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv;
  s__ZN6__asan16GetCurrentThreadEv := Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv;
  s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan18AddressDescriptionC1Emmb := Symbols.Asan.s__ZN6__asan18AddressDescriptionC1Emmb;
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb := Symbols.Asan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb;
  s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j :=
    Symbols.Asan.s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j;
  s__ZN6__asan18TryAsanInitFromRtlEv := Symbols.Asan.s__ZN6__asan18TryAsanInitFromRtlEv;
  s__ZN6__asan18asanThreadRegistryEv := Symbols.Asan.s__ZN6__asan18asanThreadRegistryEv;
  s__ZN6__asan19ScopedInErrorReportD2Ev := Symbols.Asan.s__ZN6__asan19ScopedInErrorReportD2Ev;
  s__ZN6__asan20GetMallocContextSizeEv := Symbols.Asan.s__ZN6__asan20GetMallocContextSizeEv;
  s__ZN6__asan21GetCurrentThreadStatsEv := Symbols.Asan.s__ZN6__asan21GetCurrentThreadStatsEv;
  s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan21replace_intrin_cachedE := Symbols.Asan.s__ZN6__asan21replace_intrin_cachedE;
  s__ZN6__asan22GetCurrentTidOrInvalidEv := Symbols.Asan.s__ZN6__asan22GetCurrentTidOrInvalidEv;
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE :=
    Symbols.Asan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE;
  s__ZN6__asan22PlatformUnpoisonStacksEv := Symbols.Asan.s__ZN6__asan22PlatformUnpoisonStacksEv;
  s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan23IsInterceptorSuppressedEPKc := Symbols.Asan.s__ZN6__asan23IsInterceptorSuppressedEPKc;
  s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_ :=
    Symbols.Asan.s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_;
  s__ZN6__asan24IsODRViolationSuppressedEPKc := Symbols.Asan.s__ZN6__asan24IsODRViolationSuppressedEPKc;
  s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan28asan_flags_dont_use_directlyE := Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE;
  s__ZN6__asan31HaveStackTraceBasedSuppressionsEv := Symbols.Asan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv;
  s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE :=
    Symbols.Asan.s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE;
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE :=
    Symbols.Asan.s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE;
  s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE :=
    Symbols.Asan.s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE;
  s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb :=
    Symbols.Asan.s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb;
  s__ZN6__asan9FakeStack14HandleNoReturnEv := Symbols.Asan.s__ZN6__asan9FakeStack14HandleNoReturnEv;
  s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE :=
    Symbols.Asan.s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE;
  s__ZN6__asanL10RZSize2LogEj := Symbols.Asan.s__ZN6__asanL10RZSize2LogEj;
  s__ZN6__asanL11MemToShadowEm := Symbols.Asan.Sec.s_text + 185068;
  s__ZN6__asanL11asan_initedE := Symbols.Asan.s__ZN6__asanL11asan_initedE;
  s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc := Symbols.Asan.s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc;
  s__ZN6__asanL14tsd_key_initedE := Symbols.Asan.s__ZN6__asanL14tsd_key_initedE;
  s__ZN6__asanL16AsanInitInternalEv := Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv;
  s__ZN6__asanL17can_poison_memoryE := Symbols.Asan.s__ZN6__asanL17can_poison_memoryE;
  s__ZN6__asanL17kSuppressionTypesE := Symbols.Asan.s__ZN6__asanL17kSuppressionTypesE;
  s__ZN6__asanL19malloc_context_sizeE := Symbols.Asan.s__ZN6__asanL19malloc_context_sizeE;
  s__ZN6__asanL20error_message_bufferE := Symbols.Asan.s__ZN6__asanL20error_message_bufferE;
  s__ZN6__asanL20unknown_thread_statsE := Symbols.Asan.s__ZN6__asanL20unknown_thread_statsE;
  s__ZN6__asanL7tsd_keyE := Symbols.Asan.s__ZN6__asanL7tsd_keyE;
  s__ZN6__asanL8instanceE := Symbols.Asan.s__ZN6__asanL8instanceE;
  s__ZN6__lsan20DisabledInThisThreadEv := Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv;
  s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE := Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE;
  s__ZNK11__sanitizer10StackTrace5PrintEv := Symbols.Asan.s__ZNK11__sanitizer10StackTrace5PrintEv;
  s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm :=
    Symbols.Asan.s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm;
  s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm :=
    Symbols.Asan.s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm;
  s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy :=
    Symbols.Asan.s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy;
  s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv
    :=
    Symbols.Asan.s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv;
  s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE :=
    Symbols.Asan.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE;
  s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu :=
    Symbols.Asan.s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu;
  s____asan_globals_registered := Symbols.Asan.s____asan_globals_registered;
  s____environ := Symbols.Asan.s____environ;
  s____errno_location := Symbols.Asan.s____errno_location;
  s____interceptor_fprintf := Symbols.Asan.s____interceptor_fprintf;
  s____interceptor_free := Symbols.Asan.s____interceptor_free;
  s____interceptor_fwrite := Symbols.Asan.s____interceptor_fwrite;
  s____interceptor_malloc := Symbols.Asan.s____interceptor_malloc;
  s____interceptor_memchr := Symbols.Asan.s____interceptor_memchr;
  s____interceptor_memcpy := Symbols.Asan.s____interceptor_memcpy;
  s____interceptor_memset := Symbols.Asan.s____interceptor_memset;
  s____interceptor_read := Symbols.Asan.s____interceptor_read;
  s____interceptor_strnlen := Symbols.Asan.s____interceptor_strnlen;
  s____interceptor_vfprintf := Symbols.Asan.s____interceptor_vfprintf;
  s____interceptor_vprintf := Symbols.Asan.s____interceptor_vprintf;
  s___abort_lock := Symbols.Asan.s___abort_lock;
  s___addtf3 := Symbols.Asan.s___addtf3;
  s___aio_close := Symbols.Asan.s___aio_close;
  s___asan_handle_no_return := Symbols.Asan.s___asan_handle_no_return;
  s___asan_option_detect_stack_use_after_return := Symbols.Asan.s___asan_option_detect_stack_use_after_return;
  s___asan_region_is_poisoned := Symbols.Asan.s___asan_region_is_poisoned;
  s___asan_register_globals := Symbols.Asan.s___asan_register_globals;
  s___asan_report_load1 := Symbols.Asan.s___asan_report_load1;
  s___asan_report_load4 := Symbols.Asan.s___asan_report_load4;
  s___asan_shadow_memory_dynamic_address := Symbols.Asan.s___asan_shadow_memory_dynamic_address;
  s___asan_unregister_elf_globals := Symbols.Asan.s___asan_unregister_elf_globals;
  s___asan_unregister_globals := Symbols.Asan.s___asan_unregister_globals;
  s___assert_fail := Symbols.Asan.s___assert_fail;
  s___cmptf2 := Symbols.Asan.s___cmptf2;
  s___cxa_finalize := Symbols.Asan.s___cxa_finalize;
  s___divtf3 := Symbols.Asan.s___divtf3;
  s___do_fini := Symbols.Asan.s___do_fini;
  s___do_fini___finalized := Symbols.Asan.s___do_fini___finalized;
  s___do_init___initialized := Symbols.Asan.s___do_init___initialized;
  s___dso_handle := Symbols.Asan.s___dso_handle;
  s___extenddftf2 := Symbols.Asan.s___extenddftf2;
  s___fixtfsi := Symbols.Asan.s___fixtfsi;
  s___fixunstfsi := Symbols.Asan.s___fixunstfsi;
  s___floatsitf := Symbols.Asan.s___floatsitf;
  s___floatunsitf := Symbols.Asan.s___floatunsitf;
  s___fpclassifyl := Symbols.Asan.s___fpclassifyl;
  s___funcs_on_exit := Symbols.Asan.s___funcs_on_exit;
  s___fwritex := Symbols.Asan.s___fwritex;
  s___interceptor_trampoline__exit := Symbols.Asan.s___interceptor_trampoline__exit;
  s___interceptor_trampoline_fflush := Symbols.Asan.s___interceptor_trampoline_fflush;
  s___interceptor_trampoline_fprintf := Symbols.Asan.s___interceptor_trampoline_fprintf;
  s___interceptor_trampoline_free := Symbols.Asan.s___interceptor_trampoline_free;
  s___interceptor_trampoline_frexpl := Symbols.Asan.s___interceptor_trampoline_frexpl;
  s___interceptor_trampoline_fwrite := Symbols.Asan.s___interceptor_trampoline_fwrite;
  s___interceptor_trampoline_malloc := Symbols.Asan.s___interceptor_trampoline_malloc;
  s___interceptor_trampoline_memchr := Symbols.Asan.s___interceptor_trampoline_memchr;
  s___interceptor_trampoline_memcpy := Symbols.Asan.s___interceptor_trampoline_memcpy;
  s___interceptor_trampoline_memset := Symbols.Asan.s___interceptor_trampoline_memset;
  s___interceptor_trampoline_read := Symbols.Asan.s___interceptor_trampoline_read;
  s___interceptor_trampoline_strerror := Symbols.Asan.s___interceptor_trampoline_strerror;
  s___interceptor_trampoline_strnlen := Symbols.Asan.s___interceptor_trampoline_strnlen;
  s___interceptor_trampoline_vfprintf := Symbols.Asan.s___interceptor_trampoline_vfprintf;
  s___interceptor_trampoline_vprintf := Symbols.Asan.s___interceptor_trampoline_vprintf;
  s___interceptor_trampoline_wctomb := Symbols.Asan.s___interceptor_trampoline_wctomb;
  s___libc := Symbols.Asan.s___libc;
  s___libc_calloc := Symbols.Asan.s___libc_calloc;
  s___libc_exit_fini := Symbols.Asan.s___libc_exit_fini;
  s___libc_malloc := Symbols.Asan.s___libc_malloc;
  s___libc_start_init := Symbols.Asan.s___libc_start_init;
  s___lock := Symbols.Asan.s___lock;
  s___lockfile := Symbols.Asan.s___lockfile;
  s___lsan_register_root_region := Symbols.Asan.s___lsan_register_root_region;
  s___lsan_unregister_root_region := Symbols.Asan.s___lsan_unregister_root_region;
  s___lseek := Symbols.Asan.s___lseek;
  s___malloc_allzerop := Symbols.Asan.s___malloc_allzerop;
  s___malloc_replaced := Symbols.Asan.s___malloc_replaced;
  s___multf3 := Symbols.Asan.s___multf3;
  s___ofl_lock := Symbols.Asan.s___ofl_lock;
  s___pthread_tsd_main := Symbols.Asan.s___pthread_tsd_main;
  s___sanitizer_cov_dump := Symbols.Asan.s___sanitizer_cov_dump;
  s___sanitizer_dump_coverage := Symbols.Asan.s___sanitizer_dump_coverage;
  s___sanitizer_free_hook := Symbols.Asan.s___sanitizer_free_hook;
  s___sanitizer_ignore_free_hook := Symbols.Asan.s___sanitizer_ignore_free_hook;
  s___sanitizer_internal_memcpy := Symbols.Asan.s___sanitizer_internal_memcpy;
  s___sanitizer_internal_memset := Symbols.Asan.s___sanitizer_internal_memset;
  s___sanitizer_malloc_hook := Symbols.Asan.s___sanitizer_malloc_hook;
  s___signbitl := Symbols.Asan.s___signbitl;
  s___stack_chk_fail_local := Symbols.Asan.s___stack_chk_fail_local;
  s___stack_chk_guard := Symbols.Asan.s___stack_chk_guard;
  s___stderr_used := Symbols.Asan.s___stderr_used;
  s___stdin_used := Symbols.Asan.s___stdin_used;
  s___stdio_close := Symbols.Asan.s___stdio_close;
  s___stdio_exit := Symbols.Asan.s___stdio_exit;
  s___stdio_seek := Symbols.Asan.s___stdio_seek;
  s___stdio_write := Symbols.Asan.s___stdio_write;
  s___stdout_FILE := Symbols.Asan.s___stdout_FILE;
  s___stdout_used := Symbols.Asan.s___stdout_used;
  s___stdout_write := Symbols.Asan.s___stdout_write;
  s___subtf3 := Symbols.Asan.s___subtf3;
  s___syscall_cp := Symbols.Asan.s___syscall_cp;
  s___syscall_ret := Symbols.Asan.s___syscall_ret;
  s___towrite := Symbols.Asan.s___towrite;
  s___unlock := Symbols.Asan.s___unlock;
  s___unlockfile := Symbols.Asan.s___unlockfile;
  s_abort := Symbols.Asan.s_abort;
  s_adler32 := Symbols.Asan.s_adler32;
  s_adler32_z := Symbols.Asan.s_adler32_z;
  s_allow_after_dynamic_init := Symbols.Asan.s_allow_after_dynamic_init;
  s_asan_module_dtor := Symbols.Asan.s_asan_module_dtor;
  s_atexit := Symbols.Asan.s_atexit;
  s_call := Symbols.Asan.s_call;
  s_close := Symbols.Asan.s_close;
  s_crc32 := Symbols.Asan.s_crc32;
  s_crc32_z := Symbols.Asan.s_crc32_z;
  s_crc_braid_table := Symbols.Asan.s_crc_braid_table;
  s_crc_table := Symbols.Asan.s_crc_table;
  s_emit_printf := Symbols.Asan.s_emit_printf;
  s_exit := Symbols.Asan.s_exit;
  s_exit_exit_lock := Symbols.Asan.s_exit_exit_lock;
  s_finished_atexit := Symbols.Asan.s_finished_atexit;
  s_fmt_fp := Symbols.Asan.s_fmt_fp;
  s_fwrite := Symbols.Asan.s_fwrite;
  s_libc_start_main_stage2 := Symbols.Asan.s_libc_start_main_stage2;
  s_main := Symbols.Asan.s_main;
  s_memchr := Symbols.Asan.s_memchr;
  s_memcpy := Symbols.Asan.s_memcpy;
  s_memset := Symbols.Asan.s_memset;
  s_oft_argc := Symbols.Asan.s_oft_argc;
  s_oft_exit_guard := Symbols.Asan.s_oft_exit_guard;
  s_oft_in_callback := Symbols.Asan.s_oft_in_callback;
  s_open := Symbols.Asan.s_open;
  s_pad := Symbols.Asan.s_pad;
  s_pop_arg := Symbols.Asan.s_pop_arg;
  s_printf_core := Symbols.Asan.s_printf_core;
  s_read := Symbols.Asan.s_read;
  s_read_stage := Symbols.Asan.s_read_stage;
  s_scalbn := Symbols.Asan.s_scalbn;
  s_states := Symbols.Asan.s_states;
  s_strnlen := Symbols.Asan.s_strnlen;
  s_target_alloc_count := Symbols.Asan.s_target_alloc_count;
  s_target_alloc_init := Symbols.Asan.s_target_alloc_init;
  s_target_run := Symbols.Asan.s_target_run;
  s_target_run_initialized := Symbols.Asan.s_target_run_initialized;
  s_vfprintf := Symbols.Asan.s_vfprintf;
  s_vprintf := Symbols.Asan.s_vprintf;
  s_xdigits := Symbols.Asan.s_xdigits;
  x_bss := Symbols.Asan.Sec.s_bss;
  x_fini_array := Symbols.Asan.Sec.s_fini_array;
  x_got := Symbols.Asan.Sec.s_got;
  x_rodata := Symbols.Asan.Sec.s_rodata;
  x_split := 0xcc000;
  x_flags := 0x10cad;
  x_fmt_d := 0x14bf6;
  x_fmt_toobig := 0x1a4f6;
  g__ZL7preinit_rng := rng_ok _ eq_refl;
  g__ZN11__sanitizer14PageSizeCachedE_rng := rng_ok _ eq_refl;
  g__ZN11__sanitizer17SanitizerToolNameE_rng := rng_ok _ eq_refl;
  g__ZN11__sanitizer21common_flags_dont_useE_rng := rng_ok _ eq_refl;
  g__ZN11__sanitizer22SecondaryAllocatorNameE_rng := rng_ok _ eq_refl;
  g__ZN11__sanitizer25sealed_report_in_progressE_rng := rng_ok _ eq_refl;
  g__ZN14__interception11real_memsetE_rng := rng_ok _ eq_refl;
  g__ZN6__asan10kMidMemBegE_rng := rng_ok _ eq_refl;
  g__ZN6__asan10kMidMemEndE_rng := rng_ok _ eq_refl;
  g__ZN6__asan11kHighMemEndE_rng := rng_ok _ eq_refl;
  g__ZN6__asan21replace_intrin_cachedE_rng := rng_ok _ eq_refl;
  g__ZN6__asan28asan_flags_dont_use_directlyE_rng := rng_ok _ eq_refl;
  g___asan_shadow_memory_dynamic_address_rng := rng_ok _ eq_refl;
  g___asan_test_only_reported_buggy_pointer_rng := rng_ok _ eq_refl;
  g___cxa_finalize_rng := rng_ok _ eq_refl;
  g___stack_chk_guard_rng := rng_ok _ eq_refl;
  g_stderr_rng := rng_ok _ eq_refl;
  g_stdout_rng := rng_ok _ eq_refl;
  s_LLVMFuzzerTestOneInput_rng := rng_ok _ eq_refl;
  s__Exit_rng := rng_ok _ eq_refl;
  s__ZL13printf_commonPvPKcS__rng := rng_ok _ eq_refl;
  s__ZL21format_get_value_sizecPKcb_rng := rng_ok _ eq_refl;
  s__ZL7preinit_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2__rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2__rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer10ReportFile5WriteEPKcm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer10StackStore5AllocEmPmS1__rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer10StackTrace12GetCurrentPcEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer11GetPageSizeEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer11report_fileE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3__rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE_rng :=
    rng_ok _ eq_refl;
  s__ZN11__sanitizer12RunFreeHooksEPv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer13internal_mmapEPvmiiiy_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer14PageSizeCachedE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer14RunMallocHooksEPvm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer14internal_atollEPKc_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3__rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer15internal_memchrEPKvim_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer15internal_strchrEPKci_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer15internal_strlenEPKc_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer16SetErrnoToENOMEMEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer16internal_iserrorEmPi_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer16internal_strlcatEPcPKcm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer16internal_strnlenEPKcm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer17IncreaseTotalMmapEm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer17MonotonicNanoTimeEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer17current_verbosityE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer17internal_snprintfEPcmPKcz_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer18IsRssLimitExceededEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer18internal_allocatorEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer18internal_sigactionEiPKvPv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer19GetHandleSignalModeEi_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer19RoundUpToPowerOfTwoEm_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0__rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer20internal_sched_yieldEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer21ScopedErrorReportLock4LockEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer21common_flags_dont_useE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer22AllocatorMayReturnNullEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer22SecondaryAllocatorNameE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m_rng
    := rng_ok _ eq_refl;
  s__ZN11__sanitizer3DieEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer5AbortEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer6PrintfEPKcz_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer6ReportEPKcz_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer8RawWriteEPKc_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer9Semaphore4PostEj_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizer9Semaphore4WaitEv_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL10stackStoreE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL13MmapFixedImplEmmbPKc_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL18rss_limit_exceededE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL24internal_allocator_cacheE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL26internal_alloc_placeholderE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL27internal_allocator_cache_muE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL30internal_allocator_initializedE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL7MFHooksE_rng := rng_ok _ eq_refl;
  s__ZN11__sanitizerL8theDepotE_rng := rng_ok _ eq_refl;
  s__ZN14__interception11real_fwriteE_rng := rng_ok _ eq_refl;
  s__ZN14__interception11real_memchrE_rng := rng_ok _ eq_refl;
  s__ZN14__interception11real_memcpyE_rng := rng_ok _ eq_refl;
  s__ZN14__interception11real_memsetE_rng := rng_ok _ eq_refl;
  s__ZN14__interception12real_strnlenE_rng := rng_ok _ eq_refl;
  s__ZN14__interception12real_vprintfE_rng := rng_ok _ eq_refl;
  s__ZN14__interception13real_vfprintfE_rng := rng_ok _ eq_refl;
  s__ZN14__interception9real_readE_rng := rng_ok _ eq_refl;
  s__ZN6__asan10AsanInitedEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan10AsanTSDGetEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan10AsanThread12stack_bottomEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan10AsanThread9stack_topEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan10kMidMemBegE_rng := rng_ok _ eq_refl;
  s__ZN6__asan10kMidMemEndE_rng := rng_ok _ eq_refl;
  s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan11kHighMemEndE_rng := rng_ok _ eq_refl;
  s__ZN6__asan12ErrorGenericC1Ejmmmmbm_rng := rng_ok _ eq_refl;
  s__ZN6__asan12PoisonShadowEmmh_rng := rng_ok _ eq_refl;
  s__ZN6__asan15AsanInitFromRtlEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan15CanPoisonMemoryEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan16GetCurrentThreadEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan18AddressDescriptionC1Emmb_rng := rng_ok _ eq_refl;
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb_rng := rng_ok _ eq_refl;
  s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j_rng := rng_ok _ eq_refl;
  s__ZN6__asan18TryAsanInitFromRtlEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan18asanThreadRegistryEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan19ScopedInErrorReportD2Ev_rng := rng_ok _ eq_refl;
  s__ZN6__asan20GetMallocContextSizeEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan21GetCurrentThreadStatsEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan21replace_intrin_cachedE_rng := rng_ok _ eq_refl;
  s__ZN6__asan22GetCurrentTidOrInvalidEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan22PlatformUnpoisonStacksEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan23IsInterceptorSuppressedEPKc_rng := rng_ok _ eq_refl;
  s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3__rng := rng_ok _ eq_refl;
  s__ZN6__asan24IsODRViolationSuppressedEPKc_rng := rng_ok _ eq_refl;
  s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan28asan_flags_dont_use_directlyE_rng := rng_ok _ eq_refl;
  s__ZN6__asan31HaveStackTraceBasedSuppressionsEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _
    eq_refl;
  s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_rng := rng_ok _ eq_refl;
  s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE_rng := rng_ok _ eq_refl;
  s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_rng := rng_ok _ eq_refl;
  s__ZN6__asan9FakeStack14HandleNoReturnEv_rng := rng_ok _ eq_refl;
  s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL10RZSize2LogEj_rng := rng_ok _ eq_refl;
  s__ZN6__asanL11MemToShadowEm_rng := rng_ok _ eq_refl;
  s__ZN6__asanL11asan_initedE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc_rng := rng_ok _ eq_refl;
  s__ZN6__asanL14tsd_key_initedE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL16AsanInitInternalEv_rng := rng_ok _ eq_refl;
  s__ZN6__asanL17can_poison_memoryE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL17kSuppressionTypesE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL19malloc_context_sizeE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL20error_message_bufferE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL20unknown_thread_statsE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL7tsd_keyE_rng := rng_ok _ eq_refl;
  s__ZN6__asanL8instanceE_rng := rng_ok _ eq_refl;
  s__ZN6__lsan20DisabledInThisThreadEv_rng := rng_ok _ eq_refl;
  s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE_rng := rng_ok _ eq_refl;
  s__ZNK11__sanitizer10StackTrace5PrintEv_rng := rng_ok _ eq_refl;
  s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm_rng :=
    rng_ok _ eq_refl;
  s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm_rng := rng_ok _ eq_refl;
  s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy_rng := rng_ok _ eq_refl;
  s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv_rng
    := rng_ok _ eq_refl;
  s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE_rng := rng_ok _ eq_refl;
  s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu_rng := rng_ok _ eq_refl;
  s____asan_globals_registered_rng := rng_ok _ eq_refl;
  s____environ_rng := rng_ok _ eq_refl;
  s____errno_location_rng := rng_ok _ eq_refl;
  s____interceptor_fprintf_rng := rng_ok _ eq_refl;
  s____interceptor_free_rng := rng_ok _ eq_refl;
  s____interceptor_fwrite_rng := rng_ok _ eq_refl;
  s____interceptor_malloc_rng := rng_ok _ eq_refl;
  s____interceptor_memchr_rng := rng_ok _ eq_refl;
  s____interceptor_memcpy_rng := rng_ok _ eq_refl;
  s____interceptor_memset_rng := rng_ok _ eq_refl;
  s____interceptor_read_rng := rng_ok _ eq_refl;
  s____interceptor_strnlen_rng := rng_ok _ eq_refl;
  s____interceptor_vfprintf_rng := rng_ok _ eq_refl;
  s____interceptor_vprintf_rng := rng_ok _ eq_refl;
  s___abort_lock_rng := rng_ok _ eq_refl;
  s___addtf3_rng := rng_ok _ eq_refl;
  s___aio_close_rng := rng_ok _ eq_refl;
  s___asan_handle_no_return_rng := rng_ok _ eq_refl;
  s___asan_option_detect_stack_use_after_return_rng := rng_ok _ eq_refl;
  s___asan_region_is_poisoned_rng := rng_ok _ eq_refl;
  s___asan_register_globals_rng := rng_ok _ eq_refl;
  s___asan_report_load1_rng := rng_ok _ eq_refl;
  s___asan_report_load4_rng := rng_ok _ eq_refl;
  s___asan_shadow_memory_dynamic_address_rng := rng_ok _ eq_refl;
  s___asan_unregister_elf_globals_rng := rng_ok _ eq_refl;
  s___asan_unregister_globals_rng := rng_ok _ eq_refl;
  s___assert_fail_rng := rng_ok _ eq_refl;
  s___cmptf2_rng := rng_ok _ eq_refl;
  s___cxa_finalize_rng := rng_ok _ eq_refl;
  s___divtf3_rng := rng_ok _ eq_refl;
  s___do_fini_rng := rng_ok _ eq_refl;
  s___do_fini___finalized_rng := rng_ok _ eq_refl;
  s___do_init___initialized_rng := rng_ok _ eq_refl;
  s___dso_handle_rng := rng_ok _ eq_refl;
  s___extenddftf2_rng := rng_ok _ eq_refl;
  s___fixtfsi_rng := rng_ok _ eq_refl;
  s___fixunstfsi_rng := rng_ok _ eq_refl;
  s___floatsitf_rng := rng_ok _ eq_refl;
  s___floatunsitf_rng := rng_ok _ eq_refl;
  s___fpclassifyl_rng := rng_ok _ eq_refl;
  s___funcs_on_exit_rng := rng_ok _ eq_refl;
  s___fwritex_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline__exit_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_fflush_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_fprintf_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_free_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_frexpl_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_fwrite_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_malloc_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_memchr_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_memcpy_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_memset_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_read_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_strerror_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_strnlen_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_vfprintf_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_vprintf_rng := rng_ok _ eq_refl;
  s___interceptor_trampoline_wctomb_rng := rng_ok _ eq_refl;
  s___libc_rng := rng_ok _ eq_refl;
  s___libc_calloc_rng := rng_ok _ eq_refl;
  s___libc_exit_fini_rng := rng_ok _ eq_refl;
  s___libc_malloc_rng := rng_ok _ eq_refl;
  s___libc_start_init_rng := rng_ok _ eq_refl;
  s___lock_rng := rng_ok _ eq_refl;
  s___lockfile_rng := rng_ok _ eq_refl;
  s___lsan_register_root_region_rng := rng_ok _ eq_refl;
  s___lsan_unregister_root_region_rng := rng_ok _ eq_refl;
  s___lseek_rng := rng_ok _ eq_refl;
  s___malloc_allzerop_rng := rng_ok _ eq_refl;
  s___malloc_replaced_rng := rng_ok _ eq_refl;
  s___multf3_rng := rng_ok _ eq_refl;
  s___ofl_lock_rng := rng_ok _ eq_refl;
  s___pthread_tsd_main_rng := rng_ok _ eq_refl;
  s___sanitizer_cov_dump_rng := rng_ok _ eq_refl;
  s___sanitizer_dump_coverage_rng := rng_ok _ eq_refl;
  s___sanitizer_free_hook_rng := rng_ok _ eq_refl;
  s___sanitizer_ignore_free_hook_rng := rng_ok _ eq_refl;
  s___sanitizer_internal_memcpy_rng := rng_ok _ eq_refl;
  s___sanitizer_internal_memset_rng := rng_ok _ eq_refl;
  s___sanitizer_malloc_hook_rng := rng_ok _ eq_refl;
  s___signbitl_rng := rng_ok _ eq_refl;
  s___stack_chk_fail_local_rng := rng_ok _ eq_refl;
  s___stack_chk_guard_rng := rng_ok _ eq_refl;
  s___stderr_used_rng := rng_ok _ eq_refl;
  s___stdin_used_rng := rng_ok _ eq_refl;
  s___stdio_close_rng := rng_ok _ eq_refl;
  s___stdio_exit_rng := rng_ok _ eq_refl;
  s___stdio_seek_rng := rng_ok _ eq_refl;
  s___stdio_write_rng := rng_ok _ eq_refl;
  s___stdout_FILE_rng := rng_ok _ eq_refl;
  s___stdout_used_rng := rng_ok _ eq_refl;
  s___stdout_write_rng := rng_ok _ eq_refl;
  s___subtf3_rng := rng_ok _ eq_refl;
  s___syscall_cp_rng := rng_ok _ eq_refl;
  s___syscall_ret_rng := rng_ok _ eq_refl;
  s___towrite_rng := rng_ok _ eq_refl;
  s___unlock_rng := rng_ok _ eq_refl;
  s___unlockfile_rng := rng_ok _ eq_refl;
  s_abort_rng := rng_ok _ eq_refl;
  s_adler32_rng := rng_ok _ eq_refl;
  s_adler32_z_rng := rng_ok _ eq_refl;
  s_allow_after_dynamic_init_rng := rng_ok _ eq_refl;
  s_asan_module_dtor_rng := rng_ok _ eq_refl;
  s_atexit_rng := rng_ok _ eq_refl;
  s_call_rng := rng_ok _ eq_refl;
  s_close_rng := rng_ok _ eq_refl;
  s_crc32_rng := rng_ok _ eq_refl;
  s_crc32_z_rng := rng_ok _ eq_refl;
  s_crc_braid_table_rng := rng_ok _ eq_refl;
  s_crc_table_rng := rng_ok _ eq_refl;
  s_emit_printf_rng := rng_ok _ eq_refl;
  s_exit_rng := rng_ok _ eq_refl;
  s_exit_exit_lock_rng := rng_ok _ eq_refl;
  s_finished_atexit_rng := rng_ok _ eq_refl;
  s_fmt_fp_rng := rng_ok _ eq_refl;
  s_fwrite_rng := rng_ok _ eq_refl;
  s_libc_start_main_stage2_rng := rng_ok _ eq_refl;
  s_main_rng := rng_ok _ eq_refl;
  s_memchr_rng := rng_ok _ eq_refl;
  s_memcpy_rng := rng_ok _ eq_refl;
  s_memset_rng := rng_ok _ eq_refl;
  s_oft_argc_rng := rng_ok _ eq_refl;
  s_oft_exit_guard_rng := rng_ok _ eq_refl;
  s_oft_in_callback_rng := rng_ok _ eq_refl;
  s_open_rng := rng_ok _ eq_refl;
  s_pad_rng := rng_ok _ eq_refl;
  s_pop_arg_rng := rng_ok _ eq_refl;
  s_printf_core_rng := rng_ok _ eq_refl;
  s_read_rng := rng_ok _ eq_refl;
  s_read_stage_rng := rng_ok _ eq_refl;
  s_scalbn_rng := rng_ok _ eq_refl;
  s_states_rng := rng_ok _ eq_refl;
  s_strnlen_rng := rng_ok _ eq_refl;
  s_target_alloc_count_rng := rng_ok _ eq_refl;
  s_target_alloc_init_rng := rng_ok _ eq_refl;
  s_target_run_rng := rng_ok _ eq_refl;
  s_target_run_initialized_rng := rng_ok _ eq_refl;
  s_vfprintf_rng := rng_ok _ eq_refl;
  s_vprintf_rng := rng_ok _ eq_refl;
  s_xdigits_rng := rng_ok _ eq_refl;
  x_bss_rng := rng_ok _ eq_refl;
  x_fini_array_rng := rng_ok _ eq_refl;
  x_got_rng := rng_ok _ eq_refl;
  x_rodata_rng := rng_ok _ eq_refl;
  f_ALSAN_TLSOFF_rng := rng_ok _ eq_refl;
  f_AQUAR_Q_rng := rng_ok _ eq_refl;
  f_ATP_rng := rng_ok _ eq_refl;
  f_ATP88_rng := rng_ok _ eq_refl;
  g__ZN11__sanitizer14PageSizeCachedE_le_s__ZN6__asanL8instanceE := le_ok _ _ eq_refl;
  g___stack_chk_guard_le_s___stack_chk_guard := le_ok _ _ eq_refl;
  s__ZN11__sanitizerL26internal_alloc_placeholderE_le_s_read_stage := le_ok _ _ eq_refl;
  s__ZN14__interception11real_memcpyE_le_s__ZN6__asanL8instanceE := le_ok _ _ eq_refl;
  s__ZN6__asanL11asan_initedE_le_s__ZN11__sanitizerL26internal_alloc_placeholderE := le_ok _ _ eq_refl;
  f_s__ZN6__asanL8instanceE_le_ATP88 := le_ok _ _ eq_refl;
  s__ZN6__asanL8instanceE_le_s__ZN11__sanitizer14PageSizeCachedE := le_ok _ _ eq_refl;
  s__ZN6__asanL8instanceE_le_s__ZN11__sanitizer21common_flags_dont_useE := le_ok _ _ eq_refl;
  s__ZN6__asanL8instanceE_le_s__ZN6__asan11kHighMemEndE := le_ok _ _ eq_refl;
  s__ZN6__asanL8instanceE_le_s__ZN6__asanL17can_poison_memoryE := le_ok _ _ eq_refl;
  s__ZN6__asanL8instanceE_le_s___asan_shadow_memory_dynamic_address := le_ok _ _ eq_refl;
  s__ZN6__asanL8instanceE_le_s___pthread_tsd_main := le_ok _ _ eq_refl;
  s___asan_shadow_memory_dynamic_address_le_s__ZN11__sanitizerL26internal_alloc_placeholderE := le_ok _ _ eq_refl;
  g__ZN11__sanitizer14PageSizeCachedE_eq_g__ZN11__sanitizer21common_flags_dont_useE := eq_refl;
  g__ZN11__sanitizer14PageSizeCachedE_eq_g__ZN11__sanitizer22SecondaryAllocatorNameE := eq_refl;
  g__ZN11__sanitizer14PageSizeCachedE_eq_g__ZN14__interception11real_memsetE := eq_refl;
  g__ZN11__sanitizer21common_flags_dont_useE_eq_g__ZN14__interception11real_memsetE := eq_refl;
  g__ZN11__sanitizer21common_flags_dont_useE_eq_g__ZN6__asan28asan_flags_dont_use_directlyE := eq_refl;
  s__ZN11__sanitizerL7MFHooksE_eq_s__ZN11__sanitizer21common_flags_dont_useE := eq_refl;
  s__ZN14__interception11real_memcpyE_eq_s__ZN11__sanitizer22SecondaryAllocatorNameE := eq_refl;
  s__ZN14__interception11real_memcpyE_eq_s__ZN14__interception11real_memsetE := eq_refl;
  s__ZN6__asan11kHighMemEndE_eq_s__ZN6__asan10kMidMemBegE := eq_refl;
  s__ZN6__asan11kHighMemEndE_eq_s__ZN6__asan10kMidMemEndE := eq_refl;
  s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan10kMidMemBegE := eq_refl;
  s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan10kMidMemEndE := eq_refl;
  s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan11kHighMemEndE := eq_refl;
  s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan21replace_intrin_cachedE := eq_refl;
  s__ZN6__asanL14tsd_key_initedE_eq_s__ZN6__asanL7tsd_keyE := eq_refl;
  s__ZN6__asanL17can_poison_memoryE_eq_s__ZN6__asanL14tsd_key_initedE := eq_refl;
  s__ZN6__asanL17can_poison_memoryE_eq_s__ZN6__asanL7tsd_keyE := eq_refl;
  f_AQUAR_Q_al := eq_refl;
  s__ZN6__asanL8instanceE_al := eq_refl
|}.
