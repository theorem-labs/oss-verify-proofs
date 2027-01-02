(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: t now holds each number and each fact as a field: the 341 definitions that read a
   number from raw and the 369 lemmas that gave a fact for any S : t are removed, each now a field of t with the same
   name and type; the records raw and facts, the definition rng and the lemma rng_ok are removed; rng and rng_ok now
   abbreviate those of Link/RecRng.v; the new Local Notation in_img x means 0x10000 <= x /\ x + 0x1000 <= 0x5f7000; the
   6 lemmas on ALSAN_TLSOFF, AQUAR_Q, ATP and ATP88 now take their facts from the f_ fields of t. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/AsanS.v, SHA-256
   cdae441675178311f6643f9a79adbe24ef4d0b30834361bebbf149df1bc80804; the end of the image is a variable or a field, not
   a number; offsets and lengths of one binary became fields of the record, or went to the build's own file; comments
   added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/AsanS.v, SHA-256
   9a388938bfc8513f21d6359616ff9430f1050b6cfffe528a25783ccf980f8459; with the module paths of this target. *)
(** * The symbol record of the asan family (generated)

    The fields for symbols (not every symbol of the programs has one, and not every field is read in this library):
    [s_<name>] a function's or object's address, [g_<name>] the GOT slot that holds <name>'s address, [x_<section>] a
    section's base ([x_split] the end of the read-only segments, the others a read-only string). Then one field per
    fact: [<name>_rng] (the address and the 0x1000 bytes after it lie in 0x10000 .. img_top; for [s___pthread_tsd_main]
    the address and 0x800 bytes), [<x>_le_<y>] (an order), [<x>_eq_<y>] (an equation: x + c = y in every build) and
    [<x>_al] (an alignment). A build's record (Link/Rec_<Build>.v) fills each number from that build's module of
    Symbols.v (a symbol's address, a section's base, or a section's base plus an offset) unless a comment of the record
    or its header says otherwise, and each fact by a computation on the numbers. A contract or a walk reads a field as
    [AsanS.<field> SY]. [AIA_SIZE]: the size of the sanitizer's internal allocator (its object,
    internal_alloc_placeholder, is 16 bytes larger); a build's record gives the number. [ALSAN_TLSOFF]: a name for
    [x_got + 3256]. [AQUAR_Q]: a name for [s__ZN6__asanL8instanceE + 728]. [ATP]: a name for [s____environ + 208].
    [ATP88]: a name for [s____environ + 120]. A fact on one of these names is the field [f_<fact>], stated with the sum;
    the lemma <fact> states it with the name. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require RecRng.
Import ListNotations.
Open Scope Z_scope.

Module AsanS.
  Local Notation in_img T x := (0x10000 <= x /\ x + 0x1000 <= @img_top T) (only parsing).
  Abbreviation rng := (RecRng.rng 0x1000) (only parsing).
  Abbreviation rng_ok := RecRng.rng_ok (only parsing).
  Record t := mk {
    top : imgTopT;
    AIA_SIZE : Z;
    g__ZL7preinit : Z;
    g__ZN11__sanitizer14PageSizeCachedE : Z;
    g__ZN11__sanitizer17SanitizerToolNameE : Z;
    g__ZN11__sanitizer21common_flags_dont_useE : Z;
    g__ZN11__sanitizer22SecondaryAllocatorNameE : Z;
    g__ZN11__sanitizer25sealed_report_in_progressE : Z;
    g__ZN14__interception11real_memsetE : Z;
    g__ZN6__asan10kMidMemBegE : Z;
    g__ZN6__asan10kMidMemEndE : Z;
    g__ZN6__asan11kHighMemEndE : Z;
    g__ZN6__asan21replace_intrin_cachedE : Z;
    g__ZN6__asan28asan_flags_dont_use_directlyE : Z;
    g____asan_globals_registered : Z;
    g___asan_shadow_memory_dynamic_address : Z;
    g___asan_test_only_reported_buggy_pointer : Z;
    g___cxa_finalize : Z;
    g___stack_chk_guard : Z;
    g_stderr : Z;
    g_stdout : Z;
    s_LLVMFuzzerTestOneInput : Z;
    s__Exit : Z;
    s__ZL13printf_commonPvPKcS_ : Z;
    s__ZL21format_get_value_sizecPKcb : Z;
    s__ZL7preinit : Z;
    s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      : Z;
    s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_ :
      Z;
    s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ : Z;
    s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_
      : Z;
    s__ZN11__sanitizer10ReportFile5WriteEPKcm : Z;
    s__ZN11__sanitizer10StackStore5AllocEmPmS1_ : Z;
    s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm : Z;
    s__ZN11__sanitizer10StackTrace12GetCurrentPcEv : Z;
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z;
    s__ZN11__sanitizer11GetPageSizeEv : Z;
    s__ZN11__sanitizer11mem_is_zeroEPKcm : Z;
    s__ZN11__sanitizer11report_fileE : Z;
    s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3_
      : Z;
    s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm
      : Z;
    s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE : Z;
    s__ZN11__sanitizer12RunFreeHooksEPv : Z;
    s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv : Z;
    s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm :
      Z;
    s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE : Z;
    s__ZN11__sanitizer13internal_mmapEPvmiiiy : Z;
    s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm : Z;
    s__ZN11__sanitizer14PageSizeCachedE : Z;
    s__ZN11__sanitizer14RunMallocHooksEPvm : Z;
    s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb : Z;
    s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE : Z;
    s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy : Z;
    s__ZN11__sanitizer14internal_atollEPKc : Z;
    s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ : Z;
    s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm : Z;
    s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv : Z;
    s__ZN11__sanitizer15internal_memchrEPKvim : Z;
    s__ZN11__sanitizer15internal_strchrEPKci : Z;
    s__ZN11__sanitizer15internal_strlenEPKc : Z;
    s__ZN11__sanitizer16SetErrnoToENOMEMEv : Z;
    s__ZN11__sanitizer16internal_iserrorEmPi : Z;
    s__ZN11__sanitizer16internal_strlcatEPcPKcm : Z;
    s__ZN11__sanitizer16internal_strnlenEPKcm : Z;
    s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv
      : Z;
    s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv
      : Z;
    s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
      : Z;
    s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi : Z;
    s__ZN11__sanitizer17IncreaseTotalMmapEm : Z;
    s__ZN11__sanitizer17LowLevelAllocator8AllocateEm : Z;
    s__ZN11__sanitizer17MonotonicNanoTimeEv : Z;
    s__ZN11__sanitizer17current_verbosityE : Z;
    s__ZN11__sanitizer17internal_snprintfEPcmPKcz : Z;
    s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj : Z;
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj : Z;
    s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj : Z;
    s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj : Z;
    s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb : Z;
    s__ZN11__sanitizer18IsRssLimitExceededEv : Z;
    s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv
      : Z;
    s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
      : Z;
    s__ZN11__sanitizer18internal_allocatorEv : Z;
    s__ZN11__sanitizer18internal_sigactionEiPKvPv : Z;
    s__ZN11__sanitizer19GetHandleSignalModeEi : Z;
    s__ZN11__sanitizer19RoundUpToPowerOfTwoEm : Z;
    s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_ : Z;
    s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc : Z;
    s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc : Z;
    s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
      : Z;
    s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
      : Z;
    s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
      : Z;
    s__ZN11__sanitizer20internal_sched_yieldEv : Z;
    s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc : Z;
    s__ZN11__sanitizer21ScopedErrorReportLock4LockEv : Z;
    s__ZN11__sanitizer21common_flags_dont_useE : Z;
    s__ZN11__sanitizer22AllocatorMayReturnNullEv : Z;
    s__ZN11__sanitizer22SecondaryAllocatorNameE : Z;
    s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib : Z;
    s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv : Z;
    s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb : Z;
    s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv : Z;
    s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv
      : Z;
    s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
      : Z;
    s__ZN11__sanitizer3DieEv : Z;
    s__ZN11__sanitizer5AbortEv : Z;
    s__ZN11__sanitizer6PrintfEPKcz : Z;
    s__ZN11__sanitizer6ReportEPKcz : Z;
    s__ZN11__sanitizer8RawWriteEPKc : Z;
    s__ZN11__sanitizer9Semaphore4PostEj : Z;
    s__ZN11__sanitizer9Semaphore4WaitEv : Z;
    s__ZN11__sanitizerL10stackStoreE : Z;
    s__ZN11__sanitizerL13MmapFixedImplEmmbPKc : Z;
    s__ZN11__sanitizerL18rss_limit_exceededE : Z;
    s__ZN11__sanitizerL24internal_allocator_cacheE : Z;
    s__ZN11__sanitizerL26internal_alloc_placeholderE : Z;
    s__ZN11__sanitizerL27internal_allocator_cache_muE : Z;
    s__ZN11__sanitizerL30internal_allocator_initializedE : Z;
    s__ZN11__sanitizerL7MFHooksE : Z;
    s__ZN11__sanitizerL8theDepotE : Z;
    s__ZN14__interception11real_fwriteE : Z;
    s__ZN14__interception11real_memchrE : Z;
    s__ZN14__interception11real_memcpyE : Z;
    s__ZN14__interception11real_memsetE : Z;
    s__ZN14__interception12real_strnlenE : Z;
    s__ZN14__interception12real_vprintfE : Z;
    s__ZN14__interception13real_vfprintfE : Z;
    s__ZN14__interception9real_readE : Z;
    s__ZN6__asan10AsanInitedEv : Z;
    s__ZN6__asan10AsanTSDGetEv : Z;
    s__ZN6__asan10AsanThread12stack_bottomEv : Z;
    s__ZN6__asan10AsanThread9stack_topEv : Z;
    s__ZN6__asan10kMidMemBegE : Z;
    s__ZN6__asan10kMidMemEndE : Z;
    s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan11kHighMemEndE : Z;
    s__ZN6__asan12ErrorGenericC1Ejmmmmbm : Z;
    s__ZN6__asan12PoisonShadowEmmh : Z;
    s__ZN6__asan15AsanInitFromRtlEv : Z;
    s__ZN6__asan15CanPoisonMemoryEv : Z;
    s__ZN6__asan16GetCurrentThreadEv : Z;
    s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan18AddressDescriptionC1Emmb : Z;
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z;
    s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j : Z;
    s__ZN6__asan18TryAsanInitFromRtlEv : Z;
    s__ZN6__asan18asanThreadRegistryEv : Z;
    s__ZN6__asan19ScopedInErrorReportD2Ev : Z;
    s__ZN6__asan20GetMallocContextSizeEv : Z;
    s__ZN6__asan21GetCurrentThreadStatsEv : Z;
    s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan21replace_intrin_cachedE : Z;
    s__ZN6__asan22GetCurrentTidOrInvalidEv : Z;
    s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE : Z;
    s__ZN6__asan22PlatformUnpoisonStacksEv : Z;
    s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan23IsInterceptorSuppressedEPKc : Z;
    s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_ : Z;
    s__ZN6__asan24IsODRViolationSuppressedEPKc : Z;
    s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan28asan_flags_dont_use_directlyE : Z;
    s__ZN6__asan31HaveStackTraceBasedSuppressionsEv : Z;
    s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE : Z;
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE : Z;
    s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE : Z;
    s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb : Z;
    s__ZN6__asan9FakeStack14HandleNoReturnEv : Z;
    s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE : Z;
    s__ZN6__asanL10RZSize2LogEj : Z;
    s__ZN6__asanL11MemToShadowEm : Z;
    s__ZN6__asanL11asan_initedE : Z;
    s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc : Z;
    s__ZN6__asanL14tsd_key_initedE : Z;
    s__ZN6__asanL16AsanInitInternalEv : Z;
    s__ZN6__asanL17can_poison_memoryE : Z;
    s__ZN6__asanL17kSuppressionTypesE : Z;
    s__ZN6__asanL19malloc_context_sizeE : Z;
    s__ZN6__asanL20error_message_bufferE : Z;
    s__ZN6__asanL20unknown_thread_statsE : Z;
    s__ZN6__asanL7tsd_keyE : Z;
    s__ZN6__asanL8instanceE : Z;
    s__ZN6__lsan20DisabledInThisThreadEv : Z;
    s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE : Z;
    s__ZNK11__sanitizer10StackTrace5PrintEv : Z;
    s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm : Z;
    s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm : Z;
    s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy : Z;
    s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv
      : Z;
    s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE : Z;
    s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu : Z;
    s____asan_globals_registered : Z;
    s____environ : Z;
    s____errno_location : Z;
    s____interceptor_fprintf : Z;
    s____interceptor_free : Z;
    s____interceptor_fwrite : Z;
    s____interceptor_malloc : Z;
    s____interceptor_memchr : Z;
    s____interceptor_memcpy : Z;
    s____interceptor_memset : Z;
    s____interceptor_read : Z;
    s____interceptor_strnlen : Z;
    s____interceptor_vfprintf : Z;
    s____interceptor_vprintf : Z;
    s___abort_lock : Z;
    s___addtf3 : Z;
    s___aio_close : Z;
    s___asan_handle_no_return : Z;
    s___asan_option_detect_stack_use_after_return : Z;
    s___asan_region_is_poisoned : Z;
    s___asan_register_globals : Z;
    s___asan_report_load1 : Z;
    s___asan_report_load4 : Z;
    s___asan_shadow_memory_dynamic_address : Z;
    s___asan_unregister_elf_globals : Z;
    s___asan_unregister_globals : Z;
    s___assert_fail : Z;
    s___cmptf2 : Z;
    s___cxa_finalize : Z;
    s___divtf3 : Z;
    s___do_fini : Z;
    s___do_fini___finalized : Z;
    s___do_init___initialized : Z;
    s___dso_handle : Z;
    s___extenddftf2 : Z;
    s___fixtfsi : Z;
    s___fixunstfsi : Z;
    s___floatsitf : Z;
    s___floatunsitf : Z;
    s___fpclassifyl : Z;
    s___funcs_on_exit : Z;
    s___fwritex : Z;
    s___interceptor_trampoline__exit : Z;
    s___interceptor_trampoline_fflush : Z;
    s___interceptor_trampoline_fprintf : Z;
    s___interceptor_trampoline_free : Z;
    s___interceptor_trampoline_frexpl : Z;
    s___interceptor_trampoline_fwrite : Z;
    s___interceptor_trampoline_malloc : Z;
    s___interceptor_trampoline_memchr : Z;
    s___interceptor_trampoline_memcpy : Z;
    s___interceptor_trampoline_memset : Z;
    s___interceptor_trampoline_read : Z;
    s___interceptor_trampoline_strerror : Z;
    s___interceptor_trampoline_strnlen : Z;
    s___interceptor_trampoline_vfprintf : Z;
    s___interceptor_trampoline_vprintf : Z;
    s___interceptor_trampoline_wctomb : Z;
    s___libc : Z;
    s___libc_calloc : Z;
    s___libc_exit_fini : Z;
    s___libc_malloc : Z;
    s___libc_start_init : Z;
    s___lock : Z;
    s___lockfile : Z;
    s___lsan_register_root_region : Z;
    s___lsan_unregister_root_region : Z;
    s___lseek : Z;
    s___malloc_allzerop : Z;
    s___malloc_replaced : Z;
    s___multf3 : Z;
    s___ofl_lock : Z;
    s___pthread_tsd_main : Z;
    s___sanitizer_cov_dump : Z;
    s___sanitizer_dump_coverage : Z;
    s___sanitizer_free_hook : Z;
    s___sanitizer_ignore_free_hook : Z;
    s___sanitizer_internal_memcpy : Z;
    s___sanitizer_internal_memset : Z;
    s___sanitizer_malloc_hook : Z;
    s___signbitl : Z;
    s___stack_chk_fail_local : Z;
    s___stack_chk_guard : Z;
    s___stderr_used : Z;
    s___stdin_used : Z;
    s___stdio_close : Z;
    s___stdio_exit : Z;
    s___stdio_seek : Z;
    s___stdio_write : Z;
    s___stdout_FILE : Z;
    s___stdout_used : Z;
    s___stdout_write : Z;
    s___subtf3 : Z;
    s___syscall_cp : Z;
    s___syscall_ret : Z;
    s___towrite : Z;
    s___unlock : Z;
    s___unlockfile : Z;
    s_abort : Z;
    s_adler32 : Z;
    s_adler32_z : Z;
    s_allow_after_dynamic_init : Z;
    s_asan_module_dtor : Z;
    s_atexit : Z;
    s_call : Z;
    s_close : Z;
    s_crc32 : Z;
    s_crc32_z : Z;
    s_crc_braid_table : Z;
    s_crc_table : Z;
    s_emit_printf : Z;
    s_exit : Z;
    s_exit_exit_lock : Z;
    s_finished_atexit : Z;
    s_fmt_fp : Z;
    s_fwrite : Z;
    s_libc_start_main_stage2 : Z;
    s_main : Z;
    s_memchr : Z;
    s_memcpy : Z;
    s_memset : Z;
    s_oft_argc : Z;
    s_oft_exit_guard : Z;
    s_oft_in_callback : Z;
    s_open : Z;
    s_pad : Z;
    s_pop_arg : Z;
    s_printf_core : Z;
    s_read : Z;
    s_read_stage : Z;
    s_scalbn : Z;
    s_states : Z;
    s_strnlen : Z;
    s_target_alloc_count : Z;
    s_target_alloc_init : Z;
    s_target_run : Z;
    s_target_run_initialized : Z;
    s_vfprintf : Z;
    s_vprintf : Z;
    s_xdigits : Z;
    x_bss : Z;
    x_fini_array : Z;
    x_got : Z;
    x_rodata : Z;
    x_split : Z;
    x_flags : Z;
    x_fmt_d : Z;
    x_fmt_toobig : Z;
    g__ZL7preinit_rng : in_img top g__ZL7preinit;
    g__ZN11__sanitizer14PageSizeCachedE_rng : in_img top g__ZN11__sanitizer14PageSizeCachedE;
    g__ZN11__sanitizer17SanitizerToolNameE_rng : in_img top g__ZN11__sanitizer17SanitizerToolNameE;
    g__ZN11__sanitizer21common_flags_dont_useE_rng : in_img top g__ZN11__sanitizer21common_flags_dont_useE;
    g__ZN11__sanitizer22SecondaryAllocatorNameE_rng : in_img top g__ZN11__sanitizer22SecondaryAllocatorNameE;
    g__ZN11__sanitizer25sealed_report_in_progressE_rng : in_img top g__ZN11__sanitizer25sealed_report_in_progressE;
    g__ZN14__interception11real_memsetE_rng : in_img top g__ZN14__interception11real_memsetE;
    g__ZN6__asan10kMidMemBegE_rng : in_img top g__ZN6__asan10kMidMemBegE;
    g__ZN6__asan10kMidMemEndE_rng : in_img top g__ZN6__asan10kMidMemEndE;
    g__ZN6__asan11kHighMemEndE_rng : in_img top g__ZN6__asan11kHighMemEndE;
    g__ZN6__asan21replace_intrin_cachedE_rng : in_img top g__ZN6__asan21replace_intrin_cachedE;
    g__ZN6__asan28asan_flags_dont_use_directlyE_rng : in_img top g__ZN6__asan28asan_flags_dont_use_directlyE;
    g___asan_shadow_memory_dynamic_address_rng : in_img top g___asan_shadow_memory_dynamic_address;
    g___asan_test_only_reported_buggy_pointer_rng : in_img top g___asan_test_only_reported_buggy_pointer;
    g___cxa_finalize_rng : in_img top g___cxa_finalize;
    g___stack_chk_guard_rng : in_img top g___stack_chk_guard;
    g_stderr_rng : in_img top g_stderr;
    g_stdout_rng : in_img top g_stdout;
    s_LLVMFuzzerTestOneInput_rng : in_img top s_LLVMFuzzerTestOneInput;
    s__Exit_rng : in_img top s__Exit;
    s__ZL13printf_commonPvPKcS__rng : in_img top s__ZL13printf_commonPvPKcS_;
    s__ZL21format_get_value_sizecPKcb_rng : in_img top s__ZL21format_get_value_sizecPKcb;
    s__ZL7preinit_rng : in_img top s__ZL7preinit;
    s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_rng
      : in_img top
      s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m;
    s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__rng
      : in_img top
      s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_;
    s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2__rng : in_img top
      s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_;
    s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2__rng
      : in_img top
      s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_;
    s__ZN11__sanitizer10ReportFile5WriteEPKcm_rng : in_img top s__ZN11__sanitizer10ReportFile5WriteEPKcm;
    s__ZN11__sanitizer10StackStore5AllocEmPmS1__rng : in_img top s__ZN11__sanitizer10StackStore5AllocEmPmS1_;
    s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm_rng : in_img top
      s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm;
    s__ZN11__sanitizer10StackTrace12GetCurrentPcEv_rng : in_img top s__ZN11__sanitizer10StackTrace12GetCurrentPcEv;
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rng : in_img top s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
    s__ZN11__sanitizer11GetPageSizeEv_rng : in_img top s__ZN11__sanitizer11GetPageSizeEv;
    s__ZN11__sanitizer11mem_is_zeroEPKcm_rng : in_img top s__ZN11__sanitizer11mem_is_zeroEPKcm;
    s__ZN11__sanitizer11report_fileE_rng : in_img top s__ZN11__sanitizer11report_fileE;
    s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3__rng
      : in_img top
      s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3_;
    s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm_rng
      : in_img top
      s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm;
    s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE_rng
      : in_img top
      s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE;
    s__ZN11__sanitizer12RunFreeHooksEPv_rng : in_img top s__ZN11__sanitizer12RunFreeHooksEPv;
    s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv_rng : in_img top
      s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv;
    s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm_rng
      : in_img top
      s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm;
    s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE_rng : in_img top
      s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE;
    s__ZN11__sanitizer13internal_mmapEPvmiiiy_rng : in_img top s__ZN11__sanitizer13internal_mmapEPvmiiiy;
    s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm_rng : in_img top
      s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm;
    s__ZN11__sanitizer14PageSizeCachedE_rng : in_img top s__ZN11__sanitizer14PageSizeCachedE;
    s__ZN11__sanitizer14RunMallocHooksEPvm_rng : in_img top s__ZN11__sanitizer14RunMallocHooksEPvm;
    s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb_rng : in_img top
      s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb;
    s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE_rng : in_img top
      s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE;
    s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy_rng : in_img top
      s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy;
    s__ZN11__sanitizer14internal_atollEPKc_rng : in_img top s__ZN11__sanitizer14internal_atollEPKc;
    s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3__rng : in_img top
      s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_;
    s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_rng : in_img top
      s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm;
    s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv_rng : in_img top s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv;
    s__ZN11__sanitizer15internal_memchrEPKvim_rng : in_img top s__ZN11__sanitizer15internal_memchrEPKvim;
    s__ZN11__sanitizer15internal_strchrEPKci_rng : in_img top s__ZN11__sanitizer15internal_strchrEPKci;
    s__ZN11__sanitizer15internal_strlenEPKc_rng : in_img top s__ZN11__sanitizer15internal_strlenEPKc;
    s__ZN11__sanitizer16SetErrnoToENOMEMEv_rng : in_img top s__ZN11__sanitizer16SetErrnoToENOMEMEv;
    s__ZN11__sanitizer16internal_iserrorEmPi_rng : in_img top s__ZN11__sanitizer16internal_iserrorEmPi;
    s__ZN11__sanitizer16internal_strlcatEPcPKcm_rng : in_img top s__ZN11__sanitizer16internal_strlcatEPcPKcm;
    s__ZN11__sanitizer16internal_strnlenEPKcm_rng : in_img top s__ZN11__sanitizer16internal_strnlenEPKcm;
    s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv_rng
      : in_img top
      s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv;
    s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv_rng
      : in_img top
      s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv;
    s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_rng
      : in_img top
      s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm;
    s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_rng : in_img top s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi;
    s__ZN11__sanitizer17IncreaseTotalMmapEm_rng : in_img top s__ZN11__sanitizer17IncreaseTotalMmapEm;
    s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_rng : in_img top s__ZN11__sanitizer17LowLevelAllocator8AllocateEm;
    s__ZN11__sanitizer17MonotonicNanoTimeEv_rng : in_img top s__ZN11__sanitizer17MonotonicNanoTimeEv;
    s__ZN11__sanitizer17current_verbosityE_rng : in_img top s__ZN11__sanitizer17current_verbosityE;
    s__ZN11__sanitizer17internal_snprintfEPcmPKcz_rng : in_img top s__ZN11__sanitizer17internal_snprintfEPcmPKcz;
    s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_rng : in_img top
      s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj;
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_rng : in_img top
      s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj_rng : in_img top
      s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj;
    s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj_rng : in_img top
      s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj;
    s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_rng : in_img top
      s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb;
    s__ZN11__sanitizer18IsRssLimitExceededEv_rng : in_img top s__ZN11__sanitizer18IsRssLimitExceededEv;
    s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv_rng
      : in_img top
      s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv;
    s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm_rng
      : in_img top
      s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
    s__ZN11__sanitizer18internal_allocatorEv_rng : in_img top s__ZN11__sanitizer18internal_allocatorEv;
    s__ZN11__sanitizer18internal_sigactionEiPKvPv_rng : in_img top s__ZN11__sanitizer18internal_sigactionEiPKvPv;
    s__ZN11__sanitizer19GetHandleSignalModeEi_rng : in_img top s__ZN11__sanitizer19GetHandleSignalModeEi;
    s__ZN11__sanitizer19RoundUpToPowerOfTwoEm_rng : in_img top s__ZN11__sanitizer19RoundUpToPowerOfTwoEm;
    s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0__rng : in_img top
      s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_;
    s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc_rng : in_img top
      s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc;
    s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc_rng : in_img top
      s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
    s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm_rng
      : in_img top
      s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm;
    s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_rng
      : in_img top
      s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm;
    s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm_rng
      : in_img top
      s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
    s__ZN11__sanitizer20internal_sched_yieldEv_rng : in_img top s__ZN11__sanitizer20internal_sched_yieldEv;
    s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc_rng : in_img top s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc;
    s__ZN11__sanitizer21ScopedErrorReportLock4LockEv_rng : in_img top s__ZN11__sanitizer21ScopedErrorReportLock4LockEv;
    s__ZN11__sanitizer21common_flags_dont_useE_rng : in_img top s__ZN11__sanitizer21common_flags_dont_useE;
    s__ZN11__sanitizer22AllocatorMayReturnNullEv_rng : in_img top s__ZN11__sanitizer22AllocatorMayReturnNullEv;
    s__ZN11__sanitizer22SecondaryAllocatorNameE_rng : in_img top s__ZN11__sanitizer22SecondaryAllocatorNameE;
    s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib_rng : in_img top
      s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib;
    s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv_rng : in_img top s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv;
    s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb_rng : in_img top
      s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb;
    s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv_rng : in_img top s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv;
    s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv_rng
      : in_img top
      s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv;
    s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m_rng
      : in_img top
      s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
    s__ZN11__sanitizer3DieEv_rng : in_img top s__ZN11__sanitizer3DieEv;
    s__ZN11__sanitizer5AbortEv_rng : in_img top s__ZN11__sanitizer5AbortEv;
    s__ZN11__sanitizer6PrintfEPKcz_rng : in_img top s__ZN11__sanitizer6PrintfEPKcz;
    s__ZN11__sanitizer6ReportEPKcz_rng : in_img top s__ZN11__sanitizer6ReportEPKcz;
    s__ZN11__sanitizer8RawWriteEPKc_rng : in_img top s__ZN11__sanitizer8RawWriteEPKc;
    s__ZN11__sanitizer9Semaphore4PostEj_rng : in_img top s__ZN11__sanitizer9Semaphore4PostEj;
    s__ZN11__sanitizer9Semaphore4WaitEv_rng : in_img top s__ZN11__sanitizer9Semaphore4WaitEv;
    s__ZN11__sanitizerL10stackStoreE_rng : in_img top s__ZN11__sanitizerL10stackStoreE;
    s__ZN11__sanitizerL13MmapFixedImplEmmbPKc_rng : in_img top s__ZN11__sanitizerL13MmapFixedImplEmmbPKc;
    s__ZN11__sanitizerL18rss_limit_exceededE_rng : in_img top s__ZN11__sanitizerL18rss_limit_exceededE;
    s__ZN11__sanitizerL24internal_allocator_cacheE_rng : in_img top s__ZN11__sanitizerL24internal_allocator_cacheE;
    s__ZN11__sanitizerL26internal_alloc_placeholderE_rng : in_img top s__ZN11__sanitizerL26internal_alloc_placeholderE;
    s__ZN11__sanitizerL27internal_allocator_cache_muE_rng : in_img top
      s__ZN11__sanitizerL27internal_allocator_cache_muE;
    s__ZN11__sanitizerL30internal_allocator_initializedE_rng : in_img top
      s__ZN11__sanitizerL30internal_allocator_initializedE;
    s__ZN11__sanitizerL7MFHooksE_rng : in_img top s__ZN11__sanitizerL7MFHooksE;
    s__ZN11__sanitizerL8theDepotE_rng : in_img top s__ZN11__sanitizerL8theDepotE;
    s__ZN14__interception11real_fwriteE_rng : in_img top s__ZN14__interception11real_fwriteE;
    s__ZN14__interception11real_memchrE_rng : in_img top s__ZN14__interception11real_memchrE;
    s__ZN14__interception11real_memcpyE_rng : in_img top s__ZN14__interception11real_memcpyE;
    s__ZN14__interception11real_memsetE_rng : in_img top s__ZN14__interception11real_memsetE;
    s__ZN14__interception12real_strnlenE_rng : in_img top s__ZN14__interception12real_strnlenE;
    s__ZN14__interception12real_vprintfE_rng : in_img top s__ZN14__interception12real_vprintfE;
    s__ZN14__interception13real_vfprintfE_rng : in_img top s__ZN14__interception13real_vfprintfE;
    s__ZN14__interception9real_readE_rng : in_img top s__ZN14__interception9real_readE;
    s__ZN6__asan10AsanInitedEv_rng : in_img top s__ZN6__asan10AsanInitedEv;
    s__ZN6__asan10AsanTSDGetEv_rng : in_img top s__ZN6__asan10AsanTSDGetEv;
    s__ZN6__asan10AsanThread12stack_bottomEv_rng : in_img top s__ZN6__asan10AsanThread12stack_bottomEv;
    s__ZN6__asan10AsanThread9stack_topEv_rng : in_img top s__ZN6__asan10AsanThread9stack_topEv;
    s__ZN6__asan10kMidMemBegE_rng : in_img top s__ZN6__asan10kMidMemBegE;
    s__ZN6__asan10kMidMemEndE_rng : in_img top s__ZN6__asan10kMidMemEndE;
    s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan11kHighMemEndE_rng : in_img top s__ZN6__asan11kHighMemEndE;
    s__ZN6__asan12ErrorGenericC1Ejmmmmbm_rng : in_img top s__ZN6__asan12ErrorGenericC1Ejmmmmbm;
    s__ZN6__asan12PoisonShadowEmmh_rng : in_img top s__ZN6__asan12PoisonShadowEmmh;
    s__ZN6__asan15AsanInitFromRtlEv_rng : in_img top s__ZN6__asan15AsanInitFromRtlEv;
    s__ZN6__asan15CanPoisonMemoryEv_rng : in_img top s__ZN6__asan15CanPoisonMemoryEv;
    s__ZN6__asan16GetCurrentThreadEv_rng : in_img top s__ZN6__asan16GetCurrentThreadEv;
    s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan18AddressDescriptionC1Emmb_rng : in_img top s__ZN6__asan18AddressDescriptionC1Emmb;
    s__ZN6__asan18ReportGenericErrorEmmmmbmjb_rng : in_img top s__ZN6__asan18ReportGenericErrorEmmmmbmjb;
    s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j_rng : in_img top
      s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j;
    s__ZN6__asan18TryAsanInitFromRtlEv_rng : in_img top s__ZN6__asan18TryAsanInitFromRtlEv;
    s__ZN6__asan18asanThreadRegistryEv_rng : in_img top s__ZN6__asan18asanThreadRegistryEv;
    s__ZN6__asan19ScopedInErrorReportD2Ev_rng : in_img top s__ZN6__asan19ScopedInErrorReportD2Ev;
    s__ZN6__asan20GetMallocContextSizeEv_rng : in_img top s__ZN6__asan20GetMallocContextSizeEv;
    s__ZN6__asan21GetCurrentThreadStatsEv_rng : in_img top s__ZN6__asan21GetCurrentThreadStatsEv;
    s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan21replace_intrin_cachedE_rng : in_img top s__ZN6__asan21replace_intrin_cachedE;
    s__ZN6__asan22GetCurrentTidOrInvalidEv_rng : in_img top s__ZN6__asan22GetCurrentTidOrInvalidEv;
    s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE_rng : in_img top
      s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE;
    s__ZN6__asan22PlatformUnpoisonStacksEv_rng : in_img top s__ZN6__asan22PlatformUnpoisonStacksEv;
    s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan23IsInterceptorSuppressedEPKc_rng : in_img top s__ZN6__asan23IsInterceptorSuppressedEPKc;
    s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3__rng : in_img top
      s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_;
    s__ZN6__asan24IsODRViolationSuppressedEPKc_rng : in_img top s__ZN6__asan24IsODRViolationSuppressedEPKc;
    s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan28asan_flags_dont_use_directlyE_rng : in_img top s__ZN6__asan28asan_flags_dont_use_directlyE;
    s__ZN6__asan31HaveStackTraceBasedSuppressionsEv_rng : in_img top s__ZN6__asan31HaveStackTraceBasedSuppressionsEv;
    s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE_rng : in_img top
      s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE;
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE_rng : in_img
      top
      s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_rng : in_img top
      s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE;
    s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE_rng : in_img top
      s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE;
    s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_rng : in_img top
      s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb;
    s__ZN6__asan9FakeStack14HandleNoReturnEv_rng : in_img top s__ZN6__asan9FakeStack14HandleNoReturnEv;
    s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_rng : in_img top
      s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE;
    s__ZN6__asanL10RZSize2LogEj_rng : in_img top s__ZN6__asanL10RZSize2LogEj;
    s__ZN6__asanL11MemToShadowEm_rng : in_img top s__ZN6__asanL11MemToShadowEm;
    s__ZN6__asanL11asan_initedE_rng : in_img top s__ZN6__asanL11asan_initedE;
    s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc_rng : in_img top s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc;
    s__ZN6__asanL14tsd_key_initedE_rng : in_img top s__ZN6__asanL14tsd_key_initedE;
    s__ZN6__asanL16AsanInitInternalEv_rng : in_img top s__ZN6__asanL16AsanInitInternalEv;
    s__ZN6__asanL17can_poison_memoryE_rng : in_img top s__ZN6__asanL17can_poison_memoryE;
    s__ZN6__asanL17kSuppressionTypesE_rng : in_img top s__ZN6__asanL17kSuppressionTypesE;
    s__ZN6__asanL19malloc_context_sizeE_rng : in_img top s__ZN6__asanL19malloc_context_sizeE;
    s__ZN6__asanL20error_message_bufferE_rng : in_img top s__ZN6__asanL20error_message_bufferE;
    s__ZN6__asanL20unknown_thread_statsE_rng : in_img top s__ZN6__asanL20unknown_thread_statsE;
    s__ZN6__asanL7tsd_keyE_rng : in_img top s__ZN6__asanL7tsd_keyE;
    s__ZN6__asanL8instanceE_rng : in_img top s__ZN6__asanL8instanceE;
    s__ZN6__lsan20DisabledInThisThreadEv_rng : in_img top s__ZN6__lsan20DisabledInThisThreadEv;
    s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE_rng : in_img top
      s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE;
    s__ZNK11__sanitizer10StackTrace5PrintEv_rng : in_img top s__ZNK11__sanitizer10StackTrace5PrintEv;
    s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm_rng :
      in_img top
        s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm;
    s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm_rng : in_img top
      s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm;
    s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy_rng : in_img top
      s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy;
    s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv_rng
      : in_img top
      s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv;
    s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE_rng : in_img top
      s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE;
    s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu_rng : in_img top
      s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu;
    s____asan_globals_registered_rng : in_img top s____asan_globals_registered;
    s____environ_rng : in_img top s____environ;
    s____errno_location_rng : in_img top s____errno_location;
    s____interceptor_fprintf_rng : in_img top s____interceptor_fprintf;
    s____interceptor_free_rng : in_img top s____interceptor_free;
    s____interceptor_fwrite_rng : in_img top s____interceptor_fwrite;
    s____interceptor_malloc_rng : in_img top s____interceptor_malloc;
    s____interceptor_memchr_rng : in_img top s____interceptor_memchr;
    s____interceptor_memcpy_rng : in_img top s____interceptor_memcpy;
    s____interceptor_memset_rng : in_img top s____interceptor_memset;
    s____interceptor_read_rng : in_img top s____interceptor_read;
    s____interceptor_strnlen_rng : in_img top s____interceptor_strnlen;
    s____interceptor_vfprintf_rng : in_img top s____interceptor_vfprintf;
    s____interceptor_vprintf_rng : in_img top s____interceptor_vprintf;
    s___abort_lock_rng : in_img top s___abort_lock;
    s___addtf3_rng : in_img top s___addtf3;
    s___aio_close_rng : in_img top s___aio_close;
    s___asan_handle_no_return_rng : in_img top s___asan_handle_no_return;
    s___asan_option_detect_stack_use_after_return_rng : in_img top s___asan_option_detect_stack_use_after_return;
    s___asan_region_is_poisoned_rng : in_img top s___asan_region_is_poisoned;
    s___asan_register_globals_rng : in_img top s___asan_register_globals;
    s___asan_report_load1_rng : in_img top s___asan_report_load1;
    s___asan_report_load4_rng : in_img top s___asan_report_load4;
    s___asan_shadow_memory_dynamic_address_rng : in_img top s___asan_shadow_memory_dynamic_address;
    s___asan_unregister_elf_globals_rng : in_img top s___asan_unregister_elf_globals;
    s___asan_unregister_globals_rng : in_img top s___asan_unregister_globals;
    s___assert_fail_rng : in_img top s___assert_fail;
    s___cmptf2_rng : in_img top s___cmptf2;
    s___cxa_finalize_rng : in_img top s___cxa_finalize;
    s___divtf3_rng : in_img top s___divtf3;
    s___do_fini_rng : in_img top s___do_fini;
    s___do_fini___finalized_rng : in_img top s___do_fini___finalized;
    s___do_init___initialized_rng : in_img top s___do_init___initialized;
    s___dso_handle_rng : in_img top s___dso_handle;
    s___extenddftf2_rng : in_img top s___extenddftf2;
    s___fixtfsi_rng : in_img top s___fixtfsi;
    s___fixunstfsi_rng : in_img top s___fixunstfsi;
    s___floatsitf_rng : in_img top s___floatsitf;
    s___floatunsitf_rng : in_img top s___floatunsitf;
    s___fpclassifyl_rng : in_img top s___fpclassifyl;
    s___funcs_on_exit_rng : in_img top s___funcs_on_exit;
    s___fwritex_rng : in_img top s___fwritex;
    s___interceptor_trampoline__exit_rng : in_img top s___interceptor_trampoline__exit;
    s___interceptor_trampoline_fflush_rng : in_img top s___interceptor_trampoline_fflush;
    s___interceptor_trampoline_fprintf_rng : in_img top s___interceptor_trampoline_fprintf;
    s___interceptor_trampoline_free_rng : in_img top s___interceptor_trampoline_free;
    s___interceptor_trampoline_frexpl_rng : in_img top s___interceptor_trampoline_frexpl;
    s___interceptor_trampoline_fwrite_rng : in_img top s___interceptor_trampoline_fwrite;
    s___interceptor_trampoline_malloc_rng : in_img top s___interceptor_trampoline_malloc;
    s___interceptor_trampoline_memchr_rng : in_img top s___interceptor_trampoline_memchr;
    s___interceptor_trampoline_memcpy_rng : in_img top s___interceptor_trampoline_memcpy;
    s___interceptor_trampoline_memset_rng : in_img top s___interceptor_trampoline_memset;
    s___interceptor_trampoline_read_rng : in_img top s___interceptor_trampoline_read;
    s___interceptor_trampoline_strerror_rng : in_img top s___interceptor_trampoline_strerror;
    s___interceptor_trampoline_strnlen_rng : in_img top s___interceptor_trampoline_strnlen;
    s___interceptor_trampoline_vfprintf_rng : in_img top s___interceptor_trampoline_vfprintf;
    s___interceptor_trampoline_vprintf_rng : in_img top s___interceptor_trampoline_vprintf;
    s___interceptor_trampoline_wctomb_rng : in_img top s___interceptor_trampoline_wctomb;
    s___libc_rng : in_img top s___libc;
    s___libc_calloc_rng : in_img top s___libc_calloc;
    s___libc_exit_fini_rng : in_img top s___libc_exit_fini;
    s___libc_malloc_rng : in_img top s___libc_malloc;
    s___libc_start_init_rng : in_img top s___libc_start_init;
    s___lock_rng : in_img top s___lock;
    s___lockfile_rng : in_img top s___lockfile;
    s___lsan_register_root_region_rng : in_img top s___lsan_register_root_region;
    s___lsan_unregister_root_region_rng : in_img top s___lsan_unregister_root_region;
    s___lseek_rng : in_img top s___lseek;
    s___malloc_allzerop_rng : in_img top s___malloc_allzerop;
    s___malloc_replaced_rng : in_img top s___malloc_replaced;
    s___multf3_rng : in_img top s___multf3;
    s___ofl_lock_rng : in_img top s___ofl_lock;
    s___pthread_tsd_main_rng : 0x10000 <= s___pthread_tsd_main /\ s___pthread_tsd_main + 0x800 <= @img_top top;
    s___sanitizer_cov_dump_rng : in_img top s___sanitizer_cov_dump;
    s___sanitizer_dump_coverage_rng : in_img top s___sanitizer_dump_coverage;
    s___sanitizer_free_hook_rng : in_img top s___sanitizer_free_hook;
    s___sanitizer_ignore_free_hook_rng : in_img top s___sanitizer_ignore_free_hook;
    s___sanitizer_internal_memcpy_rng : in_img top s___sanitizer_internal_memcpy;
    s___sanitizer_internal_memset_rng : in_img top s___sanitizer_internal_memset;
    s___sanitizer_malloc_hook_rng : in_img top s___sanitizer_malloc_hook;
    s___signbitl_rng : in_img top s___signbitl;
    s___stack_chk_fail_local_rng : in_img top s___stack_chk_fail_local;
    s___stack_chk_guard_rng : in_img top s___stack_chk_guard;
    s___stderr_used_rng : in_img top s___stderr_used;
    s___stdin_used_rng : in_img top s___stdin_used;
    s___stdio_close_rng : in_img top s___stdio_close;
    s___stdio_exit_rng : in_img top s___stdio_exit;
    s___stdio_seek_rng : in_img top s___stdio_seek;
    s___stdio_write_rng : in_img top s___stdio_write;
    s___stdout_FILE_rng : in_img top s___stdout_FILE;
    s___stdout_used_rng : in_img top s___stdout_used;
    s___stdout_write_rng : in_img top s___stdout_write;
    s___subtf3_rng : in_img top s___subtf3;
    s___syscall_cp_rng : in_img top s___syscall_cp;
    s___syscall_ret_rng : in_img top s___syscall_ret;
    s___towrite_rng : in_img top s___towrite;
    s___unlock_rng : in_img top s___unlock;
    s___unlockfile_rng : in_img top s___unlockfile;
    s_abort_rng : in_img top s_abort;
    s_adler32_rng : in_img top s_adler32;
    s_adler32_z_rng : in_img top s_adler32_z;
    s_allow_after_dynamic_init_rng : in_img top s_allow_after_dynamic_init;
    s_asan_module_dtor_rng : in_img top s_asan_module_dtor;
    s_atexit_rng : in_img top s_atexit;
    s_call_rng : in_img top s_call;
    s_close_rng : in_img top s_close;
    s_crc32_rng : in_img top s_crc32;
    s_crc32_z_rng : in_img top s_crc32_z;
    s_crc_braid_table_rng : in_img top s_crc_braid_table;
    s_crc_table_rng : in_img top s_crc_table;
    s_emit_printf_rng : in_img top s_emit_printf;
    s_exit_rng : in_img top s_exit;
    s_exit_exit_lock_rng : in_img top s_exit_exit_lock;
    s_finished_atexit_rng : in_img top s_finished_atexit;
    s_fmt_fp_rng : in_img top s_fmt_fp;
    s_fwrite_rng : in_img top s_fwrite;
    s_libc_start_main_stage2_rng : in_img top s_libc_start_main_stage2;
    s_main_rng : in_img top s_main;
    s_memchr_rng : in_img top s_memchr;
    s_memcpy_rng : in_img top s_memcpy;
    s_memset_rng : in_img top s_memset;
    s_oft_argc_rng : in_img top s_oft_argc;
    s_oft_exit_guard_rng : in_img top s_oft_exit_guard;
    s_oft_in_callback_rng : in_img top s_oft_in_callback;
    s_open_rng : in_img top s_open;
    s_pad_rng : in_img top s_pad;
    s_pop_arg_rng : in_img top s_pop_arg;
    s_printf_core_rng : in_img top s_printf_core;
    s_read_rng : in_img top s_read;
    s_read_stage_rng : in_img top s_read_stage;
    s_scalbn_rng : in_img top s_scalbn;
    s_states_rng : in_img top s_states;
    s_strnlen_rng : in_img top s_strnlen;
    s_target_alloc_count_rng : in_img top s_target_alloc_count;
    s_target_alloc_init_rng : in_img top s_target_alloc_init;
    s_target_run_rng : in_img top s_target_run;
    s_target_run_initialized_rng : in_img top s_target_run_initialized;
    s_vfprintf_rng : in_img top s_vfprintf;
    s_vprintf_rng : in_img top s_vprintf;
    s_xdigits_rng : in_img top s_xdigits;
    x_bss_rng : in_img top x_bss;
    x_fini_array_rng : in_img top x_fini_array;
    x_got_rng : in_img top x_got;
    x_rodata_rng : in_img top x_rodata;
    f_ALSAN_TLSOFF_rng : in_img top (x_got + 3256);
    f_AQUAR_Q_rng : in_img top (s__ZN6__asanL8instanceE + 728);
    f_ATP_rng : in_img top (s____environ + 208);
    f_ATP88_rng : in_img top (s____environ + 120);
    g__ZN11__sanitizer14PageSizeCachedE_le_s__ZN6__asanL8instanceE : g__ZN11__sanitizer14PageSizeCachedE + 4096 <=
      s__ZN6__asanL8instanceE;
    g___stack_chk_guard_le_s___stack_chk_guard : g___stack_chk_guard + 8 <= s___stack_chk_guard;
    s__ZN11__sanitizerL26internal_alloc_placeholderE_le_s_read_stage : s__ZN11__sanitizerL26internal_alloc_placeholderE
      + 4 <= s_read_stage;
    s__ZN14__interception11real_memcpyE_le_s__ZN6__asanL8instanceE : s__ZN14__interception11real_memcpyE + 4096 <=
      s__ZN6__asanL8instanceE;
    s__ZN6__asanL11asan_initedE_le_s__ZN11__sanitizerL26internal_alloc_placeholderE : s__ZN6__asanL11asan_initedE + 32
      <= s__ZN11__sanitizerL26internal_alloc_placeholderE;
    f_s__ZN6__asanL8instanceE_le_ATP88 : s__ZN6__asanL8instanceE + 720 <= (s____environ + 120);
    s__ZN6__asanL8instanceE_le_s__ZN11__sanitizer14PageSizeCachedE : s__ZN6__asanL8instanceE + 720 <=
      s__ZN11__sanitizer14PageSizeCachedE;
    s__ZN6__asanL8instanceE_le_s__ZN11__sanitizer21common_flags_dont_useE : s__ZN6__asanL8instanceE + 720 <=
      s__ZN11__sanitizer21common_flags_dont_useE;
    s__ZN6__asanL8instanceE_le_s__ZN6__asan11kHighMemEndE : s__ZN6__asanL8instanceE + 720 <= s__ZN6__asan11kHighMemEndE;
    s__ZN6__asanL8instanceE_le_s__ZN6__asanL17can_poison_memoryE : s__ZN6__asanL8instanceE + 720 <=
      s__ZN6__asanL17can_poison_memoryE;
    s__ZN6__asanL8instanceE_le_s___asan_shadow_memory_dynamic_address : s__ZN6__asanL8instanceE + 720 <=
      s___asan_shadow_memory_dynamic_address;
    s__ZN6__asanL8instanceE_le_s___pthread_tsd_main : s__ZN6__asanL8instanceE + 720 <= s___pthread_tsd_main;
    s___asan_shadow_memory_dynamic_address_le_s__ZN11__sanitizerL26internal_alloc_placeholderE :
      s___asan_shadow_memory_dynamic_address + 8 <= s__ZN11__sanitizerL26internal_alloc_placeholderE;
    g__ZN11__sanitizer14PageSizeCachedE_eq_g__ZN11__sanitizer21common_flags_dont_useE :
      g__ZN11__sanitizer14PageSizeCachedE + 16 = g__ZN11__sanitizer21common_flags_dont_useE;
    g__ZN11__sanitizer14PageSizeCachedE_eq_g__ZN11__sanitizer22SecondaryAllocatorNameE :
      g__ZN11__sanitizer14PageSizeCachedE + 8 = g__ZN11__sanitizer22SecondaryAllocatorNameE;
    g__ZN11__sanitizer14PageSizeCachedE_eq_g__ZN14__interception11real_memsetE : g__ZN11__sanitizer14PageSizeCachedE +
      64 = g__ZN14__interception11real_memsetE;
    g__ZN11__sanitizer21common_flags_dont_useE_eq_g__ZN14__interception11real_memsetE :
      g__ZN11__sanitizer21common_flags_dont_useE + 48 = g__ZN14__interception11real_memsetE;
    g__ZN11__sanitizer21common_flags_dont_useE_eq_g__ZN6__asan28asan_flags_dont_use_directlyE :
      g__ZN11__sanitizer21common_flags_dont_useE + 8 = g__ZN6__asan28asan_flags_dont_use_directlyE;
    s__ZN11__sanitizerL7MFHooksE_eq_s__ZN11__sanitizer21common_flags_dont_useE : s__ZN11__sanitizerL7MFHooksE + 104 =
      s__ZN11__sanitizer21common_flags_dont_useE;
    s__ZN14__interception11real_memcpyE_eq_s__ZN11__sanitizer22SecondaryAllocatorNameE :
      s__ZN14__interception11real_memcpyE + 64 = s__ZN11__sanitizer22SecondaryAllocatorNameE;
    s__ZN14__interception11real_memcpyE_eq_s__ZN14__interception11real_memsetE : s__ZN14__interception11real_memcpyE + 8
      = s__ZN14__interception11real_memsetE;
    s__ZN6__asan11kHighMemEndE_eq_s__ZN6__asan10kMidMemBegE : s__ZN6__asan11kHighMemEndE + 8 =
      s__ZN6__asan10kMidMemBegE;
    s__ZN6__asan11kHighMemEndE_eq_s__ZN6__asan10kMidMemEndE : s__ZN6__asan11kHighMemEndE + 16 =
      s__ZN6__asan10kMidMemEndE;
    s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan10kMidMemBegE : s__ZN6__asanL11asan_initedE + 16 =
      s__ZN6__asan10kMidMemBegE;
    s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan10kMidMemEndE : s__ZN6__asanL11asan_initedE + 24 =
      s__ZN6__asan10kMidMemEndE;
    s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan11kHighMemEndE : s__ZN6__asanL11asan_initedE + 8 =
      s__ZN6__asan11kHighMemEndE;
    s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan21replace_intrin_cachedE : s__ZN6__asanL11asan_initedE + 1 =
      s__ZN6__asan21replace_intrin_cachedE;
    s__ZN6__asanL14tsd_key_initedE_eq_s__ZN6__asanL7tsd_keyE : s__ZN6__asanL14tsd_key_initedE + 4 =
      s__ZN6__asanL7tsd_keyE;
    s__ZN6__asanL17can_poison_memoryE_eq_s__ZN6__asanL14tsd_key_initedE : s__ZN6__asanL17can_poison_memoryE + 4 =
      s__ZN6__asanL14tsd_key_initedE;
    s__ZN6__asanL17can_poison_memoryE_eq_s__ZN6__asanL7tsd_keyE : s__ZN6__asanL17can_poison_memoryE + 8 =
      s__ZN6__asanL7tsd_keyE;
    f_AQUAR_Q_al : (s__ZN6__asanL8instanceE + 728) mod 16 = 0;
    s__ZN6__asanL8instanceE_al : s__ZN6__asanL8instanceE mod 8 = 0
  } as S.
  (** The record's image end is found where a record is at hand. *)
  Existing Class t.
  #[global] Existing Instance top.

  Definition ALSAN_TLSOFF (S : t) : Z := x_got S + 3256.
  Definition AQUAR_Q (S : t) : Z := s__ZN6__asanL8instanceE S + 728.
  Definition ATP (S : t) : Z := s____environ S + 208.
  Definition ATP88 (S : t) : Z := s____environ S + 120.

  Lemma ALSAN_TLSOFF_rng (S : t) : 0x10000 <= ALSAN_TLSOFF S /\ ALSAN_TLSOFF S + 0x1000 <= @img_top (top S).
  Proof. exact (f_ALSAN_TLSOFF_rng S). Qed.
  Lemma ATP_rng (S : t) : 0x10000 <= ATP S /\ ATP S + 0x1000 <= @img_top (top S).
  Proof. exact (f_ATP_rng S). Qed.
  Lemma ATP88_rng (S : t) : 0x10000 <= ATP88 S /\ ATP88 S + 0x1000 <= @img_top (top S).
  Proof. exact (f_ATP88_rng S). Qed.

  (** The image's extent, from its segments (in address order). *)
  Definition img_lo (segs : list Segment) : Z :=
    match segs with s :: _ => Z.of_N (seg_base s) | [] => 0 end.
  Definition img_hi (segs : list Segment) : Z :=
    fold_left (fun hi s => Z.max hi (Z.of_N (seg_base s + seg_size s))) segs 0.
End AsanS.
