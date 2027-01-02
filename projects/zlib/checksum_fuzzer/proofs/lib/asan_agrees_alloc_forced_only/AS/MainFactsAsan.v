(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the unused earlier form of the hand-off facts is removed; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires). Addresses of this build written as
   names of its symbol module, Symbols.Asan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: just727_ok is proved with mjustify_lazy and pjustify_lazy of AS/MainHint.v, so
   that the VM stops at the first false test. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 9 comments are reworded; 1 comment is removed. *)
(* AS/MainFactsAsan: what holds when main starts in the ASan build: the facts about memory ([asan_mem_facts]) and about
   the start-up's variables ([asan_pure_facts]), and the mappings ([asan_ledger]); [just727_ok] checks them against
   the last hand-off states of the start-up plan *)
(* the lists *_r30: in the start-up plans' own numbering; the lists made from them, the rename and their justification
   are at the end *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AxSymExec3 AsanPlan
  AsanMainEntry StartupHS2Asan.
Import AxSymExec3 AsanPlan AsanMainEntry.MainExport AsanMainEntry.MainHint StartupHS2Asan.
(* the hand-off states and the plans' variable rename *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import StartupHSAsan727 AsanRenum.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* the memory facts in the plans' own numbering; asan_mem_facts is defined from this list below *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition asan_mem_facts_r30 : list mfact := [
  MCell (ZLit Symbols.Asan.s____asan_globals_registered) 8 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s___do_init___initialized) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE) 8 (ZMul (ZLit 4096) (ZV 208))
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p8) 8 (ZLit 137439023104)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p10) 8 (ZLit Symbols.Asan.Sec.s_rodata_p67cb)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p20) 8 (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096))
    (ZV 209))) (ZLit 65536))
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p28) 4 (ZLit 18446744073709551615)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p30) 8 (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096))
    (ZV 209))) (ZLit 137439019008))
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p38) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p40) 8 (ZLit 4096)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p48) 8 (ZMul (ZLit 4096) (ZV 226))
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p50) 8 (ZMul (ZLit 4096) (ZV 226))
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p58) 8 (ZLit 8388608)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p60) 8 (ZLit Symbols.Asan.Sec.s_rodata_p8edf)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p2a8) 1 (ZLit 0)
  ; MZeroC (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p2a9) 3
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p318) 8 (ZLit 268435456)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p320) 8 (ZLit 241591905)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p328) 8 (ZLit 1048576)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p370) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_p371) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_pe20) 8 (ZLit 1099511627776)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_pe28) 2 (ZLit 16)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_pe2a) 2 (ZLit 2048)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL8instanceE_pe2c) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE) 4 (ZLit 4294967295)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4) 4 (ZLit 256)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p8) 4 (ZLit 1024)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_pc) 4 (ZLit 16)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p10) 4 (ZLit 2048)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p14) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18) 8 (ZLit 72340168526266369)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p20) 8 (ZLit 85899345936)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p28) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c) 4 (ZLit 4096)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p30) 8 (ZLit 816043786240)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p38) 4 (ZLit 85)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p3c) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p40) 8 (ZLit 0)
  ; MRo (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p48) 6 (ZLit 4294967296)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4e) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4f) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p50) 8 (ZLit 72340172838010881)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p58) 2 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5a) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5c) 4 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p60) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p64) 4 (ZLit 2)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p68) 8 (ZLit Symbols.Asan.Sec.s_rodata_p3b86)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p70) 4 (ZLit 65793)
  ; MCell (ZLit Symbols.Asan.s_allow_after_dynamic_init) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_pf38) 8 (ZLit 12)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_pf40) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20080))
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_pf48) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19904))
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_pf50) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19880))
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_pf70) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZL17ioctl_initialized) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p2ef9) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p2efa) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p2efc) 4 (ZLit 299)
  ; MCell (ZLit Symbols.Asan.s__ZL24interceptor_metadata_map) 8 (ZLit Symbols.Asan.Sec.s_bss_p2f08)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p2f08) 8 (ZMul (ZLit 4096) (ZV 207))
  ; MCell (ZLit Symbols.Asan.s___asan_rt_version) 4 (ZLit 2)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL17can_poison_memoryE) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL14tsd_key_initedE) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL7tsd_keyE) 4 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s___asan_shadow_memory_dynamic_address) 8 (ZLit 2147450880)
  ; MCell (ZLit Symbols.Asan.s___asan_option_detect_stack_use_after_return) 4 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL11asan_initedE) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan21replace_intrin_cachedE) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p439a) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p439b) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asan11kHighMemEndE) 8 (ZLit 140737488355327)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL22sealed_shadow_reservedE) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL19malloc_context_sizeE) 4 (ZLit 30)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL20unknown_thread_statsE_p48) 8 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL20unknown_thread_statsE_p50) 8 (ZLit 4096)
  ; MCell (ZLit Symbols.Asan.s__ZN6__asanL15suppression_ctxE) 8 (ZLit 666240)
  ; MCell (ZLit 666240) 8 (ZLit Symbols.Asan.s__ZN6__asanL17kSuppressionTypesE)
  ; MCell (ZLit 666248) 4 (ZLit 5)
  ; MCell (ZLit 666256) 8 (ZLit 0)
  ; MCell (ZLit 666264) 8 (ZLit 0)
  ; MCell (ZLit 666272) 8 (ZLit 0)
  ; MZeroC (ZLit 666280) 5
  ; MCell (ZLit 666344) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZZN6__asanL11InitThreadsEvE11initialized) 1 (ZLit 1)
  ; MCell (ZLit 666360) 8 (ZLit 666456)
  ; MCell (ZLit 666368) 8 (ZLit 666408)
  ; MCell (ZLit 666376) 8 (ZLit 0)
  ; MCell (ZLit 666392) 8 (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 65536))
  ; MCell (ZLit 666400) 8 (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 160))
  ; MCell (ZLit 666408) 8 (ZLit 0)
  ; MCell (ZLit 666416) 4 (ZLit 0)
  ; MCell (ZLit 666420) 4 (ZLit 0)
  ; MCell (ZLit 666424) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p4800) 8 (ZLit 0)
  ; MCell (ZLit 666440) 4 (ZLit 0)
  ; MCell (ZLit 666444) 4 (ZLit 0)
  ; MCell (ZLit 666448) 4 (ZLit 0)
  ; MCell (ZLit 666452) 4 (ZLit 0)
  ; MCell (ZLit 666456) 8 (ZLit Symbols.Asan.s__ZN6__asanL20GetAsanThreadContextEj)
  ; MCell (ZLit 666464) 8 (ZLit 18446744073709551615)
  ; MCell (ZLit 666472) 4 (ZLit 0)
  ; MCell (ZLit 666480) 8 (ZLit 0)
  ; MCell (ZLit 666488) 4 (ZLit 0)
  ; MCell (ZLit 666492) 4 (ZLit 0)
  ; MCell (ZLit 666496) 8 (ZLit 1)
  ; MCell (ZLit 666504) 8 (ZLit 1)
  ; MCell (ZLit 666512) 8 (ZLit 1)
  ; MCell (ZLit 666520) 8 (ZLit 1)
  ; MCell (ZLit 666528) 8 (ZMul (ZLit 4096) (ZV 245))
  ; MCell (ZLit 666536) 8 (ZLit 4096)
  ; MCell (ZLit 666544) 8 (ZLit 1)
  ; MCell (ZLit 666552) 8 (ZLit 0)
  ; MCell (ZLit 666560) 8 (ZLit 0)
  ; MCell (ZLit 666568) 8 (ZLit 0)
  ; MCell (ZLit 666576) 8 (ZLit 0)
  ; MCell (ZLit 666584) 8 (ZLit 0)
  ; MCell (ZLit 666592) 8 (ZLit 0)
  ; MCell (ZLit 666600) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p48b0) 8 (ZLit 0)
  ; MCell (ZLit 666616) 4 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL5AllocE) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 65536))
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL5AllocE_p8) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20096))
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL24low_level_alloc_callbackE) 8 (ZLit
    Symbols.Asan.s__ZN6__asanL18OnLowLevelAllocateEmm)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL25allocator_may_return_nullE) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer17sealed_init_frameE) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd
    (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-160)))
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer17current_verbosityE) 4 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE) 8 (ZLit 4096)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p951e0) 1 (ZLit 0)
  ; MZeroC (ZLit Symbols.Asan.Sec.s_bss_p951e1) 3
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE) 8 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p8) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p10) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p18) 8 (ZLit Symbols.Asan.Sec.s_rodata_p3b86)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p20) 8 (ZLit 128849084416)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p28) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p30) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p38) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p40) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p48) 8 (ZLit 1103823372545)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p50) 8 (ZLit 4294967296)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p58) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p60) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p68) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p70) 8 (ZLit 65537)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p78) 8 (ZLit 18446744073709551615)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p80) 8 (ZLit Symbols.Asan.Sec.s_rodata_p1527)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p88) 8 (ZLit 256)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p90) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p98) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pa0) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pa8) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pb0) 8 (ZLit 18446744069414584320)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pb8) 8 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pc0) 8 (ZLit Symbols.Asan.Sec.s_rodata_p3ee2)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pc8) 8 (ZLit Symbols.Asan.Sec.s_rodata_p3b86)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pd0) 8 (ZLit Symbols.Asan.Sec.s_rodata_p3b86)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pd8) 8 (ZLit 1103823372544)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pe0) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pe8) 8 (ZLit 121199)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pf0) 8 (ZLit 72339073309605888)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pf8) 8 (ZLit 72340172838076673)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p100) 8 (ZLit 16843009)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p108) 8 (ZLit 1103806595073)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p110) 8 (ZLit Symbols.Asan.Sec.s_rodata_p8858)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p118) 8 (ZLit 281474976710912)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL23PrintfAndReportCallbackE) 8 (ZLit
    Symbols.Asan.s__ZN6__asan26AppendToErrorMessageBufferEPKc)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL19number_of_live_dtlsE) 8 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p95410) 8 (ZLit Symbols.Asan.s__ZN6__asanL11CheckUnwindEv)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p95418) 8 (ZLit Symbols.Asan.s__ZN6__asanL7AsanDieEv)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p95420) 8 (ZLit Symbols.Asan.s___sanitizer_cov_dump)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL14main_tls_modidE) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZZN11__sanitizer18InitializeCoverageEbPKcE16coverage_enabled) 1 (ZLit 0)
  ; MCell (ZLit 1521872) 8 (ZLit 8388608)
  ; MCell (ZLit 1521880) 8 (ZMul (ZLit 4096) (ZV 454))
  ; MCell (ZLit 1521892) 1 (ZLit 0)
  ; MZeroC (ZLit 1521893) 3
  ; MCell (ZLit 5781720) 4 (ZLit 1)
  ; MCell (ZLit 5781728) 1 (ZLit 0)
  ; MZeroC (ZLit 5781729) 3
  ; MCell (ZLit 5781736) 8 (ZMul (ZLit 4096) (ZV 453))
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p4) 4 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p8) 8 (ZLit 72340172821233664)
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p10) 4 (ZLit 257)
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p14) 2 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p16) 1 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p18) 4 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p20) 8 (ZLit Symbols.Asan.Sec.s_rodata_p3b86)
  ; MCell (ZLit Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p28) 4 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZL15suppression_ctx) 8 (ZLit Symbols.Asan.Sec.s_bss_p525c80)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p525c80) 8 (ZLit Symbols.Asan.s__ZL17kSuppressionTypes)
  ; MCell (ZLit 6045640) 4 (ZLit 38)
  ; MCell (ZLit 6045648) 8 (ZLit 0)
  ; MCell (ZLit 6045656) 8 (ZLit 0)
  ; MCell (ZLit 6045664) 8 (ZLit 0)
  ; MZeroC (ZLit 6045672) 38
  ; MCell (ZLit 6045736) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s__ZL13ubsan_init_mu) 1 (ZLit 0)
  ; MCell (ZLit 6045745) 1 (ZLit 1)
  ; MCell (ZLit 6045746) 2 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE) 2 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE_p8) 8 (ZLit Symbols.Asan.Sec.s_rodata_p3b86)
  ; MCell (ZLit Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE_p10) 2 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s____environ) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd
    (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10))))) (ZLit 16))
  ; MCell (ZLit 6244776) 8 (ZLit Symbols.Asan.Sec.s_tbss)
  ; MCell (ZLit 6244784) 8 (ZLit 0)
  ; MCell (ZLit 6244792) 8 (ZLit 24)
  ; MCell (ZLit 6244800) 8 (ZLit 8)
  ; MCell (ZLit 6244808) 8 (ZLit 0)
  ; MCell (ZLit 6113480) 8 (ZLit 6113480)
  ; MCell (ZLit 6113488) 8 (ZLit 6113480)
  ; MCell (ZLit 6113496) 8 (ZLit 6113480)
  ; MCell (ZLit 6113504) 8 (ZLit 0)
  ; MCell (ZLit 6113512) 4 (ZV 44)
  ; MCell (ZLit 6113520) 4 (ZLit 2)
  ; MCell (ZLit 6113530) 1 (ZLit 1)
  ; MCell (ZLit 6113592) 8 (ZLit Symbols.Asan.s___pthread_tsd_main)
  ; MCell (ZLit 6113600) 8 (ZLit 6113600)
  ; MCell (ZLit 6113632) 8 (ZLit Symbols.Asan.s___libc_p38)
  ; MCell (ZLit 6113664) 8 (ZV 45)
  ; MCell (ZLit 6113672) 8 (ZLit 6113712)
  ; MCell (ZLit 6113680) 8 (ZMul (ZLit 4096) (ZV 377))
  ; MCell (ZLit 6113688) 8 (ZMul (ZLit 4096) (ZV 310))
  ; MCell (ZLit 6113712) 8 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p536678) 8 (ZLit 6115728)
  ; MRo (ZLit Symbols.Asan.s___stack_chk_guard) 8 (ZV 45)
  ; MWr (ZLit Symbols.Asan.s___abort_lock) 9768
  ; MCell (ZLit 6244840) 4 (ZLit 1)
  ; MCell (ZLit 6244848) 8 (ZLit 6244856)
  ; MCell (ZLit 6244864) 8 (ZLit Symbols.Asan.s_call)
  ; MCell (ZLit 6245120) 8 (ZLit Symbols.Asan.s___sanitizer_cov_dump)
  ; MCell (ZLit Symbols.Asan.s___progname_full) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1))
    (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 184))
  ; MCell (ZLit Symbols.Asan.s___libc) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s___libc_p8) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd
    (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 24))
  ; MCell (ZLit Symbols.Asan.s___libc_p10) 8 (ZLit 6244768)
  ; MCell (ZLit Symbols.Asan.s___libc_p18) 8 (ZLit 248)
  ; MCell (ZLit Symbols.Asan.s___libc_p20) 8 (ZLit 8)
  ; MCell (ZLit Symbols.Asan.s___libc_p28) 8 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s___libc_p30) 8 (ZLit 4096)
  ; MCell (ZLit Symbols.Asan.s___hwcap) 8 (ZV 9)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_p8) 4 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_pc) 4 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_p20) 8 (ZLit 97)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_p28) 8 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_p1e0) 8 (ZLit 10)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_p248) 8 (ZLit 2)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_p268) 8 (ZLit 2)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_p288) 8 (ZLit 2)
  ; MCell (ZLit Symbols.Asan.s___malloc_context_p390) 1 (ZLit 1)
  ; MCell (ZLit Symbols.Asan.s_keys) 8 (ZLit Symbols.Asan.s__ZN6__asan15PlatformTSDDtorEPv)
  ; MCell (ZLit Symbols.Asan.s_next_key) 4 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.Sec.s_bss_p5579c0) 4 (ZLit 0)
  ; MCell (ZLit Symbols.Asan.s___pthread_tsd_main) 8 (ZMul (ZLit 4096) (ZV 228))
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL29low_level_alloc_min_alignmentE) 8 (ZLit 8)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer17SanitizerToolNameE) 8 (ZLit Symbols.Asan.Sec.s_rodata_pff1a)
  ; MCell (ZLit Symbols.Asan.s__ZN11__sanitizer11report_fileE_p8) 4 (ZLit 2)
  ; MWr (ZLit 626688) 5618128
  ; MImg 648009 Symbols.Asan.s__ZN6__asanL8instanceE
  ; MImg Symbols.Asan.s__ZN6__asanL8instanceE_p18 Symbols.Asan.s__ZN6__asanL8instanceE_p20
  ; MImg Symbols.Asan.s__ZN6__asanL8instanceE_p2c Symbols.Asan.s__ZN6__asanL8instanceE_p30
  ; MImg Symbols.Asan.s__ZN6__asanL8instanceE_p39 Symbols.Asan.s__ZN6__asanL8instanceE_p40
  ; MImg Symbols.Asan.s__ZN6__asanL8instanceE_p68 Symbols.Asan.s__ZN6__asanL8instanceE_p2a8
  ; MImg Symbols.Asan.s__ZN6__asanL8instanceE_p2ac Symbols.Asan.s__ZN6__asanL8instanceE_p318
  ; MImg Symbols.Asan.s__ZN6__asanL8instanceE_p330 Symbols.Asan.s__ZN6__asanL8instanceE_p370
  ; MImg Symbols.Asan.s__ZN6__asanL8instanceE_p372 Symbols.Asan.s__ZN6__asanL8instanceE_pe20
  ; MImg Symbols.Asan.s__ZN6__asanL8instanceE_pe2d Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE
  ; MImg Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p15
    Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18
  ; MImg Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p29
    Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c
  ; MImg Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p3d
    Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p40
  ; MImg Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5b
    Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p5c
  ; MImg Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p61
    Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p64
  ; MImg Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p74 Symbols.Asan.s_allow_after_dynamic_init
  ; MImg Symbols.Asan.Sec.s_bss_pf31 Symbols.Asan.Sec.s_bss_pf38
  ; MImg Symbols.Asan.Sec.s_bss_pf58 Symbols.Asan.Sec.s_bss_pf70
  ; MImg Symbols.Asan.Sec.s_bss_pf78 Symbols.Asan.s__ZL11ioctl_table
  ; MImg Symbols.Asan.s__ZL11ioctl_table_p12b0 Symbols.Asan.s__ZL17ioctl_initialized
  ; MImg Symbols.Asan.Sec.s_bss_p2efb Symbols.Asan.Sec.s_bss_p2efc
  ; MImg Symbols.Asan.Sec.s_bss_p2f10 Symbols.Asan.s___asan_rt_version
  ; MImg Symbols.Asan.Sec.s_bss_p2f1d Symbols.Asan.s__ZN6__asanL14tsd_key_initedE
  ; MImg Symbols.Asan.Sec.s_bss_p2f21 Symbols.Asan.s__ZN6__asanL7tsd_keyE
  ; MImg Symbols.Asan.s__ZN6__asanL20error_message_bufferE Symbols.Asan.s___asan_shadow_memory_dynamic_address
  ; MImg 662020 Symbols.Asan.s__ZN6__asanL11asan_initedE
  ; MImg Symbols.Asan.Sec.s_bss_p439c Symbols.Asan.s__ZN6__asan11kHighMemEndE
  ; MImg Symbols.Asan.s__ZN6__asan10kMidMemBegE Symbols.Asan.s__ZN6__asanL22sealed_shadow_reservedE
  ; MImg Symbols.Asan.Sec.s_bss_p43b9 Symbols.Asan.s__ZN6__asanL19malloc_context_sizeE
  ; MImg Symbols.Asan.Sec.s_bss_p43c0 Symbols.Asan.s__ZN6__asanL20unknown_thread_statsE_p48
  ; MImg Symbols.Asan.s__ZN6__asanL20unknown_thread_statsE_p58 Symbols.Asan.s__ZN6__asanL15suppression_ctxE
  ; MImg 666184 666240
  ; MImg 666252 666256
  ; MImg 666285 666344
  ; MImg 666345 Symbols.Asan.s__ZZN6__asanL11InitThreadsEvE11initialized
  ; MImg 666353 666360
  ; MImg 666384 666392
  ; MImg 666476 666480
  ; MImg 666620 Symbols.Asan.s__ZN11__sanitizerL5AllocE
  ; MImg Symbols.Asan.s__ZN11__sanitizerL23allocator_out_of_memoryE
    Symbols.Asan.s__ZN11__sanitizerL25allocator_may_return_nullE
  ; MImg Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE Symbols.Asan.s__ZN11__sanitizer17sealed_init_frameE
  ; MImg Symbols.Asan.Sec.s_bss_p9315c Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE
  ; MImg Symbols.Asan.s__ZN11__sanitizer23stoptheworld_tracer_pidE
    Symbols.Asan.s__ZN11__sanitizerL22process_name_cache_strE
  ; MImg Symbols.Asan.s__ZN11__sanitizerL22process_name_cache_strE_pfff
    Symbols.Asan.s__ZN11__sanitizerL21binary_name_cache_strE
  ; MImg Symbols.Asan.s__ZN11__sanitizerL21binary_name_cache_strE_pfff Symbols.Asan.Sec.s_bss_p951e0
  ; MImg Symbols.Asan.Sec.s_bss_p951e4 Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE
  ; MImg Symbols.Asan.s__ZN11__sanitizer13unknown_flagsE Symbols.Asan.s__ZN11__sanitizerL23PrintfAndReportCallbackE
  ; MImg Symbols.Asan.s__ZN11__sanitizerL10cache_lockE Symbols.Asan.s__ZN11__sanitizerL19number_of_live_dtlsE
  ; MImg Symbols.Asan.s__ZZN11__sanitizer11CheckFailedEPKciS1_yyE9first_tid Symbols.Asan.Sec.s_bss_p95410
  ; MImg Symbols.Asan.Sec.s_bss_p95428 Symbols.Asan.s__ZN11__sanitizerL14main_tls_modidE
  ; MImg Symbols.Asan.Sec.s_bss_p95449 Symbols.Asan.s__ZZN11__sanitizer18InitializeCoverageEbPKcE16coverage_enabled
  ; MImg 1259673 Symbols.Asan.s__ZN11__sanitizerL10stackStoreE
  ; MImg 5781724 5781728
  ; MImg 5781732 5781736
  ; MImg 5781744 Symbols.Asan.s__ZN6__lsan10lsan_flagsE
  ; MImg Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p1 Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p4
  ; MImg Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p17 Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p18
  ; MImg Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p1c Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p20
  ; MImg Symbols.Asan.s__ZN6__lsan10lsan_flagsE_p2c Symbols.Asan.s__ZL15suppression_ctx
  ; MImg 6045576 Symbols.Asan.Sec.s_bss_p525c80
  ; MImg 6045644 6045648
  ; MImg 6045710 6045736
  ; MImg 6045737 Symbols.Asan.s__ZL13ubsan_init_mu
  ; MImg 6045748 Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE
  ; MImg Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE_p2 Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE_p8
  ; MImg Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE_p12 Symbols.Asan.s____environ
  ; MImg 6113516 6113520
  ; MImg 6113524 6113530
  ; MImg 6113531 6113592
  ; MImg 6113608 6113632
  ; MImg 6113640 6113664
  ; MImg 6113696 6113712
  ; MImg Symbols.Asan.Sec.s_bss_p536680 6244776
  ; MImg Symbols.Asan.s___abort_lock 6244840
  ; MImg 6244844 6244848
  ; MImg 6244856 6244864
  ; MImg 6244872 6245120
  ; MImg 6245128 Symbols.Asan.s___progname
  ; MImg Symbols.Asan.s___libc_p1 Symbols.Asan.s___libc_p8
  ; MImg Symbols.Asan.s___libc_p38 Symbols.Asan.s___hwcap
  ; MImg Symbols.Asan.s_freebuf_queue Symbols.Asan.s___malloc_context
  ; MImg Symbols.Asan.s___malloc_context_p10 Symbols.Asan.s___malloc_context_p18
  ; MImg Symbols.Asan.s___malloc_context_p50 Symbols.Asan.s___malloc_context_p60
  ; MImg Symbols.Asan.s___malloc_context_p68 Symbols.Asan.s___malloc_context_pc8
  ; MImg Symbols.Asan.s___malloc_context_pd0 Symbols.Asan.s___malloc_context_pe8
  ; MImg Symbols.Asan.s___malloc_context_pf0 Symbols.Asan.s___malloc_context_p108
  ; MImg Symbols.Asan.s___malloc_context_p110 Symbols.Asan.s___malloc_context_p1e0
  ; MImg Symbols.Asan.s___malloc_context_p1e8 Symbols.Asan.s___malloc_context_p248
  ; MImg Symbols.Asan.s___malloc_context_p250 Symbols.Asan.s___malloc_context_p268
  ; MImg Symbols.Asan.s___malloc_context_p270 Symbols.Asan.s___malloc_context_p288
  ; MImg Symbols.Asan.s___malloc_context_p290 Symbols.Asan.s___malloc_context_p390
  ; MImg Symbols.Asan.s___malloc_context_p391 Symbols.Asan.s___malloc_context_p398
  ; MImg Symbols.Asan.s___malloc_replaced 6248680
  ; MImg Symbols.Asan.s_tl_lock_count Symbols.Asan.s_keys
  ; MImg Symbols.Asan.s_keys_p8 Symbols.Asan.s_next_key
  ; MImg Symbols.Asan.Sec.s_bss_p5579bc Symbols.Asan.Sec.s_bss_p5579c0
  ; MImg Symbols.Asan.Sec.s_bss_p5579c4 Symbols.Asan.s___pthread_tsd_main
  ; MImg Symbols.Asan.s___pthread_tsd_main_p8 6254592
  ; MImg Symbols.Asan.s__ZN11__sanitizer11report_fileE Symbols.Asan.s__ZN11__sanitizer11report_fileE_p8
  ; MImg Symbols.Asan.s__ZN11__sanitizer11report_fileE_pc Symbols.Asan.s____asan_globals_registered
  ; MImg 65536 Symbols.Asan.s__ZN11__sanitizerL29low_level_alloc_min_alignmentE
  ; MWr (ZLit 2147459072) 773632
  ; MZero (ZLit 2147459072) 8609
  ; MCell (ZLit 2147467681) 1 (ZLit 5)
  ; MFill (ZLit 2147467682) 2 249
  ; MZeroC (ZLit 2147467684) 6
  ; MCell (ZLit 2147467690) 1 (ZLit 4)
  ; MFill (ZLit 2147467691) 5 249
  ; MZeroC (ZLit 2147467696) 2
  ; MCell (ZLit 2147467698) 1 (ZLit 7)
  ; MFill (ZLit 2147467699) 5 249
  ; MZeroC (ZLit 2147467704) 1
  ; MCell (ZLit 2147467705) 1 (ZLit 5)
  ; MFill (ZLit 2147467706) 2 249
  ; MZeroC (ZLit 2147467708) 9
  ; MCell (ZLit 2147467717) 1 (ZLit 1)
  ; MFill (ZLit 2147467718) 6 249
  ; MZeroC (ZLit 2147467724) 8
  ; MCell (ZLit 2147467732) 1 (ZLit 5)
  ; MFill (ZLit 2147467733) 7 249
  ; MZeroC (ZLit 2147467740) 8
  ; MCell (ZLit 2147467748) 1 (ZLit 7)
  ; MFill (ZLit 2147467749) 7 249
  ; MZeroC (ZLit 2147467756) 2
  ; MCell (ZLit 2147467758) 1 (ZLit 1)
  ; MFill (ZLit 2147467759) 5 249
  ; MZeroC (ZLit 2147467764) 10
  ; MCell (ZLit 2147467774) 1 (ZLit 5)
  ; MFill (ZLit 2147467775) 5 249
  ; MZeroC (ZLit 2147467780) 136
  ; MFill (ZLit 2147467916) 32 249
  ; MZero (ZLit 2147467948) 512
  ; MFill (ZLit 2147468460) 128 249
  ; MZeroC (ZLit 2147468588) 16
  ; MFill (ZLit 2147468604) 4 249
  ; MZero (ZLit 2147468608) 63174
  ; MFill (ZLit 2147531782) 96 249
  ; MZero (ZLit 2147531878) 700826
  ; MWr (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 8388608
  ; MCell (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-48))) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit 8))
  ; MCell (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-40))) 8 (ZLit 0)
  ; MCell (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-32))) 8 (ZLit 0)
  ; MCell (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-24))) 8 (ZLit 0)
  ; MCell (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-16))) 8 (ZLit 0)
  ; MCell (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8))) 8 (ZLit 0)
  ; MRo (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) 8 (ZV 1)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit 8)) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 184))
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit 16)) 8 (ZMul (ZLtu (ZLit 1) (ZV 1)) (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZV 3) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10))))))) (ZLit 185)))
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 24)) 8 (ZLit 3)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 32)) 8 (ZLit 65600)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 40)) 8 (ZLit 4)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 48)) 8 (ZLit 56)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 56)) 8 (ZLit 5)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 64)) 8 (ZLit 11)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 72)) 8 (ZLit 16)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 80)) 8 (ZV 9)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 88)) 8 (ZLit 6)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 96)) 8 (ZLit 4096)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 104)) 8 (ZLit 11)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 112)) 8 (ZV 8)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 120)) 8 (ZLit 12)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 128)) 8 (ZV 8)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 136)) 8 (ZLit 23)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 144)) 8 (ZLit 0)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 152)) 8 (ZLit 25)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 160)) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 8) (ZV 4)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10))))))) (ZLit 184))
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 168)) 8 (ZLit 0)
  ; MRo (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))))) (ZLit 176)) 8 (ZLit 0)
  ; MWrS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; MZeroS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; MWr (ZMul (ZLit 4096) (ZV 78)) 65536
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19880)) 8 (ZMul (ZLit 4096) (ZV 471))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19888)) 8 (ZLit 4096)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19896)) 8 (ZLit 1)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19904)) 8 (ZLit Symbols.Asan.Sec.s_asan_globals)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19912)) 8 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19920)) 8 (ZLit 647280)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19928)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19904))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19936)) 8 (ZLit 647344)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19944)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19920))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19952)) 8 (ZLit 647408)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19960)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19936))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19968)) 8 (ZLit 647472)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19976)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19952))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19984)) 8 (ZLit Symbols.Asan.Sec.s_asan_globals_p140)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19992)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19968))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20000)) 8 (ZLit 647600)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20008)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 19984))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20016)) 8 (ZLit 647664)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20024)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20000))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20032)) 8 (ZLit 647728)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20040)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20016))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20048)) 8 (ZLit 647792)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20056)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20032))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20064)) 8 (ZLit 647856)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20072)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20048))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20080)) 8 (ZLit 647920)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20088)) 8 (ZAdd (ZMul (ZLit 4096) (ZV 78)) (ZLit 20064))
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 78)) (ZLit 2147450880)) 8192
  ; MWr (ZMul (ZLit 4096) (ZV 207)) 3727360
  ; MZero (ZMul (ZLit 4096) (ZV 207)) 3727360
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 207)) (ZLit 2147450880)) 465920
  ; MWr (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008)) 4096
  ; MZero (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008)) 4096
  ; MWr (ZAdd (ZAdd (ZMul (ZLit 512) (ZV 208)) (ZMul (ZLit (-512)) (ZV 209))) (ZLit 19327328256)) 512
  ; MWr (ZMul (ZLit 4096) (ZV 227)) 4096
  ; MCell (ZMul (ZLit 4096) (ZV 227)) 8 (ZMul (ZLit 4096) (ZV 228))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 8)) 8 (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 4096) (ZV 10)) (ZMul (ZLit 4096) (ZV 344))))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 16)) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 4096) (ZV 10)) (ZMul (ZLit 4096) (ZV 344)))) (ZLit (-8388608)))
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 24)) 8 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 32)) 8 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 40)) 1 (ZLit 0)
  ; MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 41)) 7
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 48)) 8 (ZLit 6115528)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 56)) 8 (ZLit 6115748)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 64)) 8 (ZLit 6113688)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 72)) 8 (ZMul (ZLit 4096) (ZV 377))
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 80)) 3088
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 3168)) 1 (ZLit 0)
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 3169)) 927
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 227)) (ZLit 2147450880)) 512
  ; MWr (ZMul (ZLit 4096) (ZV 228)) 65536
  ; MCell (ZMul (ZLit 4096) (ZV 228)) 8 (ZLit 627376)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 8)) 4 (ZLit 0)
  ; MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 12)) 4
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 16)) 8 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 24)) 4 (ZLit 0)
  ; MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 28)) 4
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 32)) 8 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 40)) 8 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 48)) 1 (ZLit 0)
  ; MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 49)) 63
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 112)) 4 (ZLit 2)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 116)) 1 (ZLit 1)
  ; MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 117)) 3
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 120)) 4 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 124)) 4 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 128)) 4 (ZLit 0)
  ; MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 132)) 4
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 136)) 8 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 144)) 4 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 148)) 2 (ZLit 1024)
  ; MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 150)) 2
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 152)) 8 (ZMul (ZLit 4096) (ZV 227))
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 160)) 65376
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 228)) (ZLit 2147450880)) 8192
  ; MFill (ZAdd (ZMul (ZLit 512) (ZV 228)) (ZLit 2147450880)) 8192 254
  ; MZeroC (ZAdd (ZMul (ZLit 512) (ZV 228)) (ZLit 2147459072)) 0
  ; MWr (ZMul (ZLit 4096) (ZV 245)) 4096
  ; MCell (ZMul (ZLit 4096) (ZV 245)) 8 (ZMul (ZLit 4096) (ZV 228))
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 245)) (ZLit 8)) 4088
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 245)) (ZLit 2147450880)) 512
  ; MZero (ZAdd (ZMul (ZLit 512) (ZV 245)) (ZLit 2147450880)) 512
  ; MWr (ZMul (ZLit 4096) (ZV 310)) 4096
  ; MZeroC (ZMul (ZLit 4096) (ZV 310)) 24
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 310)) (ZLit 24)) 8 (ZLit 6113680)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 310)) (ZLit 32)) 8 (ZLit 0)
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 310)) (ZLit 40)) 4056
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 310)) (ZLit 2147450880)) 512
  ; MZero (ZAdd (ZMul (ZLit 512) (ZV 310)) (ZLit 2147450880)) 512
  ; MWr (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; MZeroC (ZMul (ZLit 4096) (ZV 377)) 88
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 377)) (ZLit 88)) 8 (ZLit 20)
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 377)) (ZLit 96)) 11571104
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 377)) (ZLit 2147450880)) 1446400
  ; MZero (ZAdd (ZMul (ZLit 512) (ZV 377)) (ZLit 2147450880)) 1446400
  ; MWr (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; MZeroC (ZMul (ZLit 4096) (ZV 453)) 16
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 24)) 4 (ZLit 0)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 28)) 4 (ZLit 1)
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 32)) 1048544
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 453)) (ZLit 2147450880)) 131072
  ; MZero (ZAdd (ZMul (ZLit 512) (ZV 453)) (ZLit 2147450880)) 131072
  ; MWr (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 8)) 8 (ZLit Symbols.Asan.s___asan_register_globals_pd0)
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 454)) (ZLit 2147450880)) 1048576
  ; MZero (ZAdd (ZMul (ZLit 512) (ZV 454)) (ZLit 2147450880)) 1048576
  ; MWr (ZMul (ZLit 4096) (ZV 471)) 4096
  ; MCell (ZMul (ZLit 4096) (ZV 471)) 8 (ZLit 12297829379609722881)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 471)) (ZLit 8)) 8 (ZLit Symbols.Asan.Sec.s_asan_globals)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 471)) (ZLit 16)) 8 (ZLit 647920)
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 471)) (ZLit 24)) 4072
  ; MWr (ZAdd (ZMul (ZLit 512) (ZV 471)) (ZLit 2147450880)) 512
].

Definition asan_pure_facts_r30 : list pfact := [
  PVar 0 4294901760 4294967295
  ; PVar 1 1 1024
  ; PVar 2 0 256
  ; PVar 3 0 131071
  ; PVar 4 0 280000
  ; PVar 5 1527 525815
  ; PVar 6 0 255
  ; PVar 7 0 131071
  ; PVar 8 0 4294967294
  ; PVar 9 0 4194303
  ; PVar 10 0 7
  ; PVar 44 1 4194303
  ; PVar 78 1527 34359736304
  ; PVar 207 1527 34359735410
  ; PVar 208 4295491576 34326181871
  ; PVar 209 0 15
  ; PVar 226 1527 34359734272
  ; PVar 227 1 34359736319
  ; PVar 228 1527 34359736304
  ; PVar 245 1 34359736319
  ; PVar 310 1 34359736319
  ; PVar 311 1 34359736319
  ; PVar 344 0 1
  ; PVar 344 0 1
  ; PVar 377 1527 34359733495
  ; PVar 394 1527 524277
  ; PVar 394 1527 524277
  ; PVar 395 1 34359736319
  ; PVar 396 1 34359736319
  ; PVar 396 1 34359736319
  ; PVar 397 1 34359736319
  ; PVar 452 6254592 2153746432
  ; PVar 453 1527 34359736064
  ; PVar 454 1527 34359734272
  ; PVar 471 1 34359736319
  ; PRange (ZAdd (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit (-4096)) (ZV 344))) (ZLit 3935)) 0 4095
  ; PRange (ZAdd (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit (-4096)) (ZV 344))) (ZLit 3935)) 0 4095
  ; PRange (ZAdd (ZMul (ZLit (-4096)) (ZV 209)) (ZAnd (ZMul (ZLit 4096) (ZV 208)) (ZLit 65535))) 0 0
  ; PRange (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZMul (ZLit 8) (ZV 4)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10))))))) (ZLit 200)) 140735340871872 140737488355328
  ; PRange (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZAdd (ZV 1) (ZAdd (ZV 2) (ZAdd (ZV 4) (ZAdd (ZMul (ZLit 2) (ZV 6)) (ZMul (ZLit 512) (ZV 10))))))) 17591917608961 17592186044391
  ; PRange (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) 140735340871680 140737488355136
  ; PRange (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) 140735340871680 140737488351232
  ; PRange (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZAdd (ZMul (ZLit 2) (ZV 6)) (ZMul (ZLit 512) (ZV 10)))) 17591917608960 17592186044392
  ; PDisj (ZAdd (ZAdd (ZMul (ZLit 512) (ZV 208)) (ZMul (ZLit (-512)) (ZV 209))) (ZLit 19327328256)) 512 (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) 512
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 207)) (ZLit 2147450880)) 465920 (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) 512
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 207)) (ZLit 2147450880)) 465920 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 208)) (ZLit 2147450880)) 17179877888 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 226)) (ZLit 2147450880)) 1048576 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 227)) (ZLit 2147450880)) 512 (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) 512
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 227)) (ZLit 2147450880)) 512 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 228)) (ZLit 2147450880)) 8192 (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) 512
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 228)) (ZLit 2147450880)) 8192 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 245)) (ZLit 2147450880)) 512 (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) 512
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 245)) (ZLit 2147450880)) 512 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 310)) (ZLit 2147450880)) 512 (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) 512
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 310)) (ZLit 2147450880)) 512 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) 512 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 377)) (ZLit 2147450880)) 1446400 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 394)) (ZLit 2147450880)) 1024 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 395)) (ZLit 2147450880)) 1024 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 396)) (ZLit 2147450880)) 512 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 397)) (ZLit 2147450880)) 512 (ZLit 2147459072) 773632
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 78)) (ZLit 2147450880)) 8192 (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) 512
  ; PDisj (ZAdd (ZMul (ZLit 512) (ZV 78)) (ZLit 2147450880)) 8192 (ZLit 2147459072) 773632
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 208)) 137439023104
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 226)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 227)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 228)) 65536
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 245)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 310)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 311)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 226)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 227)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 228)) 65536
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 245)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 310)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 311)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 227)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 228)) 65536
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 245)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 310)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 311)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZLit 65536) 6189056
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 228)) 65536
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 245)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 310)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 311)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 245)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 310)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 311)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZLit 65536) 6189056
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZMul (ZLit 4096) (ZV 310)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZMul (ZLit 4096) (ZV 311)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 245)) 4096 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZLit 65536) 6189056
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 311)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 311)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 311)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 311)) 4096 (ZLit 65536) 6189056
  ; PDisj (ZMul (ZLit 4096) (ZV 311)) 4096 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 394)) 8192 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 395)) 8192 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 395)) 8192 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 396)) 4096 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 396)) 4096 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 397)) 4096 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 471)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 471)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 471)) 4096 (ZLit 65536) 6189056
  ; PDisj (ZMul (ZLit 4096) (ZV 471)) 4096 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8388608))) 12582912
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZLit 2147446784) 17592186048512
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 207)) 3727360
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 208)) 137439023104
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 226)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 227)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 228)) 65536
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 245)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 310)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 311)) 4096
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 377)) 11571200
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 453)) 1048576
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 454)) 8388608
  ; PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 471)) 4096
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 207)) (ZLit 2147450880)) (ZLit 465920) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 208)) (ZLit 2147450880)) (ZLit 17179877888) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 226)) (ZLit 2147450880)) (ZLit 1048576) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 227)) (ZLit 2147450880)) (ZLit 512) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 228)) (ZLit 2147450880)) (ZLit 8192) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 245)) (ZLit 2147450880)) (ZLit 512) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 310)) (ZLit 2147450880)) (ZLit 512) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 311)) (ZLit 2147450880)) (ZLit 512) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 377)) (ZLit 2147450880)) (ZLit 1446400) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 394)) (ZLit 2147450880)) (ZLit 1024) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 395)) (ZLit 2147450880)) (ZLit 1024) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 396)) (ZLit 2147450880)) (ZLit 512) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 397)) (ZLit 2147450880)) (ZLit 512) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
  ; PDisjS (ZAdd (ZMul (ZLit 512) (ZV 78)) (ZLit 2147450880)) (ZLit 8192) (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))
].

Definition asan_mem_facts_w1 : list mfact := [
  MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL10stackStoreE) 8 (ZLit 3)
  ; MCell (ZLit 1521888) 4 (ZLit 3)
  ; MCell (ZLit 4634560) 4 (ZLit 1)
  ; MImg 1521896 4634560
  ; MImg 4634564 5781720
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) 8 (ZLit 1368218649204858810)
  ; MCell (ZMul (ZLit 4096) (ZV 454)) 8 (ZLit 2)
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 16)) 8 (ZLit Symbols.Asan.s___asan_register_elf_globals_p38)
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 24)) 8388584
].

Definition asan_mem_facts_w2 : list mfact := [
  MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL10stackStoreE) 8 (ZLit 2)
  ; MCell (ZLit 1521888) 4 (ZLit 2)
  ; MCell (ZLit 5410488) 4 (ZLit 1)
  ; MImg 1521896 5410488
  ; MImg 5410492 5781720
  ; MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) 8 (ZLit 11531633707311863160)
  ; MCell (ZMul (ZLit 4096) (ZV 454)) 8 (ZLit 1)
  ; MZero (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 16)) 8388592
].

Definition asan_pure_facts_w1 : list pfact := [
  PRange (ZAdd (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit (-4096)) (ZV 344))) (ZLit 3935)) 0 4030
].

Definition asan_pure_facts_w2 : list pfact := [
  PRange (ZAdd (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit (-4096)) (ZV 344))) (ZLit 3935)) 4031 4095
].

Definition asan_vis_app : list (zexp * zexp) := [
  (ZMul (ZLit 4096) (ZV 471), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 454), ZLit 8388608)
  ; (ZMul (ZLit 4096) (ZV 453), ZLit 1048576)
  ; (ZMul (ZLit 4096) (ZV 377), ZLit 11571200)
  ; (ZMul (ZLit 4096) (ZV 310), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 245), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 228), ZLit 65536)
  ; (ZMul (ZLit 4096) (ZV 227), ZLit 4096)
  ; (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 207), ZLit 3727360)
  ; (ZMul (ZLit 4096) (ZV 78), ZLit 65536)
  ; (ZLit 65536, ZLit 6189056)
  ; (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608)), ZAdd (ZAdd (ZMul (ZLit (-32768)) (ZV 0)) (ZMul (ZLit (-4096)) (ZV 10))) (ZLit 140737496743936))
].
Definition asan_ghost : list (zexp * zexp) := [
  (ZMul (ZLit 4096) (ZV 311), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 394), ZLit 8192)
  ; (ZAdd (ZMul (ZLit 4096) (ZV 395)) (ZLit 4096), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 396), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 397), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 394), ZLit 8192)
  ; (ZMul (ZLit 4096) (ZV 397), ZLit 4096)
  ; (ZAdd (ZMul (ZLit 4096) (ZV 395)) (ZLit 4096), ZLit 4096)
  ; (ZMul (ZLit 4096) (ZV 396), ZLit 4096)
].
Definition asan_vis : list (zexp * zexp) := asan_vis_app ++ asan_ghost.

Definition asan_ledger : list lentry := [
  LMap (ZMul (ZLit 4096) (ZV 471)) 4096 KRW
  ; LMap (ZMul (ZLit 4096) (ZV 454)) 8388608 KRWLAZY
  ; LMap (ZMul (ZLit 4096) (ZV 453)) 1048576 KRW
  ; LFog 8192
  ; LFog 8192
  ; LMap (ZMul (ZLit 4096) (ZV 377)) 11571200 KRW
  ; LMap (ZMul (ZLit 4096) (ZV 310)) 4096 KRW
  ; LMap (ZMul (ZLit 4096) (ZV 245)) 4096 KRW
  ; LMap (ZMul (ZLit 4096) (ZV 228)) 65536 KRW
  ; LMap (ZMul (ZLit 4096) (ZV 227)) 4096 KRW
  ; LMap (ZMul (ZLit 4096) (ZV 226)) 8388608 KNONELAZY
  ; LMap (ZMul (ZLit 4096) (ZV 208)) 137439023104 KRW
  ; LMap (ZMul (ZLit 4096) (ZV 207)) 3727360 KRW
  ; LMap (ZMul (ZLit 4096) (ZV 78)) 65536 KRW
  ; LMap (ZLit 2201439137792) 15392894357504 KRWLAZY
  ; LMap (ZLit 2415882240) 2199023255552 KNONELAZY
  ; LMap (ZLit 2147446784) 268435456 KRWLAZY
].

Definition asan_totsz_r30 : Z := 17729664417792.
Definition asan_ylo_r30 : Z := 23387528589312.
Definition asan_eager : Z := 16515072.
Definition asan_abytes : Z := 2460728320.

(* ===================================================================================================== *)
(* The main-entry exports.
   - The start-up plans move every variable >= 15 by 4 (AsanRenum.rv 15 4). The lists keep the plans' own numbering and
     are justified against the states AFTER the rename (rz / rmf / rpf / rvis / rle below).
   - 27 facts of the *_r30 lists describe the argument area of another stack layout (a 10-pair auxv, argv at +184, 8 MB
     of stack below sp), not this model's: drop_ix leaves them out. The stack fact here is asan_stack_fact
     (6144513 bytes below sp); the argv[0] / argv[1] pointer facts are asan_argv_facts, by rseq. *)
(* ===================================================================================================== *)

Definition drop_ix {T : Type} (ixs : list nat) (l : list T) : list T :=
  map snd (filter (fun p => negb (existsb (Nat.eqb (fst p)) ixs)) (combine (seq 0 (length l)) l)).

Definition usp_z : zexp := ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10))).
(* the stack known writable below sp (stack_max_size less the largest argument block) *)
Definition ASTK : Z := 6144513.
Definition asan_stack_fact : mfact := MWr (ZAdd usp_z (ZLit (- ASTK))) ASTK.

Definition asan_mem_facts : list mfact := asan_stack_fact :: drop_ix (233 :: 396 :: seq 404 22)%nat asan_mem_facts_r30.
(* the list is stored COMPUTED (Eval vm_compute), not as the drop_ix expression: a kernel conversion between plist727 w
   and its unfolding otherwise evaluates drop_ix's unary-nat filter lazily, which takes over an hour at MainEntry's Qed.
   Same list, same elements. *)
Definition asan_pure_facts : list pfact := Eval vm_compute in drop_ix [4; 38; 39]%nat asan_pure_facts_r30.
Lemma asan_pure_facts_drop : asan_pure_facts = drop_ix [4; 38; 39]%nat asan_pure_facts_r30.
Proof. vm_compute. reflexivity. Qed.

(* argv[0] / argv[1]; the auxv holds 27 + 2 r pairs (r = the kernel build's rseq bit) *)
Definition argv0_z (r : Z) : zexp :=
  ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZV 4)
    (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZAdd (ZMul (ZLit 4096) (ZV 10)) (ZMul (ZLit 8) (ZV 11)))))))) (ZLit (472 + 32 * r)).
Definition argv1_z (r : Z) : zexp :=
  ZMul (ZLtu (ZLit 1) (ZV 1))
    (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 8) (ZV 1)) (ZAdd (ZMul (ZLit 8) (ZV 2)) (ZAdd (ZV 3) (ZAdd (ZV 4)
      (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZAdd (ZMul (ZLit 4096) (ZV 10)) (ZMul (ZLit 8) (ZV 11))))))))) (ZLit (473 + 32 * r))).
Definition asan_argv_facts (r : Z) : list mfact :=
  [MRo (ZAdd usp_z (ZLit 8)) 8 (argv0_z r); MRo (ZAdd usp_z (ZLit 16)) 8 (argv1_z r)].

Definition asan_totsz : Z := 17729664630784.   (* asan_totsz_r30 + 212992 (52 pages) *)
Definition asan_ylo : Z := 23387528507392.     (* asan_ylo_r30 - 81920: 20 pages for the vDSO pair's reservation *)

(* --- the rename --- *)
Fixpoint rz (e : zexp) : zexp :=
  match e with
  | ZLit z => ZLit z
  | ZV n => ZV (rv 15 4 n)
  | ZAdd a b => ZAdd (rz a) (rz b)
  | ZMul a b => ZMul (rz a) (rz b)
  | ZAnd a b => ZAnd (rz a) (rz b)
  | ZLtu a b => ZLtu (rz a) (rz b)
  end.
Definition rmf (f : mfact) : mfact :=
  match f with
  | MCell a w v => MCell (rz a) w (rz v)
  | MZeroC a n => MZeroC (rz a) n
  | MRo a w v => MRo (rz a) w (rz v)
  | MZero a n => MZero (rz a) n
  | MFill a n c => MFill (rz a) n c
  | MImg lo hi => MImg lo hi
  | MWr a n => MWr (rz a) n
  | MZeroS a n => MZeroS (rz a) (rz n)
  | MWrS a n => MWrS (rz a) (rz n)
  end.
Definition rpf (f : pfact) : pfact :=
  match f with
  | PVar n lo hi => PVar (rv 15 4 n) lo hi
  | PRange e lo hi => PRange (rz e) lo hi
  | PDisj a1 n1 a2 n2 => PDisj (rz a1) n1 (rz a2) n2
  | PDisjS a1 n1 a2 n2 => PDisjS (rz a1) (rz n1) (rz a2) (rz n2)
  end.
Definition rvis (l : list (zexp * zexp)) : list (zexp * zexp) := map (fun p => (rz (fst p), rz (snd p))) l.
Definition rle (e : lentry) : lentry := match e with LMap b n k => LMap (rz b) n k | LFog n => LFog n end.

(* --- the justification, one boolean per (hole, rseq) --- *)
Definition mlist727 (w : bool) (r : Z) : list mfact :=
  asan_mem_facts ++ (if w then asan_mem_facts_w1 else asan_mem_facts_w2) ++ asan_argv_facts r.
Definition plist727 (w : bool) : list pfact :=
  asan_pure_facts ++ (if w then asan_pure_facts_w1 else asan_pure_facts_w2).
Definition hs727 (w : bool) (r : Z) : acs := if w then rsel r HS2_1_r0 HS2_1_r1 else rsel r HS2_2_r0 HS2_2_r1.
Definition just727 (w : bool) (r : Z) : bool :=
  let hs := hs727 w r in
  let kn := s_know (a_ss hs) in
  let vr := var_ranges kn in
  forallb (mjustify kn vr 65536 6254592) (map rmf (mlist727 w r))
  && forallb (pjustify kn vr) (map rpf (plist727 w))
  && vis_match vr (a_vis hs) (rvis asan_vis_app) && vis_match vr (a_ghost hs) (rvis asan_ghost)
  && ledger_xmatch vr (a_maps hs) (map rle asan_ledger)
  && Z.eqb (a_totsz hs) asan_totsz && Z.eqb (a_ylo hs) asan_ylo
  && Z.eqb (a_eager hs) asan_eager && Z.eqb (a_abytes hs) asan_abytes.

Lemma just727_ok : forall w r, r = 0 \/ r = 1 -> just727 w r = true.
Proof.
  unfold just727. rewrite mjustify_lazy_eq, pjustify_lazy_eq.
  intros [|] r [-> | ->]; vm_cast_no_check (@eq_refl bool true).
Qed.
