(* w5b-carry (          ): AS/AsanTablesA.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* [B14]                         DEV d1 (the B start-up chain behind AsanInit): rw_len is img_hi - rw_lo =          -         =         , the B 1.4         's rw window (segments 2 and 3:         + 0x2000,         +         ); the pass had left ASan's          moved by +0x800.  ASAN_A_TEXT_N is ASan's value and is read only by AsanPlanImages' unused AITAB. *)
(* w5a-carry (            ): AS/AsanTablesA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 11fb6d9e800a6d34b885893c419181ae *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_A : atable :=
  {| img_lo := 0x10000; img_hi := 0x5ff000; n_res := 4; shadow_off := 0x7fff8000;
     a_entry := (symaddr (Symbols.Asan.s__ZNK6__asan13AsanChunkView8UsedSizeEv + 0x4)%Z); rw_lo := 0xc0000; rw_len := 0x53f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x6892c; x_imemcpy := 0x688b0; x_memset := 0xba648; x_memcpy := 0xba244; x_memiszero := 0x68e5c;
     x_istrncpy := 0x68d58; x_sealed := 0x1182d; x_popfree := 0x3b27c;
     x_sniff := (symaddr (Symbols.Asan.s__ZN11__sanitizer19ReadLongProcessNameEPcm + 0xa8)%Z); sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xb003c; x_envscan_k := (symaddr (Symbols.Asan.s_enframe + 0x40)%Z); x_pnscan := 0xb0100; x_pnscan_k := (symaddr (Symbols.Asan.s_enframe + 0x104)%Z);
     stops_more := [(symaddr (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE21ReleaseFreeMemoryToOSINS_12MemoryMapperIS5_EEEEvPjmmmPT_m + 0x40)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm + 0x1ec)%Z); (symaddr (Symbols.Asan.s___asan_poison_memory_region + 0xac)%Z); (symaddr (Symbols.Asan.s__ZN6__asan22InitializeShadowMemoryEv + 0x210)%Z); (symaddr (Symbols.Asan.s__ZN6__asan22InitializeShadowMemoryEv + 0x224)%Z); (symaddr (Symbols.Asan.s__ZN6__asan22InitializeShadowMemoryEv + 0x238)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer18ReportErrorSummaryEPKcS1_ + 0x48)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer35RemoveANSIEscapeSequencesFromStringEPc + 0x4)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer24InternalMmapVectorNoCtorINS_12_GLOBAL__N_18TlsBlockELb0EE7ReallocEm + 0x3c)%Z); (symaddr Symbols.Asan.s__ZN11__sanitizerL23SealedRepairReservationEmm); (symaddr (Symbols.Asan.s__ZN11__sanitizer15StartSubprocessEPKcPKS1_S3_iii + 0x94)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer13Addr2LinePool11SendCommandEPKcm + 0x94)%Z)];
     x_hsort := (symaddr (Symbols.Asan.s___asan_memcpy + 0xdc)%Z) |}.

Definition ASAN_A_TEXT_LO : Z := (symaddr (Symbols.Asan.s__ZNK6__asan13AsanChunkView8UsedSizeEv + 0x4)%Z).
Definition ASAN_A_TEXT_N : nat := 136096.
Definition ASAN_A_MAIN : Z := (symaddr (Symbols.Asan.s_main + 0x240)%Z).
Definition asan_a_init (r : bool) : acs := init_acs_of r ASAN_A.   (*                      r = CONFIG_RSEQ, lps          *)
