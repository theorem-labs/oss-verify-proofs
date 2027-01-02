(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): AS/AsanTablesA.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 11fb6d9e800a6d34b885893c419181ae *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_A : atable :=
  {| img_lo := 0x10000; img_hi := 0x5fc000; n_res := 4; shadow_off := 0x7fff8000;
     a_entry := (symaddr Symbols.Asan.s__start); rw_lo := 0xbd000; rw_len := 0x53f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := (symaddr Symbols.Asan.s___sanitizer_internal_memset); x_imemcpy := (symaddr Symbols.Asan.s___sanitizer_internal_memcpy); x_memset := (symaddr Symbols.Asan.s_memset); x_memcpy := 0xb7648; x_memiszero := (symaddr Symbols.Asan.s__ZN11__sanitizer11mem_is_zeroEPKcm);
     x_istrncpy := (symaddr Symbols.Asan.s__ZN11__sanitizer16internal_strncpyEPcPKcm); x_sealed := (symaddr (Symbols.Asan.Sec.s_rodata + 0x154d)%Z); x_popfree := (symaddr (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm + 0x1bc)%Z);
     x_sniff := (symaddr (Symbols.Asan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv + 0x34)%Z); sniff_tab := 0; sniff_cell := 0;
     x_envscan := (symaddr (Symbols.Asan.s___init_libc + 0x38)%Z); x_envscan_k := (symaddr (Symbols.Asan.s___init_libc + 0x44)%Z); x_pnscan := (symaddr (Symbols.Asan.s___init_libc + 0xfc)%Z); x_pnscan_k := (symaddr (Symbols.Asan.s___init_libc + 0x108)%Z);
     stops_more := [(symaddr (Symbols.Asan.s__ZN11__sanitizer29SealedHangOnAllocationFailureEv + 0x24)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x190)%Z); (symaddr (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh + 0x4a4)%Z); (symaddr (Symbols.Asan.s__ZN6__asan19SealedReserveShadowEv + 0x1b0)%Z); (symaddr (Symbols.Asan.s__ZN6__asan19SealedReserveShadowEv + 0x1c4)%Z); (symaddr (Symbols.Asan.s__ZN6__asan19SealedReserveShadowEv + 0x1d8)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib + 0x30)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer25ReportMunmapFailureAndDieEPvmib + 0x28)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer16MapDynamicShadowEmmmRmm + 0x158)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer18MmapFixedNoReserveEmmPKc + 0xc4)%Z); (symaddr (Symbols.Asan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm + 0xc4)%Z); (symaddr Symbols.Asan.s__ZN11__sanitizer18InternalSymbolizer5FlushEv)];
     x_hsort := (symaddr Symbols.Asan.s__ZN11__sanitizer4SortI10ioctl_desc18ioctl_desc_compareEEvPT_mT0_) |}.

Definition ASAN_A_TEXT_LO : Z := (symaddr Symbols.Asan.s__start).
Definition ASAN_A_TEXT_N : nat := 136096.
Definition ASAN_A_MAIN : Z := (symaddr Symbols.Asan.s_main).
Definition asan_a_init (r : bool) : acs := init_acs_of r ASAN_A.   (*                      r = CONFIG_RSEQ, lps          *)
