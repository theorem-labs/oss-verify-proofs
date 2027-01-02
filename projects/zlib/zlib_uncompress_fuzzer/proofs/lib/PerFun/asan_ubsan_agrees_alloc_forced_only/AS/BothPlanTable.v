(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); Proof using lines that clear unused section variables on 78 section lemmas. Addresses of these builds
   written as names of their symbol modules, Symbols.Asan and Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: node_droprange and mmap_null call versions of kn_havoc and kn_grant_filter that
   compute the facts' table once (kn_havocM and the new kn_grant_filterM, proved equal in kn_grant_filterM_eq). *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanPlanCore.v, SHA-256
   213b35329481491e9c06cc02bece5c850b6c078b456ad32dcb6a91c72559003a; a part of its source that only one build, or no
   address-sanitizer build, uses; a name that holds an address says this target's symbol and offset; names of files that
   are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothPlanTable.v, SHA-256
   fc5ae9cda9552ded63568e5cb73953ddc2d8084d93f5ca1a2ad9562947b3531c; with the module paths, addresses and sizes of this
   target. *)
(* AS/AsanPlanCore: this library's text, with the edits that linux-process-semantics made to
  theories/Common/AsanPlanCore.v *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AxSymExec3And3More
  AxSymExec3B AsanPlanCore.
Import AxSymExec3And3More.AxSymExec3 AxSymExec3B AsanPlanCore.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanPlanCore_data.
Import ListNotations. Import AX2. Import AX2B. Import AsanPlanCore_data.APC_2 APC.
Open Scope Z_scope.

Definition BOTH : atable :=
  {| img_lo := 0x10000; img_hi := 0x67f000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := Symbols.AsanUbsan.Sec.s_text; rw_lo := 0xcd000; rw_len := 0x5b2000; ph_addr_z := 0x10040; ph_ent_z :=
       56; ph_num_z := 11;
     x_imemset := Symbols.AsanUbsan.s___sanitizer_internal_memset; x_imemcpy :=
       Symbols.AsanUbsan.s___sanitizer_internal_memcpy; x_memset := Symbols.AsanUbsan.s_memset; x_memcpy :=
       Symbols.AsanUbsan.s_memcpy; x_memiszero := Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm;
     x_istrncpy := Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strncpyEPcPKcm; x_sealed :=
       Symbols.AsanUbsan.Sec.s_rodata_p1707; x_popfree :=
       Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_p1bc;
     x_maxva := Symbols.AsanUbsan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34;
     x_envscan := Symbols.AsanUbsan.s___init_libc_p38; x_envscan_k := Symbols.AsanUbsan.s___init_libc_p44; x_pnscan :=
       Symbols.AsanUbsan.s___init_libc_pfc; x_pnscan_k := Symbols.AsanUbsan.s___init_libc_p108;
     stops_more := [Symbols.AsanUbsan.s__ZN11__sanitizer29SealedHangOnAllocationFailureEv_p24;
       Symbols.AsanUbsan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p190;
       Symbols.AsanUbsan.s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib_p30;
       Symbols.AsanUbsan.s__ZN11__sanitizer18MmapFixedNoReserveEmmPKc_pc4;
       Symbols.AsanUbsan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_pc4;
       Symbols.AsanUbsan.s__ZN6__asan19SealedReserveShadowEv_p1b0;
       Symbols.AsanUbsan.s__ZN6__asan19SealedReserveShadowEv_p1c4;
       Symbols.AsanUbsan.s__ZN6__asan19SealedReserveShadowEv_p1d8] |}.
Definition both_init (r : Z) : acs := init_acs_of r BOTH.
