(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): AS/AsanTablesA.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* [B14]                         DEV d1 (the B start-up chain behind AsanInit): rw_len is img_hi - rw_lo =          -         =         , the B 1.4         's rw window (segments 2 and 3:         + 0x2000,         +         ); the pass had left ASan's          moved by +0x800.  ASAN_A_TEXT_N is ASan's value and is read only by AsanPlanImages' unused AITAB. *)
(* w5a-carry (            ): AS/AsanTablesA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 11fb6d9e800a6d34b885893c419181ae *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_A : atable :=
  {| img_lo := 0x10000; img_hi := 0x5ff000; n_res := 4; shadow_off := 0x7fff8000;
     a_entry := (symaddr Symbols.AsanUbsan.s__start); rw_lo := 0xc0000; rw_len := 0x53f000; ph_addr_z := 0x10040;
       ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x6892c; x_imemcpy := 0x688b0; x_memset := 0xba648; x_memcpy := 0xba244; x_memiszero := 0x68e5c;
     x_istrncpy := 0x68d58; x_sealed := 0x1182d; x_popfree := 0x3b27c;
     x_sniff := (symaddr (Symbols.AsanUbsan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv + 0x34)); sniff_tab := 0;
       sniff_cell := 0;
     x_envscan := 0xb003c; x_envscan_k := (symaddr (Symbols.AsanUbsan.s___init_libc + 0x44)); x_pnscan := 0xb0100;
       x_pnscan_k := (symaddr (Symbols.AsanUbsan.s___init_libc + 0x108));
     stops_more := [(symaddr (Symbols.AsanUbsan.s__ZN11__sanitizer29SealedHangOnAllocationFailureEv + 0x24)); (symaddr
       (Symbols.AsanUbsan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x190));
       (symaddr (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh + 0x4a4)); (symaddr
       (Symbols.AsanUbsan.s__ZN6__asan19SealedReserveShadowEv + 0x1b0)); (symaddr
       (Symbols.AsanUbsan.s__ZN6__asan19SealedReserveShadowEv + 0x1c4)); (symaddr
       (Symbols.AsanUbsan.s__ZN6__asan19SealedReserveShadowEv + 0x1d8)); (symaddr
       (Symbols.AsanUbsan.s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib + 0x30)); (symaddr
       (Symbols.AsanUbsan.s__ZN11__sanitizer25ReportMunmapFailureAndDieEPvmib + 0x28)); (symaddr
       (Symbols.AsanUbsan.s__ZN11__sanitizer16MapDynamicShadowEmmmRmm + 0x158)); (symaddr
       (Symbols.AsanUbsan.s__ZN11__sanitizer18MmapFixedNoReserveEmmPKc + 0xc4)); (symaddr
       (Symbols.AsanUbsan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm + 0xc4)); (symaddr
       Symbols.AsanUbsan.s__ZN11__sanitizer18InternalSymbolizer5FlushEv)];
     x_hsort := (symaddr Symbols.AsanUbsan.s__ZN11__sanitizer4SortI10ioctl_desc18ioctl_desc_compareEEvPT_mT0_) |}.

Definition ASAN_A_TEXT_LO : Z := (symaddr Symbols.AsanUbsan.s__start).
Definition ASAN_A_TEXT_N : nat := 136096.
Definition ASAN_A_MAIN : Z := (symaddr Symbols.AsanUbsan.s_main).
Definition asan_a_init (r : bool) : acs := init_acs_of r ASAN_A.   (*                      r = CONFIG_RSEQ, lps          *)
