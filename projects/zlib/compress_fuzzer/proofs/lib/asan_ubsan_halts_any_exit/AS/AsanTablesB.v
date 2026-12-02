(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the ASan table gains the n_resx and p_resx fields, and the initial state is a function of the rseq flag. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanTablesB.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 1 of its 19 lines of code is new or changed and 1 line of the source is left out. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_B : atable :=
  {| img_lo := 0x10000; img_hi := 0x61c000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x34a84; rw_lo := 0xbd000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x682e4; x_imemcpy := 0x68268; x_memset := 0xb7900; x_memcpy := 0xb74fc; x_memiszero := 0x68814;
     x_istrncpy := 0x68710; x_sealed := 0x11884; x_popfree := 0x3af50;
     x_sniff := 0x6992c; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xad300; x_envscan_k := 0xad30c; x_pnscan := 0xad3c4; x_pnscan_k := 0xad3d0;
     stops_more := [0x38bc4; 0x3a1e8; 0x5828c; 0x5e894; 0x5e8a8; 0x5e8bc; 0x64360; 0x64430; 0x7195c; 0x72868; 0x729f8; 0x7c750];
     x_hsort := 0x55854 |}.

Definition ASAN_B_TEXT_LO : Z := 0x34a84.
Definition ASAN_B_TEXT_N : nat := 138649.
Definition ASAN_B_MAIN : Z := 0x8496c.
Definition asan_b_init (r : Z) : acs := init_acs_of r ASAN_B.
