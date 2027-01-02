                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_B : atable :=
  {| img_lo := 0x10000; img_hi := 0x61c000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x3495c; rw_lo := 0xbd000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x681bc; x_imemcpy := 0x68140; x_memset := 0xb7224; x_memcpy := 0xb6e20; x_memiszero := 0x686ec;
     x_istrncpy := 0x685e8; x_sealed := 0x11825; x_popfree := 0x3ae28;
     x_sniff := 0x69804; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xacc24; x_envscan_k := 0xacc30; x_pnscan := 0xacce8; x_pnscan_k := 0xaccf4;
     stops_more := [0x38a9c; 0x3a0c0; 0x58164; 0x5e76c; 0x5e780; 0x5e794; 0x64238; 0x64308; 0x71834; 0x72740; 0x728d0; 0x7c628];
     x_hsort := 0x5572c |}.

Definition ASAN_B_TEXT_LO : Z := 0x3495c.
Definition ASAN_B_TEXT_N : nat := 138380.
Definition ASAN_B_MAIN : Z := 0x84844.
Definition asan_b_init (r : Z) : acs := init_acs_of r ASAN_B.
