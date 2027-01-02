(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_B : atable :=
  {| img_lo := 0x10000; img_hi := 0x61d000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x34b0c; rw_lo := 0xbe000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x6836c; x_imemcpy := 0x682f0; x_memset := 0xb8870; x_memcpy := 0xb846c; x_memiszero := 0x6889c;
     x_istrncpy := 0x68798; x_sealed := 0x11825; x_popfree := 0x3afd8;
     x_sniff := 0x699b4; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xae270; x_envscan_k := 0xae27c; x_pnscan := 0xae334; x_pnscan_k := 0xae340;
     stops_more := [0x38c4c; 0x3a270; 0x58314; 0x5e91c; 0x5e930; 0x5e944; 0x643e8; 0x644b8; 0x719e4; 0x728f0; 0x72a80; 0x7c7d8];
     x_hsort := 0x558dc |}.

Definition ASAN_B_TEXT_LO : Z := 0x34b0c.
Definition ASAN_B_TEXT_N : nat := 139648.
Definition ASAN_B_MAIN : Z := 0x849f4.
Definition asan_b_init (r : Z) : acs := init_acs_of r ASAN_B.
