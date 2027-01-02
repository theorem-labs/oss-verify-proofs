(* reloc-zl14c dd464f37b10aee1598b23a0709cd6bc4 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_A : atable :=
  {| img_lo := 0x10000; img_hi := 0x61a000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x348a0; rw_lo := 0xbb000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x68040; x_imemcpy := 0x67fc4; x_memset := 0xb50d8; x_memcpy := 0xb4cd4; x_memiszero := 0x68570;
     x_istrncpy := 0x6846c; x_sealed := 0x11825; x_popfree := 0x3ad6c;
     x_sniff := 0x69688; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xaaadc; x_envscan_k := 0xaaae8; x_pnscan := 0xaaba0; x_pnscan_k := 0xaabac;
     stops_more := [0x389e0; 0x3a004; 0x57fe8; 0x5e5f0; 0x5e604; 0x5e618; 0x640bc; 0x6418c; 0x716b8; 0x725c4; 0x72754; 0x7c4ac];
     x_hsort := 0x555b0 |}.

Definition ASAN_A_TEXT_LO : Z := 0x348a0.
Definition ASAN_A_TEXT_N : nat := 136312.
Definition ASAN_A_MAIN : Z := 0x846c8.
Definition asan_a_init (r : Z) : acs := init_acs_of r ASAN_A.
