(* reloc-zl14c 1240c131d9f1c33042af896f2f369e0f *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_B : atable :=
  {| img_lo := 0x10000; img_hi := 0x61d000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x34a38; rw_lo := 0xbd000; rw_len := 0x560000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x681d8; x_imemcpy := 0x6815c; x_memset := 0xb7bbc; x_memcpy := 0xb77b8; x_memiszero := 0x68708;
     x_istrncpy := 0x68604; x_sealed := 0x11825; x_popfree := 0x3af04;
     x_sniff := 0x69820; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xad5c0; x_envscan_k := 0xad5cc; x_pnscan := 0xad684; x_pnscan_k := 0xad690;
     stops_more := [0x38b78; 0x3a19c; 0x58180; 0x5e788; 0x5e79c; 0x5e7b0; 0x64254; 0x64324; 0x71850; 0x7275c; 0x728ec; 0x7c644];
     x_hsort := 0x55748 |}.

Definition ASAN_B_TEXT_LO : Z := 0x34a38.
Definition ASAN_B_TEXT_N : nat := 138914.
Definition ASAN_B_MAIN : Z := 0x84860.
Definition asan_b_init (r : Z) : acs := init_acs_of r ASAN_B.
