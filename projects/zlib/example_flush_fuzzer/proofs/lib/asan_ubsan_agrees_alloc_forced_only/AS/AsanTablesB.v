(* reloc-zl14c 3016f4ba7b2121db396bfbc40ca28b5c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_B : atable :=
  {| img_lo := 0x10000; img_hi := 0x61c000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x349ac; rw_lo := 0xbd000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x6814c; x_imemcpy := 0x680d0; x_memset := 0xb7b0c; x_memcpy := 0xb7708; x_memiszero := 0x6867c;
     x_istrncpy := 0x68578; x_sealed := 0x11825; x_popfree := 0x3ae78;
     x_sniff := 0x69794; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xad510; x_envscan_k := 0xad51c; x_pnscan := 0xad5d4; x_pnscan_k := 0xad5e0;
     stops_more := [0x38aec; 0x3a110; 0x580f4; 0x5e6fc; 0x5e710; 0x5e724; 0x641c8; 0x64298; 0x717c4; 0x726d0; 0x72860; 0x7c5b8];
     x_hsort := 0x556bc |}.

Definition ASAN_B_TEXT_LO : Z := 0x349ac.
Definition ASAN_B_TEXT_N : nat := 138835.
Definition ASAN_B_MAIN : Z := 0x847d4.
Definition asan_b_init (r : Z) : acs := init_acs_of r ASAN_B.
