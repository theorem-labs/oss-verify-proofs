(* reloc-zl14c f8920ec39daac51a9e19f7f4b96c609c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_A : atable :=
  {| img_lo := 0x10000; img_hi := 0x61a000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x34840; rw_lo := 0xbb000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x67fe0; x_imemcpy := 0x67f64; x_memset := 0xb5128; x_memcpy := 0xb4d24; x_memiszero := 0x68510;
     x_istrncpy := 0x6840c; x_sealed := 0x11825; x_popfree := 0x3ad0c;
     x_sniff := 0x69628; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xaab2c; x_envscan_k := 0xaab38; x_pnscan := 0xaabf0; x_pnscan_k := 0xaabfc;
     stops_more := [0x38980; 0x39fa4; 0x57f88; 0x5e590; 0x5e5a4; 0x5e5b8; 0x6405c; 0x6412c; 0x71658; 0x72564; 0x726f4; 0x7c44c];
     x_hsort := 0x55550 |}.

Definition ASAN_A_TEXT_LO : Z := 0x34840.
Definition ASAN_A_TEXT_N : nat := 136349.
Definition ASAN_A_MAIN : Z := 0x84668.
Definition asan_a_init (r : Z) : acs := init_acs_of r ASAN_A.
