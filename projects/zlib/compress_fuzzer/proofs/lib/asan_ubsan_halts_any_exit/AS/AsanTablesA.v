(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the ASan table gains the n_resx and p_resx fields, and the initial state is a function of the rseq flag. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanTablesA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 1 of its 19 lines of code is new or changed and 1 line of the source is left out. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_A : atable :=
  {| img_lo := 0x10000; img_hi := 0x61a000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x34970; rw_lo := 0xbb000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x681d0; x_imemcpy := 0x68154; x_memset := 0xb4ee0; x_memcpy := 0xb4adc; x_memiszero := 0x68700;
     x_istrncpy := 0x685fc; x_sealed := 0x11884; x_popfree := 0x3ae3c;
     x_sniff := 0x69818; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xaa8e0; x_envscan_k := 0xaa8ec; x_pnscan := 0xaa9a4; x_pnscan_k := 0xaa9b0;
     stops_more := [0x38ab0; 0x3a0d4; 0x58178; 0x5e780; 0x5e794; 0x5e7a8; 0x6424c; 0x6431c; 0x71848; 0x72754; 0x728e4; 0x7c63c];
     x_hsort := 0x55740 |}.

Definition ASAN_A_TEXT_LO : Z := 0x34970.
Definition ASAN_A_TEXT_N : nat := 136125.
Definition ASAN_A_MAIN : Z := 0x84858.
Definition asan_a_init (r : Z) : acs := init_acs_of r ASAN_A.
