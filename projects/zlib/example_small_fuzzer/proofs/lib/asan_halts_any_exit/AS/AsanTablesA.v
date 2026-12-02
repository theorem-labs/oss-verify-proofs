(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the ASan table gains the n_resx and p_resx fields, and the initial state is a function of the rseq flag. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanTablesA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 1 of its 19 lines of code is new or changed and 1 line of the source is left out. *)



From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_A : atable :=
  {| img_lo := 0x10000; img_hi := 0x619000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x347c8; rw_lo := 0xba000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x68028; x_imemcpy := 0x67fac; x_memset := 0xb47fc; x_memcpy := 0xb43f8; x_memiszero := 0x68558;
     x_istrncpy := 0x68454; x_sealed := 0x11825; x_popfree := 0x3ac94;
     x_sniff := 0x69670; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xaa1fc; x_envscan_k := 0xaa208; x_pnscan := 0xaa2c0; x_pnscan_k := 0xaa2cc;
     stops_more := [0x38908; 0x39f2c; 0x57fd0; 0x5e5d8; 0x5e5ec; 0x5e600; 0x640a4; 0x64174; 0x716a0; 0x725ac; 0x7273c; 0x7c494];
     x_hsort := 0x55598 |}.

Definition ASAN_A_TEXT_LO : Z := 0x347c8.
Definition ASAN_A_TEXT_N : nat := 135858.
Definition ASAN_A_MAIN : Z := 0x846b0.
Definition asan_a_init (r : Z) : acs := init_acs_of r ASAN_A.
