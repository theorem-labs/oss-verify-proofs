(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the ASan table gains the n_resx and p_resx fields, and the initial state is a function of the rseq flag. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanTablesB.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 1 of its 19 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/AS/AsanTablesB.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_B : atable :=
  {| img_lo := 0x10000; img_hi := 0x627000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x35a74; rw_lo := 0xc8000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x69aa8; x_imemcpy := 0x69a2c; x_memset := 0xc1f0c; x_memcpy := 0xc1ad8; x_memiszero := 0x69fd8;
     x_istrncpy := 0x69ed4; x_sealed := 0x11835; x_popfree := 0x3be60;
     x_sniff := 0x6b0f0; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xb7890; x_envscan_k := 0xb789c; x_pnscan := 0xb7954; x_pnscan_k := 0xb7960;
     stops_more := [0x39ad4; 0x3b0f8; 0x59db4; 0x6016c; 0x60180; 0x60194; 0x65b24; 0x65bf4; 0x73120; 0x7402c; 0x741bc; 0x7df14];
     x_hsort := 0x56d84 |}.

Definition ASAN_B_TEXT_LO : Z := 0x35a74.
Definition ASAN_B_TEXT_N : nat := 139417.
Definition ASAN_B_MAIN : Z := 0x86130.
Definition asan_b_init (r : Z) : acs := init_acs_of r ASAN_B.
