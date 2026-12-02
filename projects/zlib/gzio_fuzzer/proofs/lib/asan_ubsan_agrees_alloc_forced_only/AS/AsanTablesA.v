(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the ASan table gains the n_resx and p_resx fields, and the initial state is a function of the rseq flag. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanTablesA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 1 of its 19 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/AS/AsanTablesA.v of this fuzz target, with its module paths and numbers changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import APC.

Definition ASAN_A : atable :=
  {| img_lo := 0x10000; img_hi := 0x624000; n_res := 4; n_resx := 2; p_resx := 20; shadow_off := 0x7fff8000;
     a_entry := 0x35870; rw_lo := 0xc5000; rw_len := 0x55f000; ph_addr_z := 0x10040; ph_ent_z := 56; ph_num_z := 11;
     x_imemset := 0x698a4; x_imemcpy := 0x69828; x_memset := 0xbf604; x_memcpy := 0xbf1d0; x_memiszero := 0x69dd4;
     x_istrncpy := 0x69cd0; x_sealed := 0x11835; x_popfree := 0x3bc5c;
     x_sniff := 0x6aeec; sniff_tab := 0; sniff_cell := 0;
     x_envscan := 0xb4f88; x_envscan_k := 0xb4f94; x_pnscan := 0xb504c; x_pnscan_k := 0xb5058;
     stops_more := [0x398d0; 0x3aef4; 0x59bb0; 0x5ff68; 0x5ff7c; 0x5ff90; 0x65920; 0x659f0; 0x72f1c; 0x73e28; 0x73fb8; 0x7dd10];
     x_hsort := 0x56b80 |}.

Definition ASAN_A_TEXT_LO : Z := 0x35870.
Definition ASAN_A_TEXT_N : nat := 136896.
Definition ASAN_A_MAIN : Z := 0x85f2c.
Definition asan_a_init (r : Z) : acs := init_acs_of r ASAN_A.
