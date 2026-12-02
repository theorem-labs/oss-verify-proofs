                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_dimgA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := 0x240e0.
Definition ZA_DISTFIX : Z := 0x24ae0.
Definition ZA_ORDER : Z := 0x23a00.
Definition ZA_IMSGS : list Z :=
  [0x23a60; 0x23aa0; 0x23ae0; 0x23b20; 0x23b60; 0x23ba0; 0x23be0; 0x23c20; 0x23c80; 0x23cc0; 0x23d00; 0x23d60; 0x23da0;
   0x23de0; 0x23e20; 0x23e60; 0x23ea0; 0x23ee0;
     0x24c40; 0x24c00; 0x24bc0].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
