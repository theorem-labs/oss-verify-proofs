(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_dimgA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := 0x241e0.
Definition ZA_DISTFIX : Z := 0x24be0.
Definition ZA_ORDER : Z := 0x23b00.
Definition ZA_IMSGS : list Z :=
  [0x23b60; 0x23ba0; 0x23be0; 0x23c20; 0x23c60; 0x23ca0; 0x23ce0; 0x23d20; 0x23d80; 0x23dc0; 0x23e00; 0x23e60; 0x23ea0;
   0x23ee0; 0x23f20; 0x23f60; 0x23fa0; 0x23fe0;
     0x24d40; 0x24d00; 0x24cc0].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
