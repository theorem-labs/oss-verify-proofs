(* reloc-zl14c 46efbbcb5f0753d36c721493feca7a15 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Z_dimgA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := 0x241c0.
Definition ZA_DISTFIX : Z := 0x24bc0.
Definition ZA_ORDER : Z := 0x23ae0.
Definition ZA_IMSGS : list Z :=
  [0x23b40; 0x23b80; 0x23bc0; 0x23c00; 0x23c40; 0x23c80; 0x23cc0; 0x23d00; 0x23d60; 0x23da0; 0x23de0; 0x23e40; 0x23e80;
   0x23ec0; 0x23f00; 0x23f40; 0x23f80; 0x23fc0;
     0x24d20; 0x24ce0; 0x24ca0].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
