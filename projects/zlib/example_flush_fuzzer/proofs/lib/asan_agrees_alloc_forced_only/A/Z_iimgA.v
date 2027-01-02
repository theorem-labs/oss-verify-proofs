(* reloc-zl14c 33ab460b887ce0d627040a0da11c5681 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_irep Z_dimgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := 0x24160.
Definition ZA_DISTFIX : Z := 0x24b60.
Definition ZA_ORDER : Z := 0x23a80.
Definition ZA_IMSGS : list Z :=
  [0x23ae0; 0x23b20; 0x23b60; 0x23ba0; 0x23be0; 0x23c20; 0x23c60; 0x23ca0; 0x23d00; 0x23d40; 0x23d80; 0x23de0; 0x23e20;
   0x23e60; 0x23ea0; 0x23ee0; 0x23f20; 0x23f60;
     0x24cc0; 0x24c80; 0x24c40].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
