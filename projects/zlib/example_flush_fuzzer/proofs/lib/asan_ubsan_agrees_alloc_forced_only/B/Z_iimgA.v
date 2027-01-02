(* reloc-zl14c 3b6ee14c033994839a913eba7df32150 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := 0x24140.
Definition ZA_DISTFIX : Z := 0x24b40.
Definition ZA_ORDER : Z := 0x23a60.
Definition ZA_IMSGS : list Z :=
  [0x23ac0; 0x23b00; 0x23b40; 0x23b80; 0x23bc0; 0x23c00; 0x23c40; 0x23c80; 0x23ce0; 0x23d20; 0x23d60; 0x23dc0; 0x23e00;
   0x23e40; 0x23e80; 0x23ec0; 0x23f00; 0x23f40;
     0x24ca0; 0x24c60; 0x24c20].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
