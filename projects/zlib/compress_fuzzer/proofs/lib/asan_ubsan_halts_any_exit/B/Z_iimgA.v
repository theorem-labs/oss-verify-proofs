(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_irep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 7 of its 14 lines of code are new or changed and 206 lines of the source are left out. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_dimgA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := 0x24180.
Definition ZA_DISTFIX : Z := 0x24b80.
Definition ZA_ORDER : Z := 0x23aa0.
Definition ZA_IMSGS : list Z :=
  [0x23b00; 0x23b40; 0x23b80; 0x23bc0; 0x23c00; 0x23c40; 0x23c80; 0x23cc0; 0x23d20; 0x23d60; 0x23da0; 0x23e00; 0x23e40;
   0x23e80; 0x23ec0; 0x23f00; 0x23f40; 0x23f80;
     0x24ce0; 0x24ca0; 0x24c60].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
