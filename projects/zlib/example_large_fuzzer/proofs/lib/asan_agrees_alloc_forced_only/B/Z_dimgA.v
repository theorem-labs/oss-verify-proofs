(* reloc-zl14c 5020baccd0e36f274a591df237e19c4b *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x61d000.
Definition ZA_ZCALLOC : Z := 0x92db8.
Definition ZA_ZCFREE : Z := 0x92dc8.
Definition ZA_SL_DESC : Z := 0xbe460.
Definition ZA_SD_DESC : Z := 0xbe4a0.
Definition ZA_SBL_DESC : Z := 0xbe4e0.
Definition ZA_ERRMSG_PTRS : list Z := [0x21200; 0x21220; 0x21240; 0x21260; 0x21280; 0x212a0; 0x212c0; 0x21300; 0x21320; 0x21240].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := 0xbf348.

Definition ZA_STATUS_MASK : Z := 0x103c0.
