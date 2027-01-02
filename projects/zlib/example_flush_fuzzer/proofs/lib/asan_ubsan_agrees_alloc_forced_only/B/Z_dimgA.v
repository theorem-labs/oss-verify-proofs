(* reloc-zl14c 40632061f734038440888b3999dbd370 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x61c000.
Definition ZA_ZCALLOC : Z := 0x9242c.
Definition ZA_ZCFREE : Z := 0x9243c.
Definition ZA_SL_DESC : Z := 0xbe3a0.
Definition ZA_SD_DESC : Z := 0xbe3e0.
Definition ZA_SBL_DESC : Z := 0xbe420.
Definition ZA_ERRMSG_PTRS : list Z := [0x21180; 0x211a0; 0x211c0; 0x211e0; 0x21200; 0x21220; 0x21240; 0x21280; 0x212a0; 0x211c0].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := 0xbf268.

Definition ZA_STATUS_MASK : Z := 0x103c0.
