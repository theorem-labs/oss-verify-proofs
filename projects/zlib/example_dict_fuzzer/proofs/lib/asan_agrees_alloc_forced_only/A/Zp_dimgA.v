(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZGp_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x61b000.
Definition ZA_ZCALLOC : Z := 0x93b40.
Definition ZA_ZCFREE : Z := 0x93b50.
Definition ZA_SL_DESC : Z := 0xbc600.
Definition ZA_SD_DESC : Z := 0xbc640.
Definition ZA_SBL_DESC : Z := 0xbc680.
Definition ZA_ERRMSG_PTRS : list Z := [0x21220; 0x21240; 0x21260; 0x21280; 0x212a0; 0x212c0; 0x212e0; 0x21320; 0x21340; 0x21260].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := 0xbd4c8.

Definition ZA_STATUS_MASK : Z := 0x103c0.
