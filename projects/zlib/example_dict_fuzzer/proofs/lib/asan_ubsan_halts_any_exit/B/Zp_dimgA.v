(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x61d000.
Definition ZA_ZCALLOC : Z := 0x9376c.
Definition ZA_ZCFREE : Z := 0x9377c.
Definition ZA_SL_DESC : Z := 0xbf100.
Definition ZA_SD_DESC : Z := 0xbf140.
Definition ZA_SBL_DESC : Z := 0xbf180.
Definition ZA_ERRMSG_PTRS : list Z := [0x21220; 0x21240; 0x21260; 0x21280; 0x212a0; 0x212c0; 0x212e0; 0x21320; 0x21340; 0x21260].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := 0xbffc8.

Definition ZA_STATUS_MASK : Z := 0x103c0.
