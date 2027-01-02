(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)



From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import ZG_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x619000.
Definition ZA_ZCALLOC : Z := 0x9287c.
Definition ZA_ZCFREE : Z := 0x9288c.
Definition ZA_SL_DESC : Z := 0xbb0a0.
Definition ZA_SD_DESC : Z := 0xbb0e0.
Definition ZA_SBL_DESC : Z := 0xbb120.
Definition ZA_ERRMSG_PTRS : list Z := [0x21120; 0x21140; 0x21160; 0x21180; 0x211a0; 0x211c0; 0x211e0; 0x21220; 0x21240; 0x21160].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := 0xbbf68.

Definition ZA_STATUS_MASK : Z := 0x103c0.
