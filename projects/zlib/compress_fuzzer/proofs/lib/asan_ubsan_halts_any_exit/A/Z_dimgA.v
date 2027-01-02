(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/ASlot_I.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 12 of its 15 lines of code are new or changed and 209 lines of the source are left out. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x61a000.
Definition ZA_ZCALLOC : Z := 0x92a74.
Definition ZA_ZCFREE : Z := 0x92a84.
Definition ZA_SL_DESC : Z := 0xbb780.
Definition ZA_SD_DESC : Z := 0xbb7c0.
Definition ZA_SBL_DESC : Z := 0xbb800.
Definition ZA_ERRMSG_PTRS : list Z := [0x211e0; 0x21200; 0x21220; 0x21240; 0x21260; 0x21280; 0x212a0; 0x212e0; 0x21300; 0x21220].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := 0xbc628.   (* t1: 1.4's one lib GOT slot (z_errmsg) *)

Definition ZA_STATUS_MASK : Z := 0x103c8.
