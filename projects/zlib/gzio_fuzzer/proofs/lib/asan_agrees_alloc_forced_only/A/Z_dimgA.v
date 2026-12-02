(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/ASlot_I.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 13 of its 16 lines of code are new or changed and 209 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_dimgA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x624000.
Definition ZA_ZCALLOC : Z := 0x99958.
Definition ZA_ZCFREE : Z := 0x99968.
Definition ZA_SL_DESC : Z := 0xc5f00.
Definition ZA_SD_DESC : Z := 0xc5f40.
Definition ZA_SBL_DESC : Z := 0xc5f80.
Definition ZA_ERRMSG_PTRS : list Z := [0x214e0; 0x21500; 0x21520; 0x21540; 0x21560; 0x21580; 0x215a0; 0x215e0; 0x21600; 0x21520].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

(** ZA_GOT_LIB and ZA_STATUS_MASK are NOT restated: they are still 1.3.1's values (a .got slot and a .rodata
    address of the 1.3.1 image). grep -R of f48z2 finds no file but this one that names either, so no statement
    depends on them. The runtime's own GOT fact (af_got_lib) carries 1.4's slot. *)
Definition ZA_GOT_LIB : Z := 0xc4d48.

Definition ZA_STATUS_MASK : Z := 0x103c8.
