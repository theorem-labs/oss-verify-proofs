(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/ASlot_I.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 13 of its 16 lines of code are new or changed and 209 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_dimgA.v of this fuzz target, with its module paths and addresses changed. *)
(* reloc-zl14g5 fa1640303f4ba35d9190f67cc59c2fb3 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio-asan) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x627000.
Definition ZA_ZCALLOC : Z := 0x958b0.
Definition ZA_ZCFREE : Z := 0x958c0.
Definition ZA_SL_DESC : Z := 0xc8820.
Definition ZA_SD_DESC : Z := 0xc8860.
Definition ZA_SBL_DESC : Z := 0xc88a0.
Definition ZA_ERRMSG_PTRS : list Z := [0x23440; 0x23460; 0x23480; 0x234a0; 0x234c0; 0x234e0; 0x23500; 0x23540; 0x23560; 0x23480].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

(** ZA_GOT_LIB and ZA_STATUS_MASK are NOT restated: they are still 1.3.1's values (a .got slot and a .rodata
    address of the 1.3.1 image). grep -R of f48z2 finds no file but this one that names either, so no statement
    depends on them. The runtime's own GOT fact (af_got_lib) carries 1.4's slot. *)
Definition ZA_GOT_LIB : Z := 0xc9728.

Definition ZA_STATUS_MASK : Z := 0x103c8.
