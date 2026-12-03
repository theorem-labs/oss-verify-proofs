                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import ZG_irep Z_dimgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := 0x24200.
Definition ZA_DISTFIX : Z := 0x24c00.
Definition ZA_ORDER : Z := 0x23b20.
Definition ZA_IMSGS : list Z :=
  [0x23b80; 0x23bc0; 0x23c00; 0x23c40; 0x23c80; 0x23cc0; 0x23d00; 0x23d40; 0x23da0; 0x23de0; 0x23e20; 0x23e80; 0x23ec0;
   0x23f00; 0x23f40; 0x23f80; 0x23fc0; 0x24000;
     0x24d60; 0x24d20; 0x24ce0].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
