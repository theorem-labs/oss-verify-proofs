(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/openssl/bignum/proofs/lib/Lib/Stage.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its addresses changed. *)
(* reloc_lits: moved to the unpatched link (gzio5) *)

From Stdlib Require Import ZArith.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition pstage : Z := 0x2e9c9.
Definition ustage : Z := 0x32069.

Definition RSTAGE_LEN : Z := 65536.

