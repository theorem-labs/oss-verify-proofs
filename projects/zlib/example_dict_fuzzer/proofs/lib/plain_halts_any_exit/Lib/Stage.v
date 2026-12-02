(* reloc-zl14c 41bf505af59f8e9320c43cb9dc3aca39 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: numbers changed for zlib/example_dict_fuzzer. *)

From Stdlib Require Import ZArith.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition pstage : Z := 0x2aa19.
Definition ustage : Z := 0x2d9d9.

Definition RSTAGE_LEN : Z := 65536.

