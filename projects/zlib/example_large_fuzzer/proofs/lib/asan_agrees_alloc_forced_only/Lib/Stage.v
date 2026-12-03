(* reloc-zl14c cee8018fee830304d78650d4e59f47ad *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: numbers changed for zlib/example_large_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition pstage : Z := 0x2a699.
Definition ustage : Z := 0x2d659.

(* [comment removed for export] *)
Definition RSTAGE_LEN : Z := 65536.

