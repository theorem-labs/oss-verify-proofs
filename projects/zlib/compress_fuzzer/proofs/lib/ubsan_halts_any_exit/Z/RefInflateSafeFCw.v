(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeFC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

