(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZApiInstD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition the_zapiD : zapiD := zinstD.
#[global] Opaque the_zapiD.
