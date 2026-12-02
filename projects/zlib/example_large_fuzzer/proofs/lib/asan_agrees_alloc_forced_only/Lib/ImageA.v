(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_asan Tgt_example_large_fuzzer_both.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition asegs : list Segment := Tgt_example_large_fuzzer_asan.M.loaded_segments.
Definition bsegs : list Segment := Tgt_example_large_fuzzer_both.M.loaded_segments.
