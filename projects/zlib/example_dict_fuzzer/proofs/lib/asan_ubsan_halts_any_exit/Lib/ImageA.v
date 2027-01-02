(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_example_dict_fuzzer_asan Tgt_example_dict_fuzzer_both.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition asegs : list Segment := Tgt_example_dict_fuzzer_asan.M.loaded_segments.
Definition bsegs : list Segment := Tgt_example_dict_fuzzer_both.M.loaded_segments.
