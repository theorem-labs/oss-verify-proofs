(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/curl/fuzz_bufq/proofs/lib/R/A/Bz/Lib/Image.v, with its module names changed; 2 of its 3 lines of code are new or changed and 56 lines of the source are left out. *)

From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Tgt_gzio_fuzzer_ubsan.

Definition usegs : list Segment := Tgt_gzio_fuzzer_ubsan.M.loaded_segments.
