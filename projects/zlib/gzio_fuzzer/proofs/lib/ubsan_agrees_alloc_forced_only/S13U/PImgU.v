(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/curl/fuzz_bufq/proofs/lib/R/A/Bz/Lib/Image.v, with its module names changed; 1 of its 5 lines of code is new or changed and 53 lines of the source are left out. *)
(* u6: the source's image module, naming gzio_fuzzer's patched UBSan image *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Export Tgt_gzio_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition usegs : list Segment := Tgt_gzio_fuzzer_ubsan.M.loaded_segments.
