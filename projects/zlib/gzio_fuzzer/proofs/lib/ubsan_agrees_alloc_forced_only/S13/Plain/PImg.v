(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/Lib/Image.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module names changed; 1 of its 5 lines of code is new or changed and 43 lines of the source are left out. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Export Src_zlib_gzio_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition psegs : list Segment := Src_zlib_gzio_fuzzer_repro.M.loaded_segments.
