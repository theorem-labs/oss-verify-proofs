(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/bzip2/bzip2_compress_target/proofs/lib/K/Lib/ImageA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed. *)

From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_asan Tgt_compress_fuzzer_both.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition asegs : list Segment := Tgt_compress_fuzzer_asan.M.loaded_segments.
Definition bsegs : list Segment := Tgt_compress_fuzzer_both.M.loaded_segments.
