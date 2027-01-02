(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Export Src_zlib_gzio_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition psegs : list Segment := Src_zlib_gzio_fuzzer_repro.M.loaded_segments.
