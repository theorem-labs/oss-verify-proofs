(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            (diagnostics carry): submission 13's image module at the ROUND-TRIP image (S13/Plain/PImg's
   text with gzio_fuzzer's image replaced), for W5P/S13/Plain/F_extenddftf2 (moved gzio -> round trip). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export
  ubsan_halts.World.SrcO_zlib_compress_roundtrip_full_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition psegs : list Segment := SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments.
