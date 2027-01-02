(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AHarness_iface.v, SHA-256
   e8c5bc4e670e35b0ae1bbd7fa66a2e51a6f3a848451fff9f4ff1cee253ec3c5b; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.U2B Require U2IfaceAnd2More
  InfGlueEAnd3More BHarnessIface.
Export U2IfaceAnd2More.U2BIface InfGlueEAnd3More.InfBIface BHarnessIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
