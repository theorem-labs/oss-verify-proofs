(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AHarness_iface.v, SHA-256
   058cbba1df91c28597555c497882221c0f88929bbe52b4fea99a6bda9011a4a7; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AHarness_iface.v, SHA-256
   42b4475b7ca7ac620a448bd8d7d0a34077440c98da4fab563be1c9b462de57f1; with the module paths of this target. *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2IfaceAnd2More
  InfGlueEAnd3More AHarnessIface.
Export U2IfaceAnd2More.U2AIface InfGlueEAnd3More.InfAIface AHarnessIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
