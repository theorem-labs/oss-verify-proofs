(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-reloc (       ): W5P/P/G/Printf_wfile.v                                  -> W5U/UR/G/Printf_wfile.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(* unit-d            (diagnostics route (B),                 ): W5P/P/G/Printf_wfile, the round trip's W5P text of Printf_wfile (live); only the diagnostics' printf stack reads the G set (no live reader of W5P/P/Printf_wfile moves). *)
(* w5-carry r2 (unit-d): P/Printf_wfile.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Ubsan.W5U.UR.G.Stdio_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
