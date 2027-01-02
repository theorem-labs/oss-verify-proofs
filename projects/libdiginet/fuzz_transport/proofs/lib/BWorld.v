(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Rares Buhai, 2026-10: made from proofs/varnish/esi_parse_fuzzer/lib/BWorld.v: keeps its imports (its lines 4-6) and its generic budget definitions (lines 699-846), with the module path changed, and leaves out its instruction certificates (lines 8-698). *)
(* Modified by Theorem Labs, 2026-10: ported from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/BWorld.v for libdiginet/fuzz_transport; no image value changed; module path OSSVerify.Proofs.libdiginet.fuzz_transport.lib. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the alloc-mark and injected-arm proofs over the revision's table); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common Require Export BWorld.
