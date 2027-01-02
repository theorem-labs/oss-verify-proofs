(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Rares Buhai, 2026-10: made from proofs/varnish/esi_parse_fuzzer/lib/BWorld.v: keeps its imports (its lines 4-6) and its generic budget definitions (lines 699-846), with the module path changed, and leaves out its instruction certificates (lines 8-698). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (munmap joined the allocation calls, so the non-allocation case is proved arm by arm); with libreac/fuzz_boxreg's repair of its copy of this file (its proofs/lib/BWorld.v). *)
From OSSVerify.Common Require Export BWorld.
