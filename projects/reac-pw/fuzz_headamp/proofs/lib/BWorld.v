(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Rares Buhai, 2026-10: made from proofs/varnish/esi_parse_fuzzer/lib/BWorld.v: keeps its imports (its lines 4-6) and its generic budget definitions (lines 699-846), with the module path changed, and leaves out its instruction certificates (lines 8-698). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the budget refusal read from the model's alloc_budget_refused_b, munmap (215) now among the allocation marks). *)
From OSSVerify.Common Require Export BWorld.
