(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateOverlay OverlayMain OverlayGlue.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem overlay_core_proof : OVERLAY_CORE.
Proof. exact (OVERLAY_CORE_of_bound overlay_bound). Qed.
