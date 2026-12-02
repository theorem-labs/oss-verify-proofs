(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module names for the proof library of zlib/compress_roundtrip_full_fuzzer. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import DeflateOverlay OverlayMain OverlayGlue.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem overlay_core_proof : OVERLAY_CORE.
Proof. exact (OVERLAY_CORE_of_bound overlay_bound). Qed.
