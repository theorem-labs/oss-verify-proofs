(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateOverlay OverlayMain OverlayGlue.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem overlay_core_proof : OVERLAY_CORE.
Proof. exact (OVERLAY_CORE_of_bound overlay_bound). Qed.
