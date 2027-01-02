(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: EV_MAX raised from 8192 to 11776 for fuzz_state, which needs up to 8403 allocator events per run. *)
From OSSVerify.Common.Reusable Require Export YG00.
