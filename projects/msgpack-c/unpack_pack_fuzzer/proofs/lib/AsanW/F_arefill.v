(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: the proofs stand in F_arefill_a.v (ASan image) and F_arefill_b.v (ASan and UBSan image); this file binds the same module names to them. *)
From OSSVerify.Proofs.msgpack_c.unpack_pack_fuzzer.lib.AsanW Require F_arefill_a F_arefill_b.
Module F_arefill := F_arefill_a.F_arefill.
Module F_acdealloc := F_arefill_a.F_acdealloc.
Module F_arefill_x := F_arefill_a.F_arefill_x.
Module TwinB := F_arefill_b.TwinB.
