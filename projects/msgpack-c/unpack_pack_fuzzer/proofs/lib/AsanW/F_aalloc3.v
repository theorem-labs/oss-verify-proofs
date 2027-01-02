(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: the proofs stand in F_aalloc3_a.v (ASan image) and F_aalloc3_b.v (ASan and UBSan image); this file binds the same module names to them. *)
From OSSVerify.Proofs.msgpack_c.unpack_pack_fuzzer.lib.AsanW Require F_aalloc3_a F_aalloc3_b.
Module F_aalloc3 := F_aalloc3_a.F_aalloc3.
Module F_aalloc3g := F_aalloc3_a.F_aalloc3g.
Module F_aalloc3g_16 := F_aalloc3_a.F_aalloc3g_16.
Module F_aalloc3s := F_aalloc3_a.F_aalloc3s.
Module TwinB := F_aalloc3_b.TwinB.
