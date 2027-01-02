(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: the proofs stand in ARefillP_a.v (ASan image) and ARefillP_b.v (ASan and UBSan image); this file binds the same module names to them. *)
From OSSVerify.Proofs.msgpack_c.unpack_pack_fuzzer.lib.AsanW Require ARefillP_a ARefillP_b.
Module ARefillP := ARefillP_a.ARefillP.
Module ARecyc1P := ARefillP_a.ARecyc1P.
Module ARefillP_e := ARefillP_a.ARefillP_e.
Module ACdeallocP := ARefillP_a.ACdeallocP.
Module TwinB := ARefillP_b.TwinB.
