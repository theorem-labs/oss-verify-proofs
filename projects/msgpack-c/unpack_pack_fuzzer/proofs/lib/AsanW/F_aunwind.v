(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: the proofs stand in F_aunwind_a.v (ASan image) and F_aunwind_b.v (ASan and UBSan image); this file binds the same module names to them. *)
From OSSVerify.Proofs.msgpack_c.unpack_pack_fuzzer.lib.AsanW Require F_aunwind_a F_aunwind_b.
Module F_aunwind := F_aunwind_a.F_aunwind.
Module F_aunwind2 := F_aunwind_a.F_aunwind2.
Module TwinB := F_aunwind_b.TwinB.
