(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: the proofs stand in F_agetfrom_a.v (ASan image) and F_agetfrom_b.v (ASan and UBSan image); this file binds the same module names to them. *)
From OSSVerify.Proofs.msgpack_c.unpack_pack_fuzzer.lib.AsanW Require F_agetfrom_a F_agetfrom_b.
Module F_agetfrom := F_agetfrom_a.F_agetfrom.
Module F_agetfrom_x := F_agetfrom_a.F_agetfrom_x.
Module F_areturn := F_agetfrom_a.F_areturn.
Module TwinB := F_agetfrom_b.TwinB.
