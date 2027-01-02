(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: the proofs stand in ADeallocStoreC_a.v (ASan image) and ADeallocStoreC_b.v (ASan and UBSan image); this file binds the same module names to them. *)
From OSSVerify.Proofs.msgpack_c.unpack_pack_fuzzer.lib.AsanW Require ADeallocStoreC_a ADeallocStoreC_b.
Module ADeallocStoreC := ADeallocStoreC_a.ADeallocStoreC.
Module AFreeStoreC := ADeallocStoreC_a.AFreeStoreC.
Module AFreeStoreR := ADeallocStoreC_a.AFreeStoreR.
Module ASF_store := ADeallocStoreC_a.ASF_store.
Module ADeallocSF_storeC := ADeallocStoreC_a.ADeallocSF_storeC.
Module ASF_storeC := ADeallocStoreC_a.ASF_storeC.
Module ADeallocStoreRC := ADeallocStoreC_a.ADeallocStoreRC.
Module TwinB := ADeallocStoreC_b.TwinB.
