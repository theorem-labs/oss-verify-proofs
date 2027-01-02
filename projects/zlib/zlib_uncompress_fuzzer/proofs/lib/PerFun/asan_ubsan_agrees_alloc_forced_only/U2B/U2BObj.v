(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2BObj.v, SHA-256
   0faa6394bc9c80595d9465a6bad37a4c24767552fccd898e14dce2e92cfc5494; loads name the new library's files; tactic settings
   that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2BObj.v, SHA-256
   3e89b4c2ee0453b7b06814462dfb11bbd98a3ca131ca1c4d7e0fea4e72d07b71; with the addresses of this target. *)
From Stdlib Require Import ZArith.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Definition A_HARNESS : Z := 0x8c948.
Definition A_UNCOMPRESS2 : Z := 0x8cb50.
Definition A_INFLATEINIT : Z := 0x8dae0.
Definition A_INFLATE : Z := 0x8dd9c.
Definition A_UPDATEWINDOW : Z := 0x9458c.
Definition A_INFLATEEND : Z := 0x94ab4.
Definition A_ZCALLOC : Z := 0x94ccc.
Definition A_ZCFREE : Z := 0x94cdc.
Definition A_ADLER32 : Z := 0x96a28.
Definition A_ITABLE : Z := 0x96a34.
Definition A_IFAST : Z := 0x97b28.
Definition A_OUTBUF : Z := 0x60c1c0.
