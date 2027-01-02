(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; removed the Require of RtCells, which it does not use; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 2 section lemmas. Addresses of this build written as names
   of its symbol module, Symbols.AsanUbsan. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/Strnlen_iface.v, SHA-256
   899eef02ff528f68c55fe5da56483d21f9bfe5759c5fa276117a41da82b31f11 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_emit.v, SHA-256
   b7029131b40ce21e6c1c0a043ea361c9355119da92382f53450a7144430e9de3; 2 files joined in one, each a module with its old
   name; the items that hold data of asan_ubsan_agrees_alloc_forced_only/BothW/Strnlen_iface.v; the items that hold data
   of asan_ubsan_agrees_alloc_forced_only/BothW/AD_emit.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/Strnlen_iface_dataAndAD_emit_data2.v,
   SHA-256 8e44021864e9390c18562de927a5b88a4b1af54639b67cf3354677f8cdba6905; one module of it, as a file of its own;
   items that other files hold now left out; loads and names of other files brought up to date; comments reworded. *)
(* 1 module: data of the program that stood in BothW.AProtoAnd2More.Strnlen_iface (Strnlen_iface). *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run.

Module Strnlen_iface.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition STRNLEN_I_DEPTH : Z := 4400.
End Strnlen_iface.
