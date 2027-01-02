(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 10 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_A.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_C.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_D.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_E.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_F.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_G.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_H.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_enf.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_entry.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: each file's text after its Require lines in a module of the file's name,
   its Requires at the top of this file (only those whose names the kept texts use) and its imports inside its module; a
   Require of a text that is now in another link file names that link file; the tactics no other file uses removed; the
   walked functions' lemmas are proved from the walk lemmas of zshared/P9.v, zshared/P9b.v and zshared/P9c.v (by `exact`
   over this build's code facts), numbers are written as their Symbols names, and the ground facts and record
   projections that two or more modules use are stated once in module P9_facts_P9b; removed, as no kept text uses them:
   ram_fp_ctx, ram_fp_region, ram_fp_meta, ram_fp_area, ram_tail and ram_b0 (module RF_am_A), ram_carve2 (RF_am_C),
   rmemcpy_callZ3, ru64s_read, rrw_cells_app_split and rrw_cells_app_join (RF_am_E), and ram_brk_dead (RF_am_H). *)
(* Modified by Theorem Labs, 2026-12: 28 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   9 comments are removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_P9b.v, SHA-256
   bce11a8fbb8ef71fb702eaa40720b008cb03bb499f7a8f70aa8cf4dde8db493d; items without data of Link/W_OrigPlain_P9b.v; names
   of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/W_OrigPlain_P9b_facts.v, SHA-256
   a2de711dee5de0e977e8914d7bbf732b8ce281ea916a4c712cb2053088e7a011; with the module paths of this target. *)
(* 1 module: statements about the program's image that state no address, word or byte of it, from W_OrigPlain_P9b
   (P9_facts_P9b). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.Fs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain Require
  RMallocRepAnd2More.

Module P9_facts_P9b.
Import Stdlib.ZArith.BinInt RMallocRepAnd2More.RMallocRep stdpp.base RunConst Stdlib.Lists.List.ListNotations
  Corelib.Numbers.BinNums.
Section P9L.
Context {rc : runConstT}.
Lemma p9l_wf : (forall st m, rmrep st m -> rregions_wf st)%Z.
Proof using rc. intros st m H. exact (proj1 H). Qed.
End P9L.
End P9_facts_P9b.
