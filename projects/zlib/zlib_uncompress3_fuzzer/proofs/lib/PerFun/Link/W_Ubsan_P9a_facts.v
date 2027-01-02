(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 11 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 10 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_small.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W2.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W11.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W4.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W12.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W13.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W14.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W15.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W16.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_bigw.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W17.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W18.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W19.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W3.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: each file's text after its Require lines in a module of the file's name,
   its Requires at the top of this file (only those whose names the kept texts use) and its imports inside its module; a
   Require of a text that is now in another link file names that link file; the lemmas no other file uses removed; the
   walked functions' lemmas are proved from the walk lemmas of zshared/P9.v and zshared/P9c.v (by `exact` over this
   build's code facts), numbers are written as their Symbols names, and the ground facts and record projections that two
   or more modules use are stated once in module P9_facts_P9a; removed, as no kept text uses them: rhalve_big_walk,
   land2_half_parity, rhalve_even_loop and rhalve_even_walk (module RASlot_W11), rstc_q_eq (RASlot_W12), lor_192
   (RASlot_W13), sx32_congr, unsigned_mod32_pred_sxv, unsigned_mod32_swrap_add_not and land224_m32 (RASlot_W14),
   rbounce_walk and rseq_walk (RASlot_W15), rj2c_walk, rred_walk and rusage1_walk (RASlot_W16), ras_ret (RASlot_W2),
   lw_slli52_srli58_sc, rspan_loop_walk, ai_byte_land224 and rspan_tail_walk (RASlot_W3), and rzeros_bytes_at,
   lor_land_2048_4064 and rbig_word_eq (RF_malloc_bigw). *)
(* Modified by Theorem Labs, 2026-12: its 2 redefinitions of mem_after_store made Local; a name for
   the later body it gives mem_after_store; 18 Local redefinitions of tactics from Stdlib's Zify,
   PreOmega and Lia, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_P9a.v, sha256
   a09402af58a121d42812ed02577778e56fef4fc0dc571c95fd16034711abb8aa,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image, but Plain/RunDraw.v stays; the names W_Plain_<n> are W_Ubsan_<n>); its
   first comment is new, and the comments that say reloc14 are left out; its tactic mem_after_store_of_w_plain_p9a is
   left out, and the later of its 2 Local redefinitions of mem_after_store names the same tactic of
   Malloc/F_malloc_free.v, which it loads, mem_after_store_of_f_malloc_free; it takes the place of the removed files
   PlainUT/RASlot_W2.v, RASlot_W3.v, RASlot_W4.v, RASlot_W11.v, RASlot_W12.v, RASlot_W13.v, RASlot_W14.v, RASlot_W15.v,
   RASlot_W16.v, RASlot_W17.v, RASlot_W18.v, RASlot_W19.v, RF_malloc_bigw.v and RF_malloc_small.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Ubsan_P9a.v, SHA-256
   5df975a6fc760e82b5662043f4835c6d00aea375716dd3c1978e688df53ec869; items without data of Link/W_Ubsan_P9a.v; names of
   files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/W_Ubsan_P9a_facts.v, SHA-256
   ddaba9220df009752e07079e56034c63069be5697c8f2ca57d66a72dec190ac9; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no address, word or byte of it, from W_Ubsan_P9a
   (P9_facts_P9a, RF_malloc_small). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P9c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  RunConst
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  Malloc_ifaceAnd2More MallocKit_B MallocRep MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require
  RMallocRepAnd2More UbsanHeapStateAndMalloc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More.

Module P9_facts_P9a.
Import Stdlib.ZArith.BinInt RMallocRepAnd2More.RMallocRep stdpp.base RunConst Stdlib.Lists.List.ListNotations
  Corelib.Numbers.BinNums.
Section P9L.
Context {rc : runConstT}.
Lemma p9l_wf : (forall st m, rmrep st m -> rregions_wf st)%Z.
Proof using rc. intros st m H. exact (proj1 H). Qed.
End P9L.
End P9_facts_P9a.

Module RF_malloc_small.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import MallocRep P9c Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning PlainU0.PImg MallocTree
    Malloc_ifaceAnd2More.MallocBlocks
  MallocAnd3More.Malloc RMallocRepAnd2More.RMallocRep MallocKit_B PlainUT.UbsanHeapStateAndMalloc.RMalloc_fp RunConst.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section COARSE.
Context {rc : runConstT}.
Variables (st : mstate) (LB : list block) (m1 : mem) (t : N).
Let st1 := set_tick t st.
Hypothesis MF : RMFACTS st LB.
Hypothesis MR : rmrep st1 m1.
Lemma ractive_ptr_facts sc g : active st sc = Some g -> 0 < conc st1 g /\ conc st1 g + 40 <= ATOP /\ meta_slot st1 g
  /\ (exists b, m_mem (get_meta_rec st g) = Some b)
  /\ 0 <= m_avail (get_meta_rec st g) < 2^32 /\ 0 <= m_freed (get_meta_rec st g) < 2^32
  /\ 0 <= m_last_idx (get_meta_rec st g) + 32 * m_freeable (get_meta_rec st g) + 64 * m_sizeclass (get_meta_rec st g) +
    4096 * m_maplen (get_meta_rec st g) < 2^64.
Proof using rc st LB m1 t MF MR.
  exact (p9_ractive_ptr_facts psegs 0x10000 Symbols.Ubsan.Seg.rw Symbols.Ubsan.Seg.top rmrep ref_reserved
    UbsanHeapStateAndMalloc.RMalloc_fp.rmeta_chunk_facts st LB m1 t MF MR sc g).
Qed.
End COARSE.
End RF_malloc_small.
